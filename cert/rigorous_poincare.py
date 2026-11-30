#!/usr/bin/env python3
"""Rigorous (interval-arithmetic) first-return map for the Shi family.

System (Shi 1980 family; Yu–Zeng 2020 visualization parameters by default):
    x' = lam*x - y - 10 x^2 + (5+delta) x y + y^2
    y' = x + x^2 + (-25 + 8 eps - 9 delta) x y
Section: {x = 0, 0 < y < 1}; on it x' = y(y-1) < 0 (transversal).

Method (all arithmetic in Arb balls, python-flint, so every value is a
rigorous enclosure):
  * one step of length h from a box z:
      - a priori enclosure B with  z + [0,h] F(B)  contained in int(B)
        (first-order Picard / "Euler enclosure"); then the solution exists
        on [0,h] and stays in B;
      - Taylor expansion of order N with Lagrange remainder
            x(s) in sum_{k<=N} c_k(z) s^k + c_{N+1}(B) [0,h]^{N+1};
        the coefficients c_k are computed by the exact recurrence of the
        quadratic field (Cauchy products), on balls.
  * first return: every step box B_i (i >= 1) is checked to avoid the open
    section; step 0 uses x(0)=0 and x' < 0 on B_0; the last step is the
    unique transversal crossing (x' < 0 on B_k, x > 0 at its start,
    x < 0 at its end).  The crossing time is then bracketed by
    bisection with certified signs, and P(y) is enclosed by evaluating the
    y-Taylor polynomial on the bracket.

The output is a certificate, not a Lean proof.  Only the *search* is
done here; the theorem in Lean still has to check it.
"""
from __future__ import annotations

import json
import sys
import time
from fractions import Fraction as Q

from flint import arb, ctx

# ----------------------------------------------------------------------------
# parameters
# ----------------------------------------------------------------------------
YU_ZENG = dict(delta=Q(-1, 10), eps=Q(-1, 1000), lam=Q(-2, 10**8))


def A(q: Q) -> arb:
    """Rigorous ball containing the rational q."""
    return arb(q.numerator) / arb(q.denominator)


class Field:
    def __init__(self, delta: Q, eps: Q, lam: Q):
        self.q = dict(delta=delta, eps=eps, lam=lam)
        self.lam = A(lam)
        self.m = A(5 + delta)
        self.c = A(-25 + 8 * eps - 9 * delta)

    def F(self, x: arb, y: arb):
        return (self.lam * x - y - 10 * x * x + self.m * x * y + y * y,
                x + x * x + self.c * x * y)

    def taylor(self, x0: arb, y0: arb, N: int):
        xs, ys = [x0], [y0]
        for k in range(N + 1):
            xx = sum((xs[j] * xs[k - j] for j in range(k + 1)), arb(0))
            xy = sum((xs[j] * ys[k - j] for j in range(k + 1)), arb(0))
            yy = sum((ys[j] * ys[k - j] for j in range(k + 1)), arb(0))
            xs.append((self.lam * xs[k] - ys[k] - 10 * xx + self.m * xy + yy) / (k + 1))
            ys.append((xs[k] + xx + self.c * xy) / (k + 1))
        return xs, ys  # length N+2: c_0..c_{N+1}


def hull(a: arb, b: arb) -> arb:
    return a.union(b)


def iv(lo, hi) -> arb:
    return arb(lo).union(arb(hi))


def inside(a: arb, b: arb) -> bool:
    """a strictly inside b (as real intervals)."""
    return (a.lower() > b.lower()) and (a.upper() < b.upper())


def apriori(fl: Field, x: arb, y: arb, h: arb):
    """Find B with z + [0,h] F(B) strictly inside B."""
    s = iv(0, h)
    fx, fy = fl.F(x, y)
    bx, by = x + s * fx, y + s * fy
    for infl in (1e-12, 1e-9, 1e-6, 1e-3):
        # inflate
        wx = bx.rad() * 2 + abs(bx).upper() * infl + arb(1e-30)
        wy = by.rad() * 2 + abs(by).upper() * infl + arb(1e-30)
        Bx = bx + iv(-wx, wx)
        By = by + iv(-wy, wy)
        for _ in range(6):
            fx, fy = fl.F(Bx, By)
            nx, ny = x + s * fx, y + s * fy
            if inside(nx, Bx) and inside(ny, By):
                return Bx, By
            Bx, By = hull(Bx, nx), hull(By, ny)
            wx = Bx.rad() * infl * 10 + arb(1e-30)
            wy = By.rad() * infl * 10 + arb(1e-30)
            Bx = Bx + iv(-wx, wx)
            By = By + iv(-wy, wy)
    raise RuntimeError("a priori enclosure failed; reduce h")


def poly(cs, s: arb, N: int, rem: arb) -> arb:
    acc = arb(0)
    for k in range(N, -1, -1):
        acc = acc * s + cs[k]
    return acc + rem


class Step:
    def __init__(self, fl, x, y, h, N):
        self.h = h
        self.N = N
        self.Bx, self.By = apriori(fl, x, y, h)
        self.cx, self.cy = fl.taylor(x, y, N)
        bx, by = fl.taylor(self.Bx, self.By, N)
        self.rx, self.ry = bx[N + 1], by[N + 1]
        self.fxB = fl.F(self.Bx, self.By)[0]

    def at(self, s: arb):
        """Enclosure of (x,y)(s) for every s in the ball/interval s within [0,h]."""
        p = s ** (self.N + 1)
        return (poly(self.cx, s, self.N, self.rx * p),
                poly(self.cy, s, self.N, self.ry * p))


def make_step(fl, x, y, h: Q, N, hmin=Q(1, 2**14), rem_tol=None):
    """Try step h, halving on failure of the a priori enclosure, and also
    halving while the Lagrange remainder is not negligible."""
    while True:
        try:
            st = Step(fl, x, y, A(h), N)
            rem = max(abs(st.rx).upper(), abs(st.ry).upper()) * A(h) ** (N + 1)
            tol = rem_tol if rem_tol is not None else arb(2) ** (-ctx.prec + 40)
            if rem < tol or h <= hmin:
                st.hq = h
                return st
        except RuntimeError:
            if h <= hmin:
                raise
        h = h / 2


def first_return(fl: Field, y0, h=Q(1, 20), N=24, tmax=30.0, bisect=110, log=None, rem_tol=None):
    """y0: a rational (point) or an arb ball (set of initial conditions)."""
    x, y = arb(0), (y0 if isinstance(y0, arb) else A(y0))
    t = Q(0)
    nsteps = 0
    st = make_step(fl, x, y, h, N, rem_tol=rem_tol)
    harb = A(st.hq)
    # step 0: x(0)=0, x'<0 on B_0  ==> x(s)<0 on (0,h]
    if not (st.fxB.upper() < 0):
        raise RuntimeError("step 0: x' not certified negative")
    max_rad = arb(0)
    while True:
        xe, ye = st.at(A(st.hq))
        nsteps += 1
        t += st.hq
        if float(t) > tmax:
            raise RuntimeError("no return within tmax")
        st2 = make_step(fl, xe, ye, h, N, rem_tol=rem_tol)
        harb = A(st2.hq)
        Bx, By = st2.Bx, st2.By
        hits_x = (Bx.lower() <= 0) and (Bx.upper() >= 0)
        hits_y = (By.upper() > 0) and (By.lower() < 1)
        if hits_x and hits_y:
            xend, _ = st2.at(harb)
            mono = st2.fxB.upper() < 0
            mono_any = mono or st2.fxB.lower() > 0
            same_sign = (xe.lower() > 0 and xend.lower() > 0) or (xe.upper() < 0 and xend.upper() < 0)
            if mono_any and same_sign:
                # x strictly monotone on the step and of the same strict sign at
                # both ends: x has that sign on the whole step, so no contact.
                max_rad = max(max_rad, xe.rad(), ye.rad())
                st = st2
                continue
            # candidate final crossing step
            ok = mono and (xe.lower() > 0) and (xend.upper() < 0) and (By.lower() > 0) and (By.upper() < 1)
            if not ok:
                raise RuntimeError(f"ambiguous section contact at t={float(t)}: "
                                   f"mono={mono} xe={xe.str(5)} xend={xend.str(5)} By={By.str(5)}")
            # bisection on s in [0,h]: x(s1)>0, x(s2)<0
            s1, s2 = arb(0), harb
            for _ in range(bisect):
                sm = (s1 + s2) / 2
                sm = arb(sm.mid())
                xm, _ = st2.at(sm)
                if xm.lower() > 0:
                    s1 = sm
                elif xm.upper() < 0:
                    s2 = sm
                else:
                    break
            S = iv(s1, s2)
            _, Py = st2.at(S)
            tau = arb(t.numerator) / t.denominator + S
            return dict(P=Py, tau=tau, steps=nsteps + 1, max_rad=max(max_rad, xe.rad(), ye.rad()))
        else:
            # B_i must avoid the open section
            if hits_x and hits_y:
                raise RuntimeError("unreachable")
        max_rad = max(max_rad, xe.rad(), ye.rad())
        st = st2


def fmt(a: arb, d=25):
    return a.str(d, radius=True)


def main():
    ctx.prec = 320
    fl = Field(**YU_ZENG)
    brackets = [
        (Q(341, 100000), Q(386, 100000)),
        (Q(558, 100000), Q(630, 100000)),
        (Q(296, 10000), Q(311, 10000)),
        (Q(432, 10000), Q(447, 10000)),
    ]
    out = dict(
        system="x' = lam x - y - 10 x^2 + (5+delta) x y + y^2,  y' = x + x^2 + (-25+8eps-9delta) x y",
        parameters={k: str(v) for k, v in fl.q.items()},
        section="x = 0, 0 < y < 1",
        method="Arb ball arithmetic (python-flint), Taylor order 24, step 1/20, a priori Euler enclosure, Lagrange remainder",
        precision_bits=ctx.prec,
        sign_changes=[],
    )
    for i, (a, b) in enumerate(brackets, 1):
        rec = dict(cycle=i, a=str(a), b=str(b))
        for name, yv in (("a", a), ("b", b)):
            t0 = time.time()
            r = first_return(fl, yv)
            d = r["P"] - A(yv)
            sign = "+" if d.lower() > 0 else ("-" if d.upper() < 0 else "?")
            rec[name + "_P"] = fmt(r["P"], 30)
            rec[name + "_P_minus_y"] = fmt(d, 12)
            rec[name + "_P_minus_y_lower"] = d.lower().str(15)
            rec[name + "_P_minus_y_upper"] = d.upper().str(15)
            rec[name + "_sign"] = sign
            rec[name + "_tau"] = fmt(r["tau"], 20)
            rec[name + "_steps"] = r["steps"]
            rec[name + "_P_radius"] = r["P"].rad().str(5)
            print(f"cycle {i} {name}={yv}: P-y = {fmt(d, 12)} sign {sign} tau={fmt(r['tau'],12)} "
                  f"rad(P)={r['P'].rad().str(3)}  [{time.time()-t0:.1f}s]", flush=True)
        rec["certified_sign_change"] = (rec["a_sign"] in "+-") and (rec["b_sign"] in "+-") and rec["a_sign"] != rec["b_sign"]
        out["sign_changes"].append(rec)
    out["all_four_certified"] = all(r["certified_sign_change"] for r in out["sign_changes"])
    with open(sys.argv[1] if len(sys.argv) > 1 else "endpoint_certificate.json", "w") as f:
        json.dump(out, f, indent=2)
    print("ALL FOUR CERTIFIED:", out["all_four_certified"])


if __name__ == "__main__":
    main()
