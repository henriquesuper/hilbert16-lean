#!/usr/bin/env python3
"""C^1 Lohner (QR) enclosure of the first-return map of the Yu-Zeng system
and of its derivative, on whole intervals of initial conditions.

Extended (variational) system, z = (x, y, v1, v2), v = D phi_t (0,1):
    x'  = lam x - y - 10 x^2 + (5+delta) x y + y^2
    y'  = x + x^2 + c x y,                     c = -25 + 8 eps - 9 delta
    v1' = (lam - 20x + (5+delta) y) v1 + (-1 + (5+delta) x + 2y) v2
    v2' = (1 + 2x + c y) v1 + c x v2
Section {x = 0, 0 < y < 1}.  Since y' = x (1 + x + c y) vanishes on x = 0,
the derivative of the first-return map is exactly
    P'(y) = v2(tau(y)) - y'(return) v1/x'(return) = v2(tau(y)).

Every set is kept in Lohner form  z = c + B r  (c point ball, B 4x4 ball
matrix, r a vector of intervals).  One step of length h:
  X  = interval hull of c + B r
  E  = a priori enclosure with X + [0,h] F(E) inside int E
  T(c) = sum_{k<=N} c_k(c) h^k    (Taylor polynomial at the centre)
  J  = sum_{k<=N} D c_k(X) h^k    (interval Jacobian of the Taylor map, by jets)
  R  = c_{N+1}(E) h^{N+1}         (Lagrange remainder, componentwise)
  z(h) in T(c) + R + (J B) r      (mean value theorem on the convex hull X)
then re-centre, and choose the new B = Q from a QR factorisation of mid(J B)
(columns pivoted by size), r_new = (Q^{-1} J B) r + Q^{-1}(T(c)+R-m) with a
rigorous ball inverse of Q.

First return of the whole set: step 0 has x' < 0 on E_0 (x leaves the
section); every later step either has E disjoint from {x=0, 0<y<1}, or x
strictly monotone on E with the same strict sign on start and end sets; the
final window [T-eta, T+eta] has x' < 0 on E, 0 < y < 1 on E, x > 0 on the
start set and x < 0 on the end set, hence a unique transversal crossing per
trajectory.  The values at the crossing are obtained from the Lohner set at
time T by the change of variable t -> x on the window:
    q(tau) = q(T) - x(T) * mean_{E}(q'/x'),     tau = T - x(T) mean_E(1/x'),
evaluated affinely in r (keeps the dependency between q(T) and x(T)).
"""
from __future__ import annotations

import json
import sys
import time
from fractions import Fraction as Q

import numpy as np
from flint import arb, arb_mat, ctx

DELTA, EPS, LAM = Q(-1, 10), Q(-1, 1000), Q(-2, 10**8)
HMIN = Q(1, 2**22)


def A(q) -> arb:
    q = Q(q)
    return arb(q.numerator) / arb(q.denominator)


def iv(lo, hi) -> arb:
    return arb(lo).union(arb(hi))


def inside(a: arb, b: arb) -> bool:
    return (a.lower() > b.lower()) and (a.upper() < b.upper())


class Sys:
    def __init__(self, var=True, scale=1):
        self.n = 4 if var else 2
        self.l = A(LAM)
        self.m = A(5 + DELTA)
        self.c = A(-25 + 8 * EPS - 9 * DELTA)

    def F(self, z):
        x, y = z[0], z[1]
        l, m, c = self.l, self.m, self.c
        out = [l * x - y - 10 * x * x + m * x * y + y * y,
               x + x * x + c * x * y]
        if self.n == 4:
            v1, v2 = z[2], z[3]
            out += [(l - 20 * x + m * y) * v1 + (-1 + m * x + 2 * y) * v2,
                    (1 + 2 * x + c * y) * v1 + c * x * v2]
        return out

    # -- plain Taylor coefficients ---------------------------------------
    def taylor(self, z0, N):
        l, m, c = self.l, self.m, self.c
        n4 = self.n == 4
        X, Y = [z0[0]], [z0[1]]
        V, W = ([z0[2]], [z0[3]]) if n4 else ([arb(0)], [arb(0)])
        for k in range(N + 1):
            r = range(k + 1)
            xx = sum((X[j] * X[k - j] for j in r), arb(0))
            xy = sum((X[j] * Y[k - j] for j in r), arb(0))
            yy = sum((Y[j] * Y[k - j] for j in r), arb(0))
            xv = sum((X[j] * V[k - j] for j in r), arb(0))
            yv = sum((Y[j] * V[k - j] for j in r), arb(0))
            xw = sum((X[j] * W[k - j] for j in r), arb(0))
            yw = sum((Y[j] * W[k - j] for j in r), arb(0))
            d = arb(k + 1)
            X.append((l * X[k] - Y[k] - 10 * xx + m * xy + yy) / d)
            Y.append((X[k] + xx + c * xy) / d)
            V.append((l * V[k] - 20 * xv + m * yv - W[k] + m * xw + 2 * yw) / d)
            W.append((V[k] + 2 * xv + c * yv + c * xw) / d)
        return [X, Y, V, W][: self.n]

    # -- Taylor coefficients with gradient w.r.t. the initial point --------
    def taylor_jet(self, Z, N):
        """Returns D[k] = 4x4 list: d c_k[i] / d z0[j], evaluated on the box Z."""
        l, m, c = self.l, self.m, self.c
        n = self.n

        def e(j):
            g = [arb(0)] * n
            g[j] = arb(1)
            return g

        # each series: list of (val, grad)
        S = [[(Z[i], e(i))] for i in range(n)]

        def conv(P, R, k):
            v = arb(0)
            g = [arb(0)] * n
            for j in range(k + 1):
                a, da = P[j]
                b, db = R[k - j]
                v += a * b
                for i in range(n):
                    g[i] += a * db[i] + b * da[i]
            return v, g

        def lin(terms, d):
            v = sum((co * t[0] for co, t in terms), arb(0)) / d
            g = [sum((co * t[1][i] for co, t in terms), arb(0)) / d for i in range(n)]
            return v, g

        X, Y = S[0], S[1]
        n4 = n == 4
        V, W = (S[2], S[3]) if n4 else (None, None)
        one = arb(1)
        for k in range(N):
            xx, xy, yy = conv(X, X, k), conv(X, Y, k), conv(Y, Y, k)
            nx = lin([(l, X[k]), (-one, Y[k]), (arb(-10), xx), (m, xy), (one, yy)], arb(k + 1))
            ny = lin([(one, X[k]), (one, xx), (c, xy)], arb(k + 1))
            if not n4:
                X.append(nx); Y.append(ny)
                continue
            xv, yv, xw, yw = conv(X, V, k), conv(Y, V, k), conv(X, W, k), conv(Y, W, k)
            d = arb(k + 1)
            nv = lin([(l, V[k]), (arb(-20), xv), (m, yv), (-one, W[k]), (m, xw), (arb(2), yw)], d)
            nw = lin([(one, V[k]), (arb(2), xv), (c, yv), (c, xw)], d)
            X.append(nx); Y.append(ny); V.append(nv); W.append(nw)
        return [[S[i][k][1] for i in range(n)] for k in range(N + 1)]


def mat_mul(Am, Bm):
    n, p, q = len(Am), len(Bm), len(Bm[0])
    return [[sum((Am[i][k] * Bm[k][j] for k in range(p)), arb(0)) for j in range(q)] for i in range(n)]


def mat_vec(Am, v):
    return [sum((Am[i][k] * v[k] for k in range(len(v))), arb(0)) for i in range(len(Am))]


def mid(a: arb) -> arb:
    return arb(a.mid())


class LSet:
    """z = c + B r."""

    def __init__(self, c, B, r):
        self.c, self.B, self.r = c, B, r

    def hull(self):
        n = len(self.c)
        Br = mat_vec(self.B, self.r)
        return [self.c[i] + Br[i] for i in range(n)]


def apriori(S: Sys, X, h: arb):
    """Find E with X + [0,h] F(E) strictly inside E (then every solution
    starting in X exists on [0,h] and stays in E)."""
    n = len(X)
    s = iv(0, h)
    f = S.F(X)
    b = [X[i] + s * f[i] for i in range(n)]
    for infl in (0.05, 0.5, 2, 8):
        Bx = []
        for i in range(n):
            w = (h * abs(f[i])).upper() * infl + X[i].rad() * 1e-6 + arb(1e-30)
            Bx.append(b[i] + iv(-w, w))
        for _ in range(8):
            fE = S.F(Bx)
            nb = [X[i] + s * fE[i] for i in range(n)]
            if all(inside(nb[i], Bx[i]) for i in range(n)):
                return Bx
            Bx = [Bx[i].union(nb[i]) for i in range(n)]
            Bx = [Bx[i] + iv(-(Bx[i].rad() * 0.05 * infl + arb(1e-30)), Bx[i].rad() * 0.05 * infl + arb(1e-30))
                  for i in range(n)]
    raise RuntimeError("apriori failed")


def lohner_step(S: Sys, L: LSet, hq: Q, N: int):
    h = A(hq)
    n = S.n
    X = L.hull()
    E = apriori(S, X, h)
    cs = S.taylor(L.c, N)
    Tc = []
    for i in range(n):
        acc = arb(0)
        for k in range(N, -1, -1):
            acc = acc * h + cs[i][k]
        Tc.append(acc)
    cE = S.taylor(E, N)
    R = [cE[i][N + 1] * h ** (N + 1) for i in range(n)]
    D = S.taylor_jet(X, N)
    J = [[arb(0)] * n for _ in range(n)]
    hp = arb(1)
    for k in range(N + 1):
        for i in range(n):
            for j in range(n):
                J[i][j] = J[i][j] + D[k][i][j] * hp
        hp = hp * h
    AB = mat_mul(J, L.B)
    s = [Tc[i] + R[i] for i in range(n)]
    m = [mid(v) for v in s]
    zz = [s[i] - m[i] for i in range(n)]
    Am = np.array([[float(AB[i][j].mid()) for j in range(n)] for i in range(n)])
    rr = np.array([float(L.r[j].rad()) for j in range(n)])
    sizes = np.linalg.norm(Am, axis=0) * rr
    perm = list(np.argsort(-sizes))
    Qf, _ = np.linalg.qr(Am[:, perm])
    Qa = arb_mat([[arb(float(Qf[i, j])) for j in range(n)] for i in range(n)])
    Qi = Qa.inv()
    Qinv = [[Qi[i, j] for j in range(n)] for i in range(n)]
    Bn = [[Qa[i, j] for j in range(n)] for i in range(n)]
    rn = [a + b for a, b in zip(mat_vec(mat_mul(Qinv, AB), L.r), mat_vec(Qinv, zz))]
    rem = max(abs(v).upper() for v in R)
    return LSet(m, Bn, rn), E, rem


def step_adaptive(S, L, hq, N, rem_tol):
    while True:
        try:
            Ln, E, rem = lohner_step(S, L, hq, N)
            if rem < rem_tol or hq < HMIN:
                return Ln, E, hq
        except RuntimeError:
            if hq < HMIN:
                raise
        hq = hq / 2


def contact(E):
    return (E[0].lower() <= 0 <= E[0].upper()) and (E[1].upper() > 0) and (E[1].lower() < 1)


def centre_root(S, L, hq, N):
    """Float estimate of the centre's crossing time inside [0,hq]."""
    cs = S.taylor(L.c, N)

    def xs(t):
        acc = 0.0
        for k in range(N, -1, -1):
            acc = acc * t + float(cs[0][k].mid())
        return acc
    lo, hi = 0.0, float(hq)
    if not (xs(lo) > 0 and xs(hi) < 0):
        return None
    for _ in range(80):
        mm = (lo + hi) / 2
        if xs(mm) > 0:
            lo = mm
        else:
            hi = mm
    return lo


def first_return_set(S: Sys, ylo: Q, yhi: Q, N=16, h=Q(1, 20), rem_tol=None, tmax=20):
    if rem_tol is None:
        rem_tol = arb(2) ** (-ctx.prec + 30)
    ym, yr = (ylo + yhi) / 2, (yhi - ylo) / 2
    n = S.n
    if hasattr(S, "initial"):
        L = S.initial(ym, yr)
    else:
        L = LSet([arb(0), A(ym), arb(0), arb(1)][:n],
                 [[arb(int(i == j)) for j in range(n)] for i in range(n)],
                 [arb(0), iv(-A(yr), A(yr)), arb(0), arb(0)][:n])
    t = Q(0)
    L, E, hq = step_adaptive(S, L, h, N, rem_tol)
    if not (S.F(E)[0].upper() < 0):
        raise RuntimeError("step 0: x' not negative")
    t += hq
    integ = getattr(S, "integrand", None)
    acc = A(hq) * integ(E) if integ else None
    nsteps = 1
    maxw = arb(0)
    hcur = h
    while True:
        if t > tmax:
            raise RuntimeError("no return")
        Ln, E, hq = step_adaptive(S, L, hcur, N, rem_tol)
        if (contact(E) or contact(Ln.hull())) and t > 1:
            fx = S.F(E)[0]
            xs0 = L.hull()[0]
            xe = Ln.hull()[0]
            mono = fx.upper() < 0 or fx.lower() > 0
            same = (xs0.lower() > 0 and xe.lower() > 0) or (xs0.upper() < 0 and xe.upper() < 0)
            if not (mono and same):
                if centre_root(S, L, hq, N) is None:
                    # contact of the enclosure only: shorten the step
                    if hq < HMIN:
                        raise RuntimeError(f"stuck near section at t={float(t)} E={[v.str(4) for v in E[:2]]} X={[v.str(4) for v in L.hull()[:2]]} fx={fx.str(3)}")
                    hcur = hq / 2
                    continue
                # final approach
                return final_window(S, L, t, hq, N, rem_tol, nsteps, acc)
        elif contact(E):
            fx = S.F(E)[0]
            xs0, xe = L.hull()[0], Ln.hull()[0]
            mono = fx.upper() < 0 or fx.lower() > 0
            same = (xs0.lower() > 0 and xe.lower() > 0) or (xs0.upper() < 0 and xe.upper() < 0)
            if not (mono and same):
                raise RuntimeError(f"contact before t=1 at t={float(t)} E={[v.str(3) for v in E[:2]]} x0={xs0.str(3)}")
        hcur = min(h, 2 * hq)
        if integ:
            acc = acc + A(hq) * integ(E)
        L, t = Ln, t + hq
        nsteps += 1
        maxw = max(maxw, max(v.rad() for v in L.hull()))


def final_window(S, L, t, hq, N, rem_tol, nsteps, acc=None):
    integ = getattr(S, "integrand", None)
    sstar = centre_root(S, L, hq, N)
    if sstar is None:
        raise RuntimeError("centre does not cross in contact step")
    X = L.hull()
    fx = abs(float(S.F(L.c)[0].mid()))
    xr = float(X[0].rad())
    eta = Q(max(6 * xr / fx, 1e-14)).limit_denominator(10**15)
    h1 = Q(sstar).limit_denominator(10**15) - eta
    if h1 > 0:
        L1, E1, _ = lohner_step(S, L, h1, N)
        if contact(E1):
            fxe = S.F(E1)[0]
            x0, x1 = L.hull()[0], L1.hull()[0]
            if not (fxe.upper() < 0 and x0.lower() > 0 and x1.lower() > 0):
                raise RuntimeError("pre-window contact")
        if integ:
            acc = acc + A(h1) * integ(E1)
        L, t = L1, t + h1
    elif h1 < 0:
        raise RuntimeError("eta too large")
    # window step
    _, Ew, _ = lohner_step(S, L, 2 * eta, N)
    Lend, _, _ = lohner_step(S, L, 2 * eta, N)
    Fw = S.F(Ew)
    xs0 = L.hull()[0]
    xe = Lend.hull()[0]
    ok = (Fw[0].upper() < 0 and Ew[1].lower() > 0 and Ew[1].upper() < 1
          and xs0.lower() > 0 and xe.upper() < 0)
    if not ok:
        raise RuntimeError(f"window failed: fx={Fw[0].str(3)} y={Ew[1].str(3)} x0={xs0.str(3)} xe={xe.str(3)}")
    LT, _, _ = lohner_step(S, L, eta, N)
    T = t + eta
    # affine evaluation at the crossing
    inv_fx = 1 / Fw[0]
    Iy = Fw[1] * inv_fx
    Iw = Fw[3] * inv_fx if S.n == 4 else None

    def at_cross(j, I):
        const = LT.c[j] - I * LT.c[0]
        val = const
        for i in range(S.n):
            val = val + (LT.B[j][i] - I * LT.B[0][i]) * LT.r[i]
        return val
    P = at_cross(1, Iy)
    dP = at_cross(3, Iw) if S.n == 4 else None
    extra = [at_cross(j, Fw[j] * inv_fx) for j in range(S.n)]
    xT = LT.hull()[0]
    tau = A(T) - xT * inv_fx
    if integ:
        acc = acc + iv(0, A(2 * eta)) * integ(Ew)
    return dict(P=P, dP=dP, tau=tau, steps=nsteps + 3, extra=extra, integral=acc)


def run_box(args):
    ylo, yhi, prec, N, var = args
    ctx.prec = prec
    S = Sys(var=var)
    t0 = time.time()
    try:
        r = first_return_set(S, ylo, yhi, N=N)
    except (RuntimeError, ZeroDivisionError, ValueError) as ex:
        return dict(ylo=str(ylo), yhi=str(yhi), ok=False, err=str(ex)[:300])
    P = r["P"]
    out = dict(ylo=str(ylo), yhi=str(yhi), ok=bool(P.lower() > 0 and P.upper() < 1),
               P_lo=P.lower().str(20), P_hi=P.upper().str(20),
               tau_lo=float(r["tau"].lower()), tau_hi=float(r["tau"].upper()))
    if var:
        g = r["dP"] - 1
        out.update(dPm1_lo=g.lower().str(12), dPm1_hi=g.upper().str(12),
                   dPm1_sign=("+" if g.lower() > 0 else "-" if g.upper() < 0 else "?"))
    out["secs"] = round(time.time() - t0, 2)
    return out


if __name__ == "__main__":
    a, b = Q(sys.argv[1]), Q(sys.argv[2])
    var = (sys.argv[3] == "var") if len(sys.argv) > 3 else True
    print(run_box((a, b, 128, 16, var)))
