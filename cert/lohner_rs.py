#!/usr/bin/env python3
"""Time-rescaled Lohner enclosure for the large Yu-Zeng cycle (bracket 4).

The large cycle makes an excursion to y ~ 185 where |F| ~ 3e4.  Orbits (and
hence the first-return map P on {x=0, 0<y<1}) are unchanged if the field F is
multiplied by the positive function u = 1/(1+x^2+y^2).  We integrate the
polynomial system in z = (x, y, u):
    x' = u Fx,  y' = u Fy,  u' = -2 u^2 (x u Fx + y u Fy),
on the invariant set u = 1/(1+x^2+y^2).  The integral of u * div F,
    div F = lam + (5+delta) y + (c-20) x,
in rescaled time is accumulated from the step enclosures; it equals the
integral of div F in the ORIGINAL time, so at a fixed point y* of P,
    P'(y*) = exp(s(return))      (Floquet / Liouville; e.g. Perko, Sec. 3.4).
"""
from __future__ import annotations

import sys
import time
from fractions import Fraction as Q

from flint import arb, ctx

import lohner as Lh
from lohner import A, iv, LSet


class Jet:
    __slots__ = ("v", "g")

    def __init__(self, v, g):
        self.v, self.g = v, g

    def __add__(self, o):
        if isinstance(o, Jet):
            return Jet(self.v + o.v, [a + b for a, b in zip(self.g, o.g)])
        return Jet(self.v + o, self.g)
    __radd__ = __add__

    def __mul__(self, o):
        if isinstance(o, Jet):
            return Jet(self.v * o.v, [self.v * b + o.v * a for a, b in zip(self.g, o.g)])
        return Jet(self.v * o, [a * o for a in self.g])
    __rmul__ = __mul__

    def __truediv__(self, o):  # o scalar
        return Jet(self.v / o, [a / o for a in self.g])


class RSys:
    n = 3

    def __init__(self):
        self.l = A(Lh.LAM)
        self.m = A(5 + Lh.DELTA)
        self.c = A(-25 + 8 * Lh.EPS - 9 * Lh.DELTA)

    def F(self, z):
        x, y, u = z[0], z[1], z[2]
        l, m, c = self.l, self.m, self.c
        fx = l * x - y - 10 * x * x + m * x * y + y * y
        fy = x + x * x + c * x * y
        g1, g2 = u * fx, u * fy
        return [g1, g2, -2 * u * u * (x * g1 + y * g2)]

    def integrand(self, E):
        """u * div F on a box: integrating it in rescaled time gives the
        integral of div F in the original time."""
        x, y, u = E[0], E[1], E[2]
        return u * (self.l + self.m * y + (self.c - 20) * x)

    def _series(self, z0, N, zero):
        l, m, c = self.l, self.m, self.c
        X, Y, U = [z0[0]], [z0[1]], [z0[2]]
        FX, FY, G1, G2, UU, W = [], [], [], [], [], []

        def conv(P, R, k):
            acc = zero
            for j in range(k + 1):
                acc = acc + P[j] * R[k - j]
            return acc
        for k in range(N + 1):
            xx, xy, yy = conv(X, X, k), conv(X, Y, k), conv(Y, Y, k)
            FX.append(l * X[k] + (-1) * Y[k] + (-10) * xx + m * xy + yy)
            FY.append(X[k] + xx + c * xy)
            G1.append(conv(U, FX, k))
            G2.append(conv(U, FY, k))
            UU.append(conv(U, U, k))
            W.append(conv(X, G1, k) + conv(Y, G2, k))
            g3 = (-2) * conv(UU, W, k)
            d = arb(k + 1)
            X.append(G1[k] / d); Y.append(G2[k] / d); U.append(g3 / d)
        return [X, Y, U]

    def taylor(self, z0, N):
        return self._series(z0, N, arb(0))

    def taylor_jet(self, Z, N):
        n = 3
        z0 = [Jet(Z[i], [arb(int(i == j)) for j in range(n)]) for i in range(n)]
        zero = Jet(arb(0), [arb(0)] * n)
        ser = self._series(z0, N, zero)
        return [[ser[i][k].g for i in range(n)] for k in range(N + 1)]

    def initial(self, ym, yr):
        m0, rho = A(ym), A(yr)
        u0 = 1 / (1 + m0 * m0)
        du = -2 * m0 * u0 * u0
        dum = arb(du.mid())
        err = (abs(du - dum) * rho + rho * rho).upper()   # |u''| <= 2
        B = [[arb(int(i == j)) for j in range(3)] for i in range(3)]
        B[2][1] = dum
        return LSet([arb(0), m0, u0], B, [arb(0), iv(-rho, rho), iv(-err, err)])


def run_box(args):
    ylo, yhi, prec, N = args
    ctx.prec = prec
    S = RSys()
    t0 = time.time()
    try:
        r = Lh.first_return_set(S, ylo, yhi, N=N, h=Q(1, 2), tmax=2000)
    except (RuntimeError, ZeroDivisionError, ValueError) as ex:
        return dict(ylo=str(ylo), yhi=str(yhi), ok=False, err=str(ex)[:300])
    P = r["P"]
    s = r["integral"]
    return dict(ylo=str(ylo), yhi=str(yhi), ok=bool(P.lower() > 0 and P.upper() < 1),
                P_lo=P.lower().str(20), P_hi=P.upper().str(20),
                divint_lo=s.lower().str(12), divint_hi=s.upper().str(12),
                divint_sign=("+" if s.lower() > 0 else "-" if s.upper() < 0 else "?"),
                tau_rescaled_lo=float(r["tau"].lower()), tau_rescaled_hi=float(r["tau"].upper()),
                secs=round(time.time() - t0, 2))


if __name__ == "__main__":
    print(run_box((Q(sys.argv[1]), Q(sys.argv[2]), 128, 16)))


# ---------------------------------------------------------------------------
# section chain for the large cycle
# ---------------------------------------------------------------------------
import sections as Sc

CHAIN4 = [
    (1, Q(1), Q(-3), Q(0)),       # y = 1, ascending branch (x < 0)
    (1, Q(10), Q(-10), Q(0)),
    (1, Q(50), Q(-30), Q(0)),
    (0, Q(0), Q(100), Q(400)),    # top: x = 0, y in (100, 400)
    (1, Q(50), Q(10), Q(80)),     # descending branch (x > 0)
    (1, Q(10), Q(10), Q(60)),
    (1, Q(1), Q(1), Q(30)),
    Sc.SIGMA0,
]


def initial_on(S, sec, I: arb):
    """Lohner set for the points of section `sec` whose free coordinate s is
    in I = m0 +/- rho:  z = (v, s, u(s)) or (s, v, u(s)),  u = 1/(a + s^2),
    a = 1 + v^2.  u is linearised at m0 with a rigorous Lagrange error."""
    j, v = sec[0], A(sec[1])
    m0 = arb(I.mid())
    rho = arb(I.rad())
    a = 1 + v * v
    u0 = 1 / (a + m0 * m0)
    du = -2 * m0 * u0 * u0
    dum = arb(du.mid())
    upp = (6 * I * I - 2 * a) / (a + I * I) ** 3
    err = (abs(du - dum) * rho + abs(upp) * rho * rho / 2).upper()
    B = [[arb(int(p == q)) for q in range(3)] for p in range(3)]
    k = 1 - j
    B[2][k] = dum
    c = [arb(0)] * 3
    c[j], c[k], c[2] = v, m0, u0
    r = [arb(0)] * 3
    r[k] = iv(-rho, rho)
    r[2] = iv(-err, err)
    return LSet(c, B, r)


def chain_box(args):
    ylo, yhi, prec, N = args
    ctx.prec = prec
    S = RSys()
    t0 = time.time()
    I = A(ylo).union(A(yhi))
    sec = Sc.SIGMA0
    total = arb(0)
    log = []
    try:
        for tgt in CHAIN4:
            L = initial_on(S, sec, I)
            r = Sc.leg(S, L, tgt, N=N, h=Q(1, 2))
            k = 1 - tgt[0]
            I = r["z"][k]
            total = total + r["integral"]
            log.append(I.str(6))
            sec = tgt
    except (RuntimeError, ZeroDivisionError, ValueError) as ex:
        return dict(ylo=str(ylo), yhi=str(yhi), ok=False, err=str(ex)[:300], log=log)
    P = I
    return dict(ylo=str(ylo), yhi=str(yhi), ok=bool(P.lower() > 0 and P.upper() < 1),
                P_lo=P.lower().str(15), P_hi=P.upper().str(15),
                divint_lo=total.lower().str(10), divint_hi=total.upper().str(10),
                divint_sign=("+" if total.lower() > 0 else "-" if total.upper() < 0 else "?"),
                sections=log, secs=round(time.time() - t0, 2))
