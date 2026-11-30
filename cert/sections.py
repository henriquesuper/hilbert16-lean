#!/usr/bin/env python3
"""Section-to-section Lohner propagation (used for the large cycle, bracket 4).

A section is  {z_j = v,  lo < z_k < hi}  (j, k in {0, 1}, k != j).
A *leg* starts with the whole interval I of the source section and stops at
the first certified transversal crossing of the target section.  On every
step the enclosure E is checked against the forbidden section
Sigma_0 = {x = 0, 0 < y < 1} (no contact, or z strictly monotone with the
same strict sign at both ends of the step), so the composition of the legs is
the FIRST return to Sigma_0.  At the target, each trajectory has a unique
crossing in a window [T-eta, T+eta] (z_j' of fixed sign on E, z_j - v of
opposite strict signs on the start and end sets), and every quantity q is
evaluated by  q(tau) = q(T) - (z_j(T) - v) * mean_E(q'/z_j'),  affinely in r.
The image on the (1-dimensional) target section is an interval, so
restarting the next leg from its hull loses nothing but the tiny remainder.
"""
from __future__ import annotations

from fractions import Fraction as Q

from flint import arb, ctx

import lohner as Lh
from lohner import A, iv, LSet, lohner_step, step_adaptive, HMIN

SIGMA0 = (0, Q(0), Q(0), Q(1))   # (j, v, lo, hi)


def touches(E, sec):
    j, v, lo, hi = sec
    k = 1 - j
    # conservative: report contact unless it is certainly excluded
    excluded = (E[j].upper() < A(v)) or (E[j].lower() > A(v)) or \
        (E[k].upper() <= A(lo)) or (E[k].lower() >= A(hi))
    return not excluded


def no_cross(S, L, Ln, E, sec):
    """Certified: no trajectory of the step meets the section's line z_j = v."""
    j, v = sec[0], A(sec[1])
    f = S.F(E)[j]
    a, b = L.hull()[j] - v, Ln.hull()[j] - v
    mono = f.upper() < 0 or f.lower() > 0
    same = (a.lower() > 0 and b.lower() > 0) or (a.upper() < 0 and b.upper() < 0)
    return mono and same


def centre_root(S, L, hq, N, sec):
    j, v = sec[0], float(sec[1])
    cs = S.taylor(L.c, N)

    def zs(t):
        acc = 0.0
        for k in range(N, -1, -1):
            acc = acc * t + float(cs[j][k].mid())
        return acc - v
    lo, hi = 0.0, float(hq)
    if zs(lo) * zs(hi) >= 0:
        return None
    s0 = zs(lo)
    for _ in range(80):
        mm = (lo + hi) / 2
        if zs(mm) * s0 > 0:
            lo = mm
        else:
            hi = mm
    return lo


def on_line(L, sec):
    z = L.hull()[sec[0]]
    return z.rad() == 0 and z.mid() == A(sec[1]).mid() and A(sec[1]).rad() == 0


def leg(S, L, target, N=16, h=Q(1, 2), tmax=2000, rem_tol=None, forbid=SIGMA0):
    """Propagate L until the first crossing of `target`.  Returns the
    enclosures at the crossing (all coordinates) and the integral of
    S.integrand along the leg (if S has one)."""
    if rem_tol is None:
        rem_tol = arb(2) ** (-ctx.prec + 30)
    integ = getattr(S, "integrand", None)
    acc = arb(0)
    t = Q(0)
    hcur = h
    first = True
    start_on = {id(s): on_line(L, s) for s in (target, forbid) if s is not None}
    while True:
        if t > tmax:
            raise RuntimeError("leg: no crossing")
        Ln, E, hq = step_adaptive(S, L, hcur, N, rem_tol)

        def leaving(sec):
            # step 0 from exactly on the line z_j = v with z_j' of fixed sign on E
            f = S.F(E)[sec[0]]
            return first and start_on[id(sec)] and (f.upper() < 0 or f.lower() > 0)
        if forbid is not None and forbid is not target and touches(E, forbid):
            if not (no_cross(S, L, Ln, E, forbid) or leaving(forbid)):
                raise RuntimeError(f"forbidden contact at t={float(t)}")
        if (touches(E, target) or touches(Ln.hull(), target)) and not no_cross(S, L, Ln, E, target) \
                and not leaving(target):
            if centre_root(S, L, hq, N, target) is None:
                if hq < HMIN:
                    raise RuntimeError(f"stuck near target at t={float(t)} X={[v.str(3) for v in L.hull()]} E={[v.str(3) for v in E]}")
                hcur = hq / 2
                continue
            res = window(S, L, hq, N, target, forbid)
            res["integral"] = acc + res["integral_tail"]
            res["t"] = A(t) + res["dt"]
            return res
        if integ:
            acc = acc + A(hq) * integ(E)
        L, t = Ln, t + hq
        hcur = min(h, 2 * hq)
        first = False


def window(S, L, hq, N, sec, forbid):
    j, v, lo, hi = sec
    k = 1 - j
    vA = A(v)
    sstar = centre_root(S, L, hq, N, sec)
    X = L.hull()
    fj = abs(float(S.F(L.c)[j].mid()))
    eta = Q(max(6 * float(X[j].rad()) / fj, 1e-15)).limit_denominator(10**15)
    h1 = Q(sstar).limit_denominator(10**15) - eta
    integ = getattr(S, "integrand", None)
    tail = arb(0)
    sq = Q(sstar).limit_denominator(10**15)
    if h1 <= 0:
        # start the window at the current set: length sstar + eta, evaluate at sstar
        h1 = Q(0)
        wlen, toff = sq + eta, sq
    else:
        wlen, toff = 2 * eta, eta
    if h1 > 0:
        L1, E1, _ = lohner_step(S, L, h1, N)
        if touches(E1, sec) and not no_cross(S, L, L1, E1, sec):
            raise RuntimeError("pre-window contact")
        if forbid is not None and forbid is not sec and touches(E1, forbid) and not no_cross(S, L, L1, E1, forbid):
            raise RuntimeError("pre-window forbidden contact")
        if integ:
            tail = tail + A(h1) * integ(E1)
        L = L1
    Lend, Ew, _ = lohner_step(S, L, wlen, N)
    Fw = S.F(Ew)
    a0 = L.hull()[j] - vA
    a1 = Lend.hull()[j] - vA
    sgn = Fw[j].upper() < 0 or Fw[j].lower() > 0
    opp = (a0.lower() > 0 and a1.upper() < 0) or (a0.upper() < 0 and a1.lower() > 0)
    inrange = Ew[k].lower() > A(lo) and Ew[k].upper() < A(hi)
    if not (sgn and opp and inrange):
        raise RuntimeError(f"window failed sgn={sgn} opp={opp} inrange={inrange} Ek={Ew[k].str(3)}")
    if forbid is not None and forbid is not sec and touches(Ew, forbid) and not no_cross(S, L, Lend, Ew, forbid):
        raise RuntimeError("window touches forbidden section")
    LT, _, _ = lohner_step(S, L, toff, N)
    inv = 1 / Fw[j]
    vals = []
    for q in range(S.n):
        I = Fw[q] * inv
        val = (LT.c[q] - I * (LT.c[j] - vA))
        for i in range(S.n):
            val = val + (LT.B[q][i] - I * LT.B[j][i]) * LT.r[i]
        vals.append(val)
    vals[j] = vA
    if integ:
        tail = tail + iv(0, A(wlen)) * integ(Ew)
    xT = LT.hull()[j] - vA
    dt = A(h1 + toff) - xT * inv
    return dict(z=vals, integral_tail=tail, dt=dt)
