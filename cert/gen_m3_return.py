#!/usr/bin/env python3
"""M3 generator: certified first return of the Yu-Zeng field to {0} x (0,1).

Adaptive step size (largest candidate step whose Taylor remainder ball is below TOL and whose
window-avoidance test passes), then a crossing step with a time ball [t1, t2] around the zero
of x.  Mirrors Hilbert16/Ode/{Step,Crossing}.lean bit for bit; Lean re-checks everything with
`decide +kernel`.  This script is untrusted.

usage: gen_m3_return.py Y_NUM Y_DEN NAME OUT.lean [ORDER] [TOL] [PREC] [HD] [CHUNK]
"""
import sys, time
from fractions import Fraction
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from gen_m2_steps import (ZERO, add, mul, ofint, ofrat, npow, getd, jets, horner, zval, inclB,
                          yzQB, make_step, lb, lpair, as_float)

CANDS = (256, 224, 192, 160, 128, 112, 96, 80, 64, 48, 32, 24, 16, 12, 8, 4)

def posB(b): return (not b[0]) and b[2] < b[1]
def negB(b): return b[0] and b[2] < b[1]
def nonposB(b): return zval(b) + b[2] <= 0
def nonnegB(b): return zval(b) - b[2] >= 0

def dxE(p, Q, st): return jets(p, Q, st["E"][0], st["E"][1], st["N"] + 1)[0][1]

def avoidB(p, Q, st, X0):
    F = dxE(p, Q, st); E = st["E"]; X1 = st["X1"]
    return (negB(E[1]) or posB(E[0]) or negB(E[0]) or
            (negB(F) and (nonposB(X0[0]) or posB(X1[0]))) or
            (posB(F) and (nonnegB(X0[0]) or negB(X1[0]))))

def remrad(p, Q, st):
    N = st["N"]; jE = jets(p, Q, st["E"][0], st["E"][1], N + 1)
    Hn = npow(p, ofrat(p, st["hn"], st["hd"]), N + 1)
    return max(mul(p, Hn, getd(jE[0], N + 1))[2], mul(p, Hn, getd(jE[1], N + 1))[2])

def outAt(p, Q, N, X0, E, T):
    jE = jets(p, Q, E[0], E[1], N + 1)
    jX = jets(p, Q, X0[0], X0[1], N)
    Hn = npow(p, T, N + 1)
    return (add(horner(p, jX[0], T), mul(p, Hn, getd(jE[0], N + 1))),
            add(horner(p, jX[1], T), mul(p, Hn, getd(jE[1], N + 1))))

def xzero(p, Q, N, X0):
    """Zero of the centre Taylor polynomial of x (float Newton), or None."""
    jX = jets(p, Q, X0[0], X0[1], N)
    cs = [zval(b) / 2.0 ** p for b in jX[0]]
    P = lambda t: sum(c * t ** k for k, c in enumerate(cs))
    D = lambda t: sum(k * c * t ** (k - 1) for k, c in enumerate(cs) if k)
    t = 0.0
    for _ in range(60):
        d = D(t)
        if d == 0: return None
        t -= P(t) / d
    return t if abs(P(t)) < 1e-12 else None

D24 = 10 ** 24
def bnds(p, b):
    lo = ((zval(b) - b[2]) * D24) >> p
    hi = -((-(zval(b) + b[2]) * D24) >> p)
    return lo, hi

def try_cross(p, Q, N, hd, X, tol):
    s = xzero(p, Q, N, X)
    if s is None or s <= 0 or s > CANDS[0] / hd: return None
    for fac in (1.25, 1.5, 2.0):
        hn = int(s * fac * hd) + 1
        try: st = make_step(p, Q, N, hn, hd, X)
        except RuntimeError: continue
        if not negB(dxE(p, Q, st)): continue
        radx = max(X[0][2], st["X1"][0][2]) / 2.0 ** p
        w = 8 * radx / 0.02 + 1e-30
        for _ in range(40):
            c = int(round(s * 2 ** p)); r = int(w * 2 ** p) + 1
            if r > c or (c + r) * hd > hn * 2 ** p: break
            T1, T2, Tb = (False, c - r, 0), (False, c + r, 0), (False, c, r)
            o1 = outAt(p, Q, N, X, st["E"], T1); o2 = outAt(p, Q, N, X, st["E"], T2)
            if posB(o1[0]) and negB(o2[0]):
                ob = outAt(p, Q, N, X, st["E"], Tb)
                return dict(step=st, c=c, r=r, P=bnds(p, ob[1]), Pball=ob[1])
            w *= 2
    return None

def run(p, N, tol, hd, y0n, y0d):
    Q = yzQB(p)
    X0 = (ofint(p, 0), ofrat(p, y0n, y0d))
    X = X0; data = []; seen_neg_y = False
    while True:
        if seen_neg_y and zval(X[0]) > 0 and zval(X[1]) > 0:
            cr = try_cross(p, Q, N, hd, X, tol)
            if cr is not None:
                return X0, data, X, cr
        chosen = None
        for hn in CANDS:
            try: st = make_step(p, Q, N, hn, hd, X)
            except RuntimeError: continue
            if remrad(p, Q, st) <= tol * 2 ** p and avoidB(p, Q, st, X):
                chosen = st; break
        if chosen is None: raise RuntimeError("no admissible step at %r" % (X,))
        data.append(chosen); X = chosen["X1"]
        if zval(X[1]) < 0: seen_neg_y = True
        if len(data) > 2000: raise RuntimeError("too many steps")

def sd(st):
    return "⟨%d, %d, %d, %d, %s,\n   %s⟩" % (st["N"], st["hn"], st["hd"], st["A"],
                                          lpair(st["E"]), lpair(st["X1"]))

def main():
    y0n, y0d = int(sys.argv[1]), int(sys.argv[2])
    name, outf = sys.argv[3], sys.argv[4]
    N = int(sys.argv[5]) if len(sys.argv) > 5 else 20
    tol = float(sys.argv[6]) if len(sys.argv) > 6 else 1e-20
    p = int(sys.argv[7]) if len(sys.argv) > 7 else 128
    hd = int(sys.argv[8]) if len(sys.argv) > 8 else 1024
    C = int(sys.argv[9]) if len(sys.argv) > 9 else 8
    t0 = time.time()
    X0, data, XK, cr = run(p, N, tol, hd, y0n, y0d)
    gen_time = time.time() - t0
    st = cr["step"]
    S = sum(s["hn"] for s in data)
    T = Fraction(S, hd)
    tau_lo = T + Fraction(cr["c"] - cr["r"], 2 ** p)
    tau_hi = T + Fraction(cr["c"] + cr["r"], 2 ** p)
    Tend = T + Fraction(st["hn"], hd)
    # decimal outer bounds for tau (12 digits)
    Dt = 10 ** 15
    tlo = Fraction((tau_lo.numerator * Dt) // tau_lo.denominator, Dt)
    thi = Fraction(-((-tau_hi.numerator * Dt) // tau_hi.denominator), Dt)
    Pl, Ph = cr["P"]
    y0 = Fraction(y0n, y0d)
    chunks = [data[i:i + C] for i in range(0, len(data), C)]
    K = len(chunks)
    starts = [X0]
    for ch in chunks: starts.append(ch[-1]["X1"])
    assert starts[-1] == XK
    with open(outf, "w") as f:
        w = f.write
        w("-- generated by cert/gen_m3_return.py %s\n" % " ".join(sys.argv[1:]))
        w("-- Data only; every claim is re-checked by the Lean kernel (`decide +kernel`).\n")
        w("import Hilbert16.Ode.YuZengReturn\n\nopen Set\n\nnamespace H16Num\n\n")
        w("-- the linter walks the (large) certificate terms and overflows the recursion limit\n")
        w("set_option linter.constructorNameAsVariable false\n\n")
        w("/-- Initial box: `x = 0`, `y = %d/%d`. -/\n" % (y0n, y0d))
        w("def %s_X0 : B × B := (B.ofInt %d 0, B.ofRat %d %d %d)\n\n" % (name, p, p, y0n, y0d))
        for i, ch in enumerate(chunks):
            w("/-- Steps %d–%d (order %d, adaptive steps `hn/%d`, precision 2^-%d). -/\n" %
              (i * C, i * C + len(ch) - 1, N, hd, p))
            w("def %s_c%d : List StepData := [\n" % (name, i))
            w(",\n".join("  " + sd(s) for s in ch))
            w("]\n\n")
            w("def %s_X%d : B × B := %s\n\n" % (name, i + 1, lpair(starts[i + 1])))
            w("theorem %s_chk%d : checkChainA %d (yzQB %d) %s_X%d %s_c%d = true := by\n  decide +kernel\n\n"
              % (name, i, p, p, name, i, name, i))
            w("theorem %s_last%d : chainLast %s_X%d %s_c%d = %s_X%d := by decide +kernel\n\n"
              % (name, i, name, i, name, i, name, i + 1))
        w("/-- The chain (%d steps, total time %s). -/\ndef %s : List StepData := %s\n\n" %
          (len(data), T, name, " ++ (".join("%s_c%d" % (name, i) for i in range(K)) + ")" * (K - 1)))
        chk = "%s_chk%d" % (name, K - 1)
        for i in reversed(range(K - 1)):
            chk = "checkChainA_append_of %s_chk%d %s_last%d (%s)" % (name, i, name, i, chk)
        w("theorem %s_check : checkChainA %d (yzQB %d) %s_X0 %s = true :=\n  %s\n\n" %
          (name, p, p, name, name, chk))
        lst = "%s_last%d" % (name, K - 1)
        for i in reversed(range(K - 1)):
            lst = "(chainLast_append_of %s_last%d).trans (%s)" % (name, i, lst)
        w("theorem %s_lastAll : chainLast %s_X0 %s = %s_X%d :=\n  %s\n\n" % (name, name, name, name, K, lst))
        w("/-- The crossing step and the time ball around the return. -/\n")
        w("def %s_cross : CrossData :=\n  ⟨%s,\n   %d, %d, %d, %d, %d, %d⟩\n\n" %
          (name, sd(st), cr["c"], cr["r"], Pl, D24, Ph, D24))
        w("theorem %s_crossChk : %s_cross.check %d (yzQB %d) %s_X%d = true := by\n  decide +kernel\n\n"
          % (name, name, p, p, name, K))
        ctx = dict(name=name, p=p, K=K, S=S, hd=hd, y0n=y0n, y0d=y0d,
                   Tn=Tend.numerator, Td=Tend.denominator,
                   tlon=tlo.numerator, tlod=tlo.denominator, thin=thi.numerator, thid=thi.denominator,
                   Pl=Pl, Ph=Ph, D=D24, hn=st["hn"])
        w("""/-- **Kernel-checked first return at `y = %(y0n)d/%(y0d)d`.** A solution from `(0, y)` exists on
`[0, T]`; every such solution leaves the section, avoids the window `{0} × (0, 1)` on `(0, τ)`,
and returns to it transversally (`ẋ < 0`) at a time `τ` in the stated interval, at the
height `P` in the stated interval. -/
theorem %(name)s_return :
    (∃ γ : ℝ → ℝ × ℝ, γ 0 = verticalSection 0 (%(y0n)d / %(y0d)d) ∧
      IsIntegralCurveOn γ (aut yuZengSystem.toFun) (Icc 0 (%(Tn)d / %(Td)d))) ∧
    ∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (aut yuZengSystem.toFun) (Icc 0 (%(Tn)d / %(Td)d)) →
      γ 0 = verticalSection 0 (%(y0n)d / %(y0d)d) →
      ∃ τ ∈ Ioo (%(tlon)d / %(tlod)d : ℝ) (%(thin)d / %(thid)d),
      ∃ P ∈ Icc (%(Pl)d / %(D)d : ℝ) (%(Ph)d / %(D)d),
        ReturnAt yuZengSystem.toFun (verticalSection 0) yzWindow (%(y0n)d / %(y0d)d) γ τ P ∧
        (yuZengSystem.toFun (γ τ)).1 < 0 ∧ τ ≤ %(Tn)d / %(Td)d := by
  have hX : Mem2 %(p)d %(name)s_X0 ((0 : ℝ), (%(y0n)d / %(y0d)d : ℝ)) := by
    have := mem2_startY %(p)d %(y0n)d %(y0d)d; push_cast at this; exact this
  have hx : %(name)s_cross.check %(p)d (yzQB %(p)d) (chainLast %(name)s_X0 %(name)s) = true := by
    rw [%(name)s_lastAll]; exact %(name)s_crossChk
  have hsd : sameDen %(hd)d %(name)s = true := by decide +kernel
  have hS : sumHn %(name)s = %(S)d := by decide +kernel
  have hT : chainTime %(name)s + %(name)s_cross.step.h = %(Tn)d / %(Td)d := by
    rw [chainTime_sameDen hsd, hS]; simp only [StepData.h, %(name)s_cross]; norm_num
  have ht1 : (%(tlon)d / %(tlod)d : ℝ) ≤ chainTime %(name)s + %(name)s_cross.t1 %(p)d := by
    rw [chainTime_sameDen hsd, hS]; simp only [CrossData.t1, %(name)s_cross]; norm_num
  have ht2 : chainTime %(name)s + %(name)s_cross.t2 %(p)d ≤ (%(thin)d / %(thid)d : ℝ) := by
    rw [chainTime_sameDen hsd, hS]; simp only [CrossData.t2, %(name)s_cross]; norm_num
  obtain ⟨ex, all⟩ := yz_return_of_cert hX %(name)s_check hx
    (by simp only [%(name)s_cross]; norm_num) (by simp only [%(name)s_cross]; norm_num)
  rw [hT] at ex all
  refine ⟨ex, fun γ hγ h0 => ?_⟩
  obtain ⟨τ, ⟨hτ1, hτ2⟩, P, hP, hR, hdx, hτT⟩ := all γ hγ h0
  refine ⟨τ, ⟨by linarith, by linarith⟩, P, ?_, hR, hdx, hτT⟩
  simpa only [%(name)s_cross, Int.cast_ofNat, Nat.cast_ofNat] using hP

/-- **Any** local Poincaré map whose bracket contains `y = %(y0n)d/%(y0d)d` has, at `y`, exactly
this return: `Φ.τ y` and `Φ.P y` lie in the certified intervals. -/
theorem %(name)s_endpoint {a b : ℝ}
    (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow a b)
    (hy : (%(y0n)d / %(y0d)d : ℝ) ∈ Icc a b) :
    Φ.τ (%(y0n)d / %(y0d)d) ∈ Ioo (%(tlon)d / %(tlod)d : ℝ) (%(thin)d / %(thid)d) ∧
    Φ.P (%(y0n)d / %(y0d)d) ∈ Icc (%(Pl)d / %(D)d : ℝ) (%(Ph)d / %(D)d) := by
  obtain ⟨⟨γ, h0, hγ⟩, all⟩ := %(name)s_return
  obtain ⟨τ, hτ, P, hP, hR, -, -⟩ := all γ hγ h0
  obtain ⟨e1, e2⟩ := LocalPoincareMap.eq_of_return yuZengSystem_locallyLipschitz Φ
    (injOn_verticalSection 0 yzWindow) hy hR.solves le_rfl hR.τ_pos hR.init hR.ret hR.ret_mem
    hR.avoid
  exact ⟨e1 ▸ hτ, e2 ▸ hP⟩

end H16Num
""" % ctx)
    def fl(fr): return float(fr)
    print("steps=%d (chunks %d), T_K=%s=%.12f, crossing hn=%d/%d" % (len(data), K, T, fl(T), st["hn"], hd))
    print("final chain radius x=%.3g y=%.3g" % (XK[0][2] / 2.0 ** p, XK[1][2] / 2.0 ** p))
    print("tau in (%.15f, %.15f) width %.3g" % (fl(tau_lo), fl(tau_hi), fl(tau_hi - tau_lo)))
    print("P in [%.15e, %.15e] radius %.3g" % (Pl / D24, Ph / D24, cr["Pball"][2] / 2.0 ** p))
    print("P - y in [%.6e, %.6e]" % (fl(Fraction(Pl, D24) - y0), fl(Fraction(Ph, D24) - y0)))
    print("step sizes:", sorted(set(s["hn"] for s in data)), "generator %.1fs" % gen_time)

if __name__ == "__main__":
    main()
