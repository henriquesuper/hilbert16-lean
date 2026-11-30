#!/usr/bin/env python3
"""M4 generator: certified first returns for EVERY point of a bracket [a, b] of {x = 0}.

The bracket is cut into NBOX segments; each segment {0} x [c - rho, c + rho] is pushed through the
flow as a pair of affine forms with one noise symbol (Hilbert16/Ode/{Affine,AffStep}.lean), with
adaptive steps, window avoidance on ball hulls, and an affine crossing step.  Mirrors the Lean
definitions bit for bit; Lean re-checks everything with `decide +kernel`.  Untrusted.

usage: gen_m4_bracket.py A_NUM B_NUM DEN NBOX PREFIX OUTDIR [ORDER] [TOL] [PREC] [HD] [CHUNK]
Writes OUTDIR/<Prefix>Box<j>.lean and OUTDIR/<Prefix>Bracket.lean (module Hilbert16.Ode.*).
"""
import sys, time, os
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_m3_return as G
from gen_m2_steps import (ZERO, add, mul, divnat, ofint, ofrat, npow, getd, jets, zval, yzQB,
                          make_step, lb, lpair)

P = 128

def U(): return (False, 1 << P, 1 << P)
def az(): return (ZERO, ZERO)
def aadd(a, b): return (add(a[0], b[0]), add(a[1], b[1]))
def amul(a, b):
    return (add(mul(P, a[0], b[0]), mul(P, mul(P, a[1], b[1]), U())),
            add(mul(P, a[0], b[1]), mul(P, a[1], b[0])))
def adiv(a, k): return (divnat(a[0], k), divnat(a[1], k))
def aconv(xs, ys):
    acc = az()
    for u, v in zip(xs, list(reversed(ys))): acc = aadd(acc, amul(u, v))
    return acc
def arow(c, u, v, w1, w2, w3):
    return aadd(aadd(aadd(aadd(amul(c[0], u), amul(c[1], v)), amul(c[2], w1)), amul(c[3], w2)),
                amul(c[4], w3))
def ajets(Q, x0, y0, n):
    Qa = ([(q, ZERO) for q in Q[0]], [(q, ZERO) for q in Q[1]])
    xs, ys = [x0], [y0]
    for k in range(n):
        xk, yk = xs[k], ys[k]
        xx, xy, yy = aconv(xs, xs), aconv(xs, ys), aconv(ys, ys)
        xs.append(adiv(arow(Qa[0], xk, yk, xx, xy, yy), k + 1))
        ys.append(adiv(arow(Qa[1], xk, yk, xx, xy, yy), k + 1))
    return xs, ys
def ahorner(cs, h):
    acc = az()
    for c in reversed(cs): acc = aadd(c, amul(acc, h))
    return acc
def hull(a): return add(a[0], (False, 0, a[1][1] + a[1][2]))
def hull2(X): return (hull(X[0]), hull(X[1]))
def aout(Q, N, X0, E, T):
    jE = jets(P, Q, E[0], E[1], N + 1); jX = ajets(Q, X0[0], X0[1], N)
    Hn = npow(P, T, N + 1); Ta = (T, ZERO)
    return (aadd(ahorner(jX[0], Ta), (mul(P, Hn, getd(jE[0], N + 1)), ZERO)),
            aadd(ahorner(jX[1], Ta), (mul(P, Hn, getd(jE[1], N + 1)), ZERO)))
def astep(Q, N, hn, hd, X0):
    st = make_step(P, Q, N, hn, hd, hull2(X0))
    st["X1"] = aout(Q, N, X0, st["E"], ofrat(P, hn, hd))
    return st
def avoid(Q, st, X0):
    s1 = dict(st); s1["X1"] = hull2(st["X1"])
    return G.avoidB(P, Q, s1, hull2(X0))

def across(Q, N, hd, X):
    H = hull2(X)
    s = G.xzero(P, Q, N, H)
    if s is None or s <= 0 or s > G.CANDS[0] / hd: return None
    for fac in (1.25, 1.5, 2.0, 3.0):
        hn = int(s * fac * hd) + 1
        try: st = astep(Q, N, hn, hd, X)
        except RuntimeError: continue
        if not G.negB(G.dxE(P, Q, st)): continue
        w = max(H[0][2] / 2.0 ** P, 1e-30) / 0.01
        for _ in range(80):
            c = int(round(s * 2 ** P)); r = int(w * 2 ** P) + 1
            if r > c or (c + r) * hd > hn * 2 ** P: break
            o1 = aout(Q, N, X, st["E"], (False, c - r, 0)); o2 = aout(Q, N, X, st["E"], (False, c + r, 0))
            if G.posB(hull(o1[0])) and G.negB(hull(o2[0])):
                ob = aout(Q, N, X, st["E"], (False, c, r))
                return dict(step=st, c=c, r=r, P=G.bnds(P, hull(ob[1])), Pball=hull(ob[1]))
            w *= 1.3
    return None

def run(Q, N, tol, hd, X0):
    X = X0; data = []; seen = False
    while True:
        H = hull2(X)
        if seen and zval(H[0]) > 0 and zval(H[1]) > 0:
            cr = across(Q, N, hd, X)
            if cr is not None: return data, X, cr
        ch = None
        for hn in G.CANDS:
            try: st = astep(Q, N, hn, hd, X)
            except RuntimeError: continue
            if G.remrad(P, Q, st) <= tol * 2 ** P and avoid(Q, st, X): ch = st; break
        if ch is None: raise RuntimeError("no admissible step")
        data.append(ch); X = ch["X1"]
        if zval(hull(X[1])) < 0: seen = True
        if len(data) > 1000: raise RuntimeError("too many steps")

def laf(a): return "(%s, %s)" % (lb(a[0]), lb(a[1]))
def laf2(X): return "(%s, %s)" % (laf(X[0]), laf(X[1]))
def sd(st): return "⟨%d, %d, %d, %d, %s,\n   %s⟩" % (st["N"], st["hn"], st["hd"], st["A"],
                                                    lpair(st["E"]), laf2(st["X1"]))

def fr(x): return "(%d / %d : ℝ)" % (x.numerator, x.denominator)

def emit_box(path, name, yl, yh, N, tol, hd, C):
    Q = yzQB(P)
    cm = int(((yl + yh) / 2) * 2 ** P)
    rm = -(-((yh - yl) / 2) * 2 ** P // 1) + 2
    rm = int(rm)
    assert Fraction(cm - rm, 2 ** P) <= yl and yh <= Fraction(cm + rm, 2 ** P)
    X0 = ((ZERO, ZERO), ((False, cm, 0), (False, rm, 0)))
    t0 = time.time()
    data, XK, cr = run(Q, N, tol, hd, X0)
    st = cr["step"]
    S = sum(s["hn"] for s in data); T = Fraction(S, hd)
    tl = T + Fraction(cr["c"] - cr["r"], 2 ** P); th = T + Fraction(cr["c"] + cr["r"], 2 ** P)
    Dt = 10 ** 12
    tlo = Fraction((tl.numerator * Dt) // tl.denominator, Dt)
    thi = Fraction(-((-th.numerator * Dt) // th.denominator), Dt)
    Pl, Ph = cr["P"]
    chunks = [data[i:i + C] for i in range(0, len(data), C)]; K = len(chunks)
    starts = [X0] + [ch[-1]["X1"] for ch in chunks]
    seg = "segBox %d %d" % (cm, rm)
    def Xn(i): return seg if i == 0 else "%s_X%d" % (name, i)
    with open(path, "w") as f:
        w = f.write
        w("-- generated by cert/gen_m4_bracket.py (box %s: y in [%s, %s])\n" % (name, yl, yh))
        w("-- Data only; every claim is re-checked by the Lean kernel (`decide +kernel`).\n")
        w("import Hilbert16.Ode.AffStep\n\nopen Set\n\nnamespace H16Num\n\n")
        w("set_option linter.constructorNameAsVariable false\n\n")
        for i, ch in enumerate(chunks):
            w("def %s_c%d : List AStepData := [\n%s]\n\n" % (name, i, ",\n".join("  " + sd(s) for s in ch)))
            w("def %s_X%d : AF2 := %s\n\n" % (name, i + 1, laf2(starts[i + 1])))
            w("theorem %s_chk%d : checkChainAff %d (yzQB %d) (%s) %s_c%d = true := by\n  decide +kernel\n\n"
              % (name, i, P, P, Xn(i), name, i))
            w("theorem %s_last%d : chainLastAff (%s) %s_c%d = %s_X%d := by decide +kernel\n\n"
              % (name, i, Xn(i), name, i, name, i + 1))
        w("def %s : List AStepData := %s\n\n" %
          (name, " ++ (".join("%s_c%d" % (name, i) for i in range(K)) + ")" * (K - 1)))
        chk = "%s_chk%d" % (name, K - 1)
        for i in reversed(range(K - 1)):
            chk = "checkChainAff_append_of %s_chk%d %s_last%d (%s)" % (name, i, name, i, chk)
        w("theorem %s_check : checkChainAff %d (yzQB %d) (%s) %s = true :=\n  %s\n\n" % (name, P, P, seg, name, chk))
        lst = "%s_last%d" % (name, K - 1)
        for i in reversed(range(K - 1)):
            lst = "(chainLastAff_append_of %s_last%d).trans (%s)" % (name, i, lst)
        w("theorem %s_lastAll : chainLastAff (%s) %s = %s_X%d :=\n  %s\n\n" % (name, seg, name, name, K, lst))
        w("def %s_cross : ACross :=\n  ⟨%s,\n   %d, %d, %d, %d, %d, %d⟩\n\n" %
          (name, sd(st), cr["c"], cr["r"], Pl, 10 ** 24, Ph, 10 ** 24))
        w("theorem %s_crossChk : %s_cross.check %d (yzQB %d) %s_X%d = true := by\n  decide +kernel\n\n"
          % (name, name, P, P, name, K))
        ctx = dict(name=name, p=P, seg=seg, S=S, hd=hd, cm=cm, rm=rm, yl=fr(yl), yh=fr(yh),
                   tlo=fr(tlo), thi=fr(thi), Pl=Pl, Ph=Ph, D=10 ** 24)
        w("""/-- **Kernel-checked first returns for every `y` in `%(yl)s ≤ y ≤ %(yh)s`.** -/
theorem %(name)s_box : ∀ y ∈ Icc %(yl)s %(yh)s, ∃ γ : ℝ → ℝ × ℝ, ∃ τ P : ℝ,
    ReturnAt yuZengSystem.toFun (verticalSection 0) yzWindow y γ τ P ∧
    %(tlo)s < τ ∧ τ < %(thi)s ∧ (%(Pl)d / %(D)d : ℝ) ≤ P ∧ P ≤ (%(Ph)d / %(D)d : ℝ) := by
  intro y hy
  have hx : %(name)s_cross.check %(p)d (yzQB %(p)d) (chainLastAff (%(seg)s) %(name)s) = true := by
    rw [%(name)s_lastAll]; exact %(name)s_crossChk
  have hsd : sameDen %(hd)d (%(name)s.map AStepData.toSD) = true := by decide +kernel
  have hS : sumHn (%(name)s.map AStepData.toSD) = %(S)d := by decide +kernel
  have hT : chainTimeAff %(name)s = (%(S)d : ℝ) / %(hd)d := by
    unfold chainTimeAff; rw [chainTime_sameDen hsd, hS]; norm_num
  have hy' : y ∈ Icc ((((%(cm)d : ℕ) : ℝ) - ((%(rm)d : ℕ) : ℝ)) / 2 ^ %(p)d)
      ((((%(cm)d : ℕ) : ℝ) + ((%(rm)d : ℕ) : ℝ)) / 2 ^ %(p)d) :=
    ⟨le_trans (by norm_num) hy.1, le_trans hy.2 (by norm_num)⟩
  obtain ⟨γ, τ, ⟨hτ1, hτ2⟩, P, ⟨hP1, hP2⟩, hR⟩ := yz_seg_return (by norm_num) %(name)s_check hx
    (by simp only [%(name)s_cross]; norm_num) (by simp only [%(name)s_cross]; norm_num) y hy'
  rw [hT] at hτ1 hτ2
  have ht1 : %(tlo)s ≤ (%(S)d : ℝ) / %(hd)d + %(name)s_cross.t1 %(p)d := by
    simp only [ACross.t1, %(name)s_cross]; norm_num
  have ht2 : (%(S)d : ℝ) / %(hd)d + %(name)s_cross.t2 %(p)d ≤ %(thi)s := by
    simp only [ACross.t2, %(name)s_cross]; norm_num
  simp only [%(name)s_cross] at hP1 hP2
  push_cast at hP1 hP2
  exact ⟨γ, τ, P, hR, by linarith, by linarith, hP1, hP2⟩

end H16Num
""" % ctx)
    info = dict(name=name, steps=len(data), tlo=float(tlo), thi=float(thi), Pl=Pl / 1e24, Ph=Ph / 1e24,
                rad=max(XK[0][0][2], XK[1][0][2]) / 2.0 ** P, gen=time.time() - t0, tl=tlo)
    info["_run"] = dict(data=data, cr=cr, cm=cm, rm=rm, S=S, hd=hd, N=N)   # used by gen_m5_divdiff
    return info

def main():
    an, bn, den, nbox = map(int, sys.argv[1:5])
    pre, outdir = sys.argv[5], sys.argv[6]
    N = int(sys.argv[7]) if len(sys.argv) > 7 else 20
    tol = float(sys.argv[8]) if len(sys.argv) > 8 else 1e-20
    hd = int(sys.argv[10]) if len(sys.argv) > 10 else 1024
    C = int(sys.argv[11]) if len(sys.argv) > 11 else 6
    a, b = Fraction(an, den), Fraction(bn, den)
    cuts = [a + (b - a) * j / nbox for j in range(nbox + 1)]
    infos = []
    for j in range(nbox):
        nm = "%sB%d" % (pre[0].lower() + pre[1:], j)
        info = emit_box(os.path.join(outdir, "%sBox%d.lean" % (pre, j)), nm, cuts[j], cuts[j + 1], N, tol, hd, C)
        info.pop("_run", None); print(info, flush=True); infos.append(info)
    lb_ = min(i["tl"] for i in infos)
    c = Fraction(int(lb_ * 10), 10)
    with open(os.path.join(outdir, "%sBracket.lean" % pre), "w") as f:
        w = f.write
        w("-- generated by cert/gen_m4_bracket.py %s\n" % " ".join(sys.argv[1:]))
        for j in range(nbox): w("import Hilbert16.Ode.%sBox%d\n" % (pre, j))
        w("\nopen Set\n\nnamespace H16Num\n\n")
        w("/-- **Every** `y` in the bracket has a certified first return, with `τ > %s`. -/\n" % c)
        w("theorem %s_returns : ∀ y ∈ Icc %s %s, ∃ γ : ℝ → ℝ × ℝ, ∃ τ P : ℝ,\n"
          "    ReturnAt yuZengSystem.toFun (verticalSection 0) yzWindow y γ τ P ∧ %s ≤ τ := by\n"
          % (pre[0].lower() + pre[1:], fr(a), fr(b), fr(c)))
        w("  intro y hy\n")
        for j in range(nbox):
            nm = "%sB%d" % (pre[0].lower() + pre[1:], j)
            lo = "hy.1" if j == 0 else "h%d.le" % (j - 1)
            if j < nbox - 1:
                w("  rcases le_or_gt y %s with h%d | h%d\n" % (fr(cuts[j + 1]), j, j))
                w("  · obtain ⟨γ, τ, P, hR, hτ, -⟩ := %s_box y ⟨%s, h%d⟩\n" % (nm, lo, j))
                w("    exact ⟨γ, τ, P, hR, by linarith⟩\n")
            else:
                w("  obtain ⟨γ, τ, P, hR, hτ, -⟩ := %s_box y ⟨%s, hy.2⟩\n" % (nm, lo))
                w("  exact ⟨γ, τ, P, hR, by linarith⟩\n")
        w("\nend H16Num\n")
    print("tau lower bound", c)

if __name__ == "__main__":
    main()
