#!/usr/bin/env python3
"""M5 generator: kernel-checkable divided-difference bounds  m <= (P(y2)-P(y1))/(y2-y1) <= M
on a bracket of {x = 0}, for every local Poincare map (Hilbert16/Ode/PairSeg.lean).

The bracket is cut into NSEG small segments.  For each segment:
  * an M4 affine run (gen_m4_bracket.emit_box) -> <Pre>Box<j>.lean  (returns, crossing time ball);
  * a pair run with the SAME steps (kappa-affine midpoint / divided difference, PStep), and a pair
    crossing step (PCross) with the same time ball -> <Pre>Pair<j>.lean, theorem <name>_divDiff.
A top file <Pre>DivDiff.lean glues the segments (DDOn.glue) and states the BracketCert divDiff field.
Mirrors Hilbert16/Ode/{PairBasic,PairStep,PairChain}.lean bit for bit.  Untrusted.

usage: gen_m5_divdiff.py A_NUM B_NUM DEN NSEG PREFIX OUTDIR SIDE [CHUNK] [J0 J1]
       gen_m5_divdiff.py top PREFIX SHORT A_NUM B_NUM DEN OUTDIR SIDE
  SIDE = gt1 (need 1 < m) or lt1 (need M < 1).  J0 J1: only emit segments J0..J1-1 (for batching).
"""
import sys, os, time, json
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_m4_bracket as A, gen_m3_return as G
from gen_m2_steps import ZERO, add, mul, divnat, ofrat, npow, zval, yzQB, make_step, inclB, lb, lpair

P = A.P

# --- generic Ar ops ---------------------------------------------------------------------------
def gjets(z, add_, mul_, div_, Qc, x0, y0, n):
    def conv(xs, ys):
        acc = z()
        for u, v in zip(xs, list(reversed(ys))): acc = add_(acc, mul_(u, v))
        return acc
    def row(c, u, v, w1, w2, w3):
        return add_(add_(add_(add_(mul_(c[0], u), mul_(c[1], v)), mul_(c[2], w1)), mul_(c[3], w2)),
                    mul_(c[4], w3))
    xs, ys = [x0], [y0]
    for k in range(n):
        xx, xy, yy = conv(xs, xs), conv(xs, ys), conv(ys, ys)
        nx = div_(row(Qc[0], xs[k], ys[k], xx, xy, yy), k + 1)
        ny = div_(row(Qc[1], xs[k], ys[k], xx, xy, yy), k + 1)
        xs.append(nx); ys.append(ny)
    return xs, ys
def ghorner(z, add_, mul_, cs, h):
    acc = z()
    for c in reversed(cs): acc = add_(c, mul_(acc, h))
    return acc
# kAr p K  (kappa balls)
def kz(): return (ZERO, ZERO)
def kadd(a, b): return (add(a[0], b[0]), add(a[1], b[1]))
def kmulf(K):
    return lambda a, b: (add(mul(P, a[0], b[0]), mul(P, K, mul(P, a[1], b[1]))),
                         add(mul(P, a[0], b[1]), mul(P, a[1], b[0])))
def kdiv(a, k): return (divnat(a[0], k), divnat(a[1], k))
# kaf p K = kArG (affAr p) (AF.ofB K)
def fz(): return (A.az(), A.az())
def fadd(a, b): return (A.aadd(a[0], b[0]), A.aadd(a[1], b[1]))
def fmulf(K):
    KA = (K, ZERO)
    return lambda a, b: (A.aadd(A.amul(a[0], b[0]), A.amul(KA, A.amul(a[1], b[1]))),
                         A.aadd(A.amul(a[0], b[1]), A.amul(a[1], b[0])))
def fdiv(a, k): return (A.adiv(a[0], k), A.adiv(a[1], k))

def toK(Q): return ([(q, ZERO) for q in Q[0]], [(q, ZERO) for q in Q[1]])
def toKA(Q): return ([((q, ZERO), A.az()) for q in Q[0]], [((q, ZERO), A.az()) for q in Q[1]])

def posB(Rho, z): return add(A.hull(z[0]), mul(P, Rho, A.hull(z[1])))
def pos2(Rho, Z): return (posB(Rho, Z[0]), posB(Rho, Z[1]))

class PS:  # one pair step (PStep with Z0)
    def __init__(s, Q, K, Rho, N, hn, hd, Z):
        s.Q, s.K, s.N, s.hn, s.hd, s.Z0 = Q, K, N, hn, hd, Z
        st = make_step(P, Q, N, hn, hd, pos2(Rho, Z))
        s.A, s.E = st["A"], st["E"]
        Dh = (A.hull(Z[0][1]), A.hull(Z[1][1]))
        AD = 0; km = kmulf(K)
        for _ in range(80):
            ED = tuple((d[0], d[1], d[2] + AD) for d in Dh)
            j = gjets(kz, kadd, km, kdiv, toK(Q), (s.E[0], ED[0]), (s.E[1], ED[1]), 1)
            need = max((j[0][1][1][1] + j[0][1][1][2]) * hn, (j[1][1][1][1] + j[1][1][1][2]) * hn)
            if need < AD * hd: break
            AD = (need * 21 // 20) // hd + 1
        else: raise RuntimeError("D a-priori did not converge")
        assert inclB(Dh[0], AD, ED[0]) and inclB(Dh[1], AD, ED[1]) and hn > 0 and hd > 0
        s.AD, s.ED = AD, ED
        s.jEK = gjets(kz, kadd, km, kdiv, toK(Q), (s.E[0], ED[0]), (s.E[1], ED[1]), N + 1)
        s.jXK = gjets(fz, fadd, fmulf(K), fdiv, toKA(Q), Z[0], Z[1], N)
        s.Z1 = s.outAt(ofrat(P, hn, hd))
    def outAt(s, T):
        N = s.N; H = ((T, ZERO), A.az()); Hn = npow(P, T, N + 1)
        R1, R2 = s.jEK[0][N + 1], s.jEK[1][N + 1]; fm = fmulf(s.K)
        o1 = ghorner(fz, fadd, fm, s.jXK[0], H); o2 = ghorner(fz, fadd, fm, s.jXK[1], H)
        return ((A.aadd(o1[0], (mul(P, Hn, R1[0]), ZERO)), A.aadd(o1[1], (mul(P, Hn, R1[1]), ZERO))),
                (A.aadd(o2[0], (mul(P, Hn, R2[0]), ZERO)), A.aadd(o2[1], (mul(P, Hn, R2[1]), ZERO))))

def errQ(Rr, DA, Lb, Fm, Fr):
    return Fraction(2 * Rr * DA ** 2 * Lb * (Fm + Fr), (2 ** P) ** 3) / Fraction(Fm - Fr) ** 2

MD = 10 ** 24
def pcross(Q, K, Rho, N, hn, hd, Z, c, r):
    s = PS(Q, K, Rho, N, hn, hd, Z)
    F = G.dxE(P, Q, dict(E=s.E, N=N))
    assert G.negB(F) and r <= c and (c + r) * hd <= hn * 2 ** P
    o = s.outAt((False, c, r))
    DyB = A.hull(o[1][1]); DxB = A.hull(o[0][1])
    E = s.E; Lb = add(Q[1][0], add(mul(P, Q[1][2], E[0]), mul(P, Q[1][3], E[1])))
    err = errQ(Rho[2], DxB[1] + DxB[2], Lb[1] + Lb[2], F[1], F[2])
    lo = Fraction(zval(DyB) - DyB[2], 2 ** P) - err
    hi = Fraction(zval(DyB) + DyB[2], 2 ** P) + err
    mn = (lo.numerator * MD) // lo.denominator
    Mn = -((-hi.numerator * MD) // hi.denominator)
    return s, mn, Mn, dict(err=float(err), Dy=float(Fraction(zval(DyB), 2 ** P)), Dyr=DyB[2] / 2.0 ** P,
                           Dx=float(Fraction(zval(DxB), 2 ** P)))

def laf(a): return A.laf(a)
def lkf(z): return "(%s, %s)" % (laf(z[0]), laf(z[1]))
def lkf2(Z): return "(%s, %s)" % (lkf(Z[0]), lkf(Z[1]))
def psd(s): return "⟨%d, %d, %d, %d, %s,\n   %d, %s,\n   %s⟩" % (s.N, s.hn, s.hd, s.A, lpair(s.E), s.AD,
                                                              lpair(s.ED), lkf2(s.Z1))
fr = A.fr

def emit_seg(outdir, pre, j, yl, yh, N, tol, hd, C):
    bname = "%sB%d" % (pre[0].lower() + pre[1:], j)        # M4 box names
    pname = "%sD%d" % (pre[0].lower() + pre[1:], j)        # pair names
    t0 = time.time()
    info = A.emit_box(os.path.join(outdir, "%sBox%d.lean" % (pre, j)), bname, yl, yh, N, tol, hd, C)
    run = info.pop("_run"); data, cr, cm, rm, S = run["data"], run["cr"], run["cm"], run["rm"], run["S"]
    Q = yzQB(P)
    kk = -(-(rm * rm) // (2 * 2 ** P)); assert rm * rm <= 2 * kk * 2 ** P
    K = (False, kk, kk); Rho = (False, 0, rm)
    Z = ((A.az(), A.az()), (((False, cm, 0), (False, rm, 0)), ((False, 1 << P, 0), ZERO)))
    Z0 = Z; steps = []
    for st in data:
        s = PS(Q, K, Rho, st["N"], st["hn"], st["hd"], Z); steps.append(s); Z = s.Z1
    cst = cr["step"]
    sc, mn, Mn, ci = pcross(Q, K, Rho, cst["N"], cst["hn"], cst["hd"], Z, cr["c"], cr["r"])
    chunks = [steps[i:i + C] for i in range(0, len(steps), C)]; KC = len(chunks)
    starts = [Z0] + [ch[-1].Z1 for ch in chunks]
    seg = "pairSeg %d %d %d" % (P, cm, rm)
    Kl, Rl = lb(K), lb(Rho)
    def Zn(i): return seg if i == 0 else "%s_Z%d" % (pname, i)
    path = os.path.join(outdir, "%sPair%d.lean" % (pre, j))
    with open(path, "w") as f:
        w = f.write
        w("-- generated by cert/gen_m5_divdiff.py (segment %s: y in [%s, %s])\n" % (pname, yl, yh))
        w("-- Data only; every claim is re-checked by the Lean kernel (`decide +kernel`).\n")
        w("import Hilbert16.Ode.PairSeg\nimport Hilbert16.Ode.%sBox%d\n\nopen Set\n\nnamespace H16Num\n\n" % (pre, j))
        w("set_option linter.constructorNameAsVariable false\nset_option linter.style.longLine false\n\n")
        for i, ch in enumerate(chunks):
            w("def %s_c%d : List PStepData := [\n%s]\n\n" % (pname, i, ",\n".join("  " + psd(s) for s in ch)))
            w("def %s_Z%d : KF2 := %s\n\n" % (pname, i + 1, lkf2(starts[i + 1])))
            w("theorem %s_chk%d : checkChainP %d (yzQB %d) %s %s (%s) %s_c%d = true := by\n  decide +kernel\n\n"
              % (pname, i, P, P, Kl, Rl, Zn(i), pname, i))
            w("theorem %s_last%d : chainLastP (%s) %s_c%d = %s_Z%d := by decide +kernel\n\n"
              % (pname, i, Zn(i), pname, i, pname, i + 1))
        w("def %s : List PStepData := %s\n\n" %
          (pname, " ++ (".join("%s_c%d" % (pname, i) for i in range(KC)) + ")" * (KC - 1)))
        chk = "%s_chk%d" % (pname, KC - 1)
        for i in reversed(range(KC - 1)):
            chk = "checkChainP_append_of %s_chk%d %s_last%d (%s)" % (pname, i, pname, i, chk)
        w("theorem %s_check : checkChainP %d (yzQB %d) %s %s (%s) %s = true :=\n  %s\n\n"
          % (pname, P, P, Kl, Rl, seg, pname, chk))
        lst = "%s_last%d" % (pname, KC - 1)
        for i in reversed(range(KC - 1)):
            lst = "(chainLastP_append_of %s_last%d).trans (%s)" % (pname, i, lst)
        w("theorem %s_lastAll : chainLastP (%s) %s = %s_Z%d :=\n  %s\n\n" % (pname, seg, pname, pname, KC, lst))
        w("def %s_cross : PCross :=\n  ⟨%s,\n   %d, %d, %d, %d, %d, %d⟩\n\n" %
          (pname, psd(sc), cr["c"], cr["r"], mn, MD, Mn, MD))
        w("theorem %s_crossChk : %s_cross.check %d (yzQB %d) %s %s %s_Z%d = true := by\n  decide +kernel\n\n"
          % (pname, pname, P, P, Kl, Rl, pname, KC))
        ctx = dict(b=bname, n=pname, p=P, seg=seg, S=S, hd=hd, cm=cm, rm=rm, kk=kk, yl=fr(yl), yh=fr(yh),
                   mn=mn, Mn=Mn, D=MD, K=Kl, R=Rl, aseg="segBox %d %d" % (cm, rm))
        w("""/-- **Divided differences of every local Poincaré map on `%(yl)s ≤ y ≤ %(yh)s`.** -/
theorem %(n)s_divDiff {a b : ℝ}
    (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow a b)
    (huv : Icc %(yl)s %(yh)s ⊆ Icc a b) :
    DDOn Φ.P (%(mn)d / %(D)d) (%(Mn)d / %(D)d) %(yl)s %(yh)s := by
  have hx : %(b)s_cross.check %(p)d (yzQB %(p)d) (chainLastAff (%(aseg)s) %(b)s) = true := by
    rw [%(b)s_lastAll]; exact %(b)s_crossChk
  have hpx : %(n)s_cross.check %(p)d (yzQB %(p)d) %(K)s %(R)s (chainLastP (%(seg)s) %(n)s) = true := by
    rw [%(n)s_lastAll]; exact %(n)s_crossChk
  have hT : chainTimeP %(n)s = chainTimeAff %(b)s := by
    have h1 : sameDen %(hd)d (%(n)s.map PStepData.toSD) = true := by decide +kernel
    have h2 : sumHn (%(n)s.map PStepData.toSD) = %(S)d := by decide +kernel
    have h3 : sameDen %(hd)d (%(b)s.map AStepData.toSD) = true := by decide +kernel
    have h4 : sumHn (%(b)s.map AStepData.toSD) = %(S)d := by decide +kernel
    unfold chainTimeP chainTimeAff; rw [chainTime_sameDen h1, chainTime_sameDen h3, h2, h4]
  have := yz_seg_divDiff (p := %(p)d) (m := %(cm)d) (r := %(rm)d) (kk := %(kk)d) (by norm_num)
    %(b)s_check hx (by simp only [%(b)s_cross]; norm_num) (by simp only [%(b)s_cross]; norm_num)
    (by norm_num) %(n)s_check hT hpx (by constructor <;> rfl) (by constructor <;> rfl) Φ huv
    (fun y hy => ⟨le_trans (by norm_num) hy.1, le_trans hy.2 (by norm_num)⟩)
  have e1 : ((%(n)s_cross.mn : ℤ) : ℝ) / (%(n)s_cross.md : ℕ) = %(mn)d / %(D)d := by
    simp only [%(n)s_cross]; norm_num
  have e2 : ((%(n)s_cross.Mn : ℤ) : ℝ) / (%(n)s_cross.Md : ℕ) = %(Mn)d / %(D)d := by
    simp only [%(n)s_cross]; norm_num
  rw [e1, e2] at this
  exact this

end H16Num
""" % ctx)
    res = dict(j=j, name=pname, steps=len(steps), m=mn / MD, M=Mn / MD, mn=mn, Mn=Mn, yl=str(yl), yh=str(yh),
               gen=time.time() - t0, rho=rm / 2.0 ** P, **ci)
    return res

def main():
    an, bn, den, nseg = map(int, sys.argv[1:5])
    pre, outdir, side = sys.argv[5], sys.argv[6], sys.argv[7]
    C = int(sys.argv[8]) if len(sys.argv) > 8 else 5
    j0, j1 = (int(sys.argv[9]), int(sys.argv[10])) if len(sys.argv) > 10 else (0, nseg)
    N, tol, hd = 20, 1e-20, 1024
    a, b = Fraction(an, den), Fraction(bn, den)
    cuts = [a + (b - a) * j / nseg for j in range(nseg + 1)]
    log = os.path.join(os.path.dirname(os.path.abspath(__file__)), "m5_%s.jsonl" % pre)
    for j in range(j0, j1):
        r = emit_seg(outdir, pre, j, cuts[j], cuts[j + 1], N, tol, hd, C)
        print(json.dumps(r), flush=True)
        with open(log, "a") as f: f.write(json.dumps(r) + "\n")


def emit_top(outdir, pre, short, an, bn, den, side):
    """Top file: glue the segment bounds (from cert/m5_<pre>.jsonl) into the BracketCert divDiff field."""
    log = os.path.join(os.path.dirname(os.path.abspath(__file__)), "m5_%s.jsonl" % pre)
    L = sorted((json.loads(l) for l in open(log)), key=lambda r: r["j"])
    assert [r["j"] for r in L] == list(range(len(L)))
    mlo, Mhi = min(r["mn"] for r in L), max(r["Mn"] for r in L)
    if side == "gt1": assert mlo > MD
    else: assert Mhi < MD
    A_ = "(%d / %d : ℝ)" % (an, den); B_ = "(%d / %d : ℝ)" % (bn, den)
    lpm = "LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow\n      (%d / %d) (%d / %d)" % (an, den, bn, den)
    m_, M_ = "(%d / %d : ℝ)" % (mlo, MD), "(%d / %d : ℝ)" % (Mhi, MD)
    with open(os.path.join(outdir, "%sDivDiff.lean" % pre), "w") as f:
        w = f.write
        w("-- generated by cert/gen_m5_divdiff.py (top file, %d segments)\n" % len(L))
        for r in L: w("import Hilbert16.Ode.%sPair%d\n" % (pre, r["j"]))
        w("import Hilbert16.Ode.YuZengCycle12LPM\n\nopen Set\n\nnamespace H16Num\n\n")
        w("set_option maxRecDepth 4000\n\n")
        w("/-- **Divided differences of every local Poincaré map on the whole bracket** (%d segments). -/\n" % len(L))
        w("theorem %s_DDOn (Φ : %s) :\n    DDOn Φ.P %s %s %s %s := by\n" % (short, lpm, m_, M_, A_, B_))
        for r in L:
            w("  have d%d := (%s_divDiff Φ (Icc_subset_Icc (by norm_num) (by norm_num))).mono\n"
              "    (m' := %s) (M' := %s) (by norm_num) (by norm_num)\n" % (r["j"], r["name"], m_, M_))
        g = "d0"
        for r in L[1:]: g = "(%s.glue d%d)" % (g, r["j"])
        w("  have hg := %s\n" % g)
        w("  intro y₁ hy₁ y₂ hy₂ h\n")
        w("  exact hg y₁ ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩ y₂ ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩ h\n\n")
        orc = "Or.inr (by norm_num)" if side == "gt1" else "Or.inl (by norm_num)"
        w("/-- **The `divDiff` field of `BracketCert`** for every local Poincaré map on the bracket. -/\n")
        w("theorem %s_divDiff (Φ : %s) :\n    ∃ m M : ℝ, 0 < m ∧ (M < 1 ∨ 1 < m) ∧\n"
          "      ∀ y₁ ∈ Icc %s %s, ∀ y₂ ∈ Icc %s %s, y₁ < y₂ →\n"
          "        m * (y₂ - y₁) ≤ Φ.P y₂ - Φ.P y₁ ∧ Φ.P y₂ - Φ.P y₁ ≤ M * (y₂ - y₁) :=\n"
          "  ⟨%s, %s, by norm_num, %s, %s_DDOn Φ⟩\n\n" % (short, lpm, A_, B_, A_, B_, m_, M_, orc, short))
        w("""/-- **All fields of `BracketCert` except `tube`** (`lt`, `sign`, `divDiff`, `τ_lb`), for one genuine
local Poincaré map. -/
theorem %(s)s_bracketCert_noTube :
    ∃ Φ : %(lpm)s,
      %(A)s < %(B)s ∧ (Φ.P %(A)s - %(A)s) * (Φ.P %(B)s - %(B)s) < 0 ∧
      (∃ m M : ℝ, 0 < m ∧ (M < 1 ∨ 1 < m) ∧
        ∀ y₁ ∈ Icc %(A)s %(B)s, ∀ y₂ ∈ Icc %(A)s %(B)s, y₁ < y₂ →
          m * (y₂ - y₁) ≤ Φ.P y₂ - Φ.P y₁ ∧ Φ.P y₂ - Φ.P y₁ ≤ M * (y₂ - y₁)) ∧
      ∃ c > (0 : ℝ), ∀ y ∈ Icc %(A)s %(B)s, c ≤ Φ.τ y := by
  obtain ⟨Φ, hlt, hs, hτ⟩ := %(s)s_partialBracketCert
  exact ⟨Φ, hlt, hs, %(s)s_divDiff Φ, hτ⟩

end H16Num
""" % dict(s=short, lpm=lpm, A=A_, B=B_))
    return mlo, Mhi

if __name__ == "__main__":
    if sys.argv[1] == "top":   # gen_m5_divdiff.py top PREFIX SHORT A_NUM B_NUM DEN OUTDIR SIDE
        print(emit_top(sys.argv[7], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]),
                       int(sys.argv[6]), sys.argv[8]))
    else:
        main()
