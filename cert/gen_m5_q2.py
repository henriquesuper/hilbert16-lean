#!/usr/bin/env python3
"""M5 cycle-3 generator: like gen_m5_divdiff.py, but the pair run uses ORDER-2 forms with kappa as a noise
symbol (Hilbert16/Ode/{Order2,Pair2Step,Pair2Chain,Pair2Seg}.lean), mirrored bit for bit.  Untrusted.
usage: gen_m5_q2.py A_NUM B_NUM DEN NSEG PREFIX OUTDIR gt1|lt1 [CHUNK] [J0 J1]"""
import sys, os, time, json
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_m4_bracket as A, gen_m3_return as G, gen_m5_divdiff as M5
from gen_m2_steps import ZERO, add, mul, divnat, ofrat, npow, zval, yzQB, make_step, inclB, lb, lpair
P = A.P
S = (False, 0, 1 << P)
def m(a, b): return mul(P, a, b)
def qz(): return ((ZERO, ZERO), (ZERO, ZERO))
def qadd(a, b): return ((add(a[0][0], b[0][0]), add(a[0][1], b[0][1])), (add(a[1][0], b[1][0]), add(a[1][1], b[1][1])))
def qmul(a, b):
    a11, a12, a21, a22 = a[0][0], a[0][1], a[1][0], a[1][1]
    b11, b12, b21, b22 = b[0][0], b[0][1], b[1][0], b[1][1]
    rem = add(add(add(add(m(add(m(a12, b21), m(a21, b12)), S), m(m(a21, b21), S)),
                      m(add(m(a12, b22), m(a22, b12)), S)), m(add(m(a21, b22), m(a22, b21)), S)), m(m(a22, b22), S))
    return ((add(m(a11, b11), rem), add(m(a11, b12), m(a12, b11))),
            (add(add(m(a11, b21), m(a12, b12)), m(a21, b11)), add(m(a11, b22), m(a22, b11))))
def qdiv(a, k): return ((divnat(a[0][0], k), divnat(a[0][1], k)), (divnat(a[1][0], k), divnat(a[1][1], k)))
def qofB(b): return ((b, ZERO), (ZERO, ZERO))
def qhull(a):
    s1, s2, k = a[0][1], a[1][0], a[1][1]
    return add(a[0][0], (False, 0, s1[1] + s1[2] + (s2[1] + s2[2]) + (k[1] + k[2])))
def kappaB(K): return ((ZERO, ZERO), (ZERO, (False, 2 * K[1], 0)))
def gz(): return (qz(), qz())
def gadd(a, b): return (qadd(a[0], b[0]), qadd(a[1], b[1]))
def gmulf(K):
    KQ = kappaB(K)
    return lambda a, b: (qadd(qmul(a[0], b[0]), qmul(KQ, qmul(a[1], b[1]))), qadd(qmul(a[0], b[1]), qmul(a[1], b[0])))
def gdiv(a, k): return (qdiv(a[0], k), qdiv(a[1], k))
def toKQ(Q): return ([(qofB(q), qz()) for q in Q[0]], [(qofB(q), qz()) for q in Q[1]])
def posB(Rho, z): return add(qhull(z[0]), m(Rho, qhull(z[1])))

class PSQ:
    def __init__(s, Q, K, Rho, N, hn, hd, Z):
        s.Q, s.K, s.N, s.hn, s.hd, s.Z0 = Q, K, N, hn, hd, Z
        st = make_step(P, Q, N, hn, hd, (posB(Rho, Z[0]), posB(Rho, Z[1])))
        s.A, s.E = st["A"], st["E"]
        Dh = (qhull(Z[0][1]), qhull(Z[1][1])); AD = 0; km = M5.kmulf(K)
        for _ in range(80):
            ED = tuple((d[0], d[1], d[2] + AD) for d in Dh)
            j = M5.gjets(M5.kz, M5.kadd, km, M5.kdiv, M5.toK(Q), (s.E[0], ED[0]), (s.E[1], ED[1]), 1)
            need = max((j[0][1][1][1] + j[0][1][1][2]) * hn, (j[1][1][1][1] + j[1][1][1][2]) * hn)
            if need < AD * hd: break
            AD = (need * 21 // 20) // hd + 1
        else: raise RuntimeError("D a-priori did not converge")
        s.AD, s.ED = AD, ED
        s.jEK = M5.gjets(M5.kz, M5.kadd, km, M5.kdiv, M5.toK(Q), (s.E[0], ED[0]), (s.E[1], ED[1]), N + 1)
        s.jXK = M5.gjets(gz, gadd, gmulf(K), gdiv, toKQ(Q), Z[0], Z[1], N)
        s.Z1 = s.outAt(ofrat(P, hn, hd))
    def outAt(s, T):
        N = s.N; H = (qofB(T), qz()); Hn = npow(P, T, N + 1); gm = gmulf(s.K); out = []
        for c in (0, 1):
            o = M5.ghorner(gz, gadd, gm, s.jXK[c], H); R = s.jEK[c][N + 1]
            out.append((qadd(o[0], qofB(m(Hn, R[0]))), qadd(o[1], qofB(m(Hn, R[1])))))
        return tuple(out)

MD = M5.MD
def pcross(Q, K, Rho, N, hn, hd, Z, c, r):
    s = PSQ(Q, K, Rho, N, hn, hd, Z)
    F = G.dxE(P, Q, dict(E=s.E, N=N))
    assert G.negB(F) and r <= c and (c + r) * hd <= hn * 2 ** P
    o = s.outAt((False, c, r)); DyB = qhull(o[1][1]); DxB = qhull(o[0][1]); E = s.E
    Lb = add(Q[1][0], add(m(Q[1][2], E[0]), m(Q[1][3], E[1])))
    err = M5.errQ(Rho[2], DxB[1] + DxB[2], Lb[1] + Lb[2], F[1], F[2])
    lo = Fraction(zval(DyB) - DyB[2], 2 ** P) - err; hi = Fraction(zval(DyB) + DyB[2], 2 ** P) + err
    return s, (lo.numerator * MD) // lo.denominator, -((-hi.numerator * MD) // hi.denominator), \
        dict(err=float(err), Dy=zval(DyB) / 2.0 ** P, Dyr=DyB[2] / 2.0 ** P)

def lq(a): return "((%s, %s), (%s, %s))" % (lb(a[0][0]), lb(a[0][1]), lb(a[1][0]), lb(a[1][1]))
def lk(z): return "(%s, %s)" % (lq(z[0]), lq(z[1]))
def lk2(Z): return "(%s, %s)" % (lk(Z[0]), lk(Z[1]))
def psd(s): return "⟨%d, %d, %d, %d, %s,\n   %d, %s,\n   %s⟩" % (s.N, s.hn, s.hd, s.A, lpair(s.E), s.AD, lpair(s.ED), lk2(s.Z1))

def emit_seg(outdir, pre, j, yl, yh, N, tol, hd, C):
    low = pre[0].lower() + pre[1:]; bname, pname = "%sB%d" % (low, j), "%sD%d" % (low, j)
    t0 = time.time()
    info = A.emit_box(os.path.join(outdir, "%sBox%d.lean" % (pre, j)), bname, yl, yh, N, tol, hd, C)
    run = info.pop("_run"); data, cr, cm, rm, S_ = run["data"], run["cr"], run["cm"], run["rm"], run["S"]
    Q = yzQB(P); kk = -(-(rm * rm) // (2 * 2 ** P)); K = (False, kk, kk); Rho = (False, 0, rm)
    Z = ((qz(), qz()), ((((False, cm, 0), (False, rm, 0)), (ZERO, ZERO)), qofB((False, 1 << P, 0))))
    Z0 = Z; steps = []
    for st in data:
        s = PSQ(Q, K, Rho, st["N"], st["hn"], st["hd"], Z); steps.append(s); Z = s.Z1
    cst = cr["step"]
    sc, mn, Mn, ci = pcross(Q, K, Rho, cst["N"], cst["hn"], cst["hd"], Z, cr["c"], cr["r"])
    chunks = [steps[i:i + C] for i in range(0, len(steps), C)]; KC = len(chunks)
    starts = [Z0] + [ch[-1].Z1 for ch in chunks]
    seg = "pairSegQ %d %d %d" % (P, cm, rm); Kl, Rl = lb(K), lb(Rho)
    def Zn(i): return seg if i == 0 else "%s_Z%d" % (pname, i)
    G = int(os.environ.get("M5_GROUP", "10"))       # steps per kernel module (round 3: split files)
    groups = [list(range(i, min(i + G, KC))) for i in range(0, KC, G)]
    hdr = "set_option linter.constructorNameAsVariable false\nset_option linter.style.longLine false\n\n"
    with open(os.path.join(outdir, "%sPair%dZ.lean" % (pre, j)), "w") as f:
        w = f.write
        w("-- generated by cert/gen_m5_q2.py (segment %s data)\nimport Hilbert16.Ode.Pair2Seg\n\nnamespace H16Num\n\n" % pname + hdr)
        for i, ch in enumerate(chunks):
            w("def %s_c%d : List PStepDataQ := [\n%s]\n\n" % (pname, i, ",\n".join("  " + psd(s) for s in ch)))
            w("def %s_Z%d : KQ2 := %s\n\n" % (pname, i + 1, lk2(starts[i + 1])))
        w("end H16Num\n")
    for g, idx in enumerate(groups):
        with open(os.path.join(outdir, "%sPair%dK%d.lean" % (pre, j, g)), "w") as f:
            w = f.write
            w("-- generated by cert/gen_m5_q2.py (segment %s kernel checks)\nimport Hilbert16.Ode.%sPair%dZ\n\nnamespace H16Num\n\n" % (pname, pre, j) + hdr)
            for i in idx:
                w("theorem %s_chk%d : checkChainQ %d (yzQB %d) %s %s (%s) %s_c%d = true := by\n  decide +kernel\n\n"
                  % (pname, i, P, P, Kl, Rl, Zn(i), pname, i))
                w("theorem %s_last%d : chainLastQ (%s) %s_c%d = %s_Z%d := by decide +kernel\n\n"
                  % (pname, i, Zn(i), pname, i, pname, i + 1))
            w("end H16Num\n")
    with open(os.path.join(outdir, "%sPair%d.lean" % (pre, j)), "w") as f:
        w = f.write
        w("-- generated by cert/gen_m5_q2.py (segment %s: y in [%s, %s])\n" % (pname, yl, yh))
        w("import Hilbert16.Ode.Pair2Seg\nimport Hilbert16.Ode.%sBox%d\n" % (pre, j))
        for g in range(len(groups)): w("import Hilbert16.Ode.%sPair%dK%d\n" % (pre, j, g))
        w("\nopen Set\n\nnamespace H16Num\n\n" + hdr)
        w("def %s : List PStepDataQ := %s\n\n" % (pname, " ++ (".join("%s_c%d" % (pname, i) for i in range(KC)) + ")" * (KC - 1)))
        chk = "%s_chk%d" % (pname, KC - 1)
        for i in reversed(range(KC - 1)): chk = "checkChainQ_append_of %s_chk%d %s_last%d (%s)" % (pname, i, pname, i, chk)
        w("theorem %s_check : checkChainQ %d (yzQB %d) %s %s (%s) %s = true :=\n  %s\n\n" % (pname, P, P, Kl, Rl, seg, pname, chk))
        lst = "%s_last%d" % (pname, KC - 1)
        for i in reversed(range(KC - 1)): lst = "(chainLastQ_append_of %s_last%d).trans (%s)" % (pname, i, lst)
        w("theorem %s_lastAll : chainLastQ (%s) %s = %s_Z%d :=\n  %s\n\n" % (pname, seg, pname, pname, KC, lst))
        w("def %s_cross : PCrossQ :=\n  ⟨%s,\n   %d, %d, %d, %d, %d, %d⟩\n\n" % (pname, psd(sc), cr["c"], cr["r"], mn, MD, Mn, MD))
        w("theorem %s_crossChk : %s_cross.check %d (yzQB %d) %s %s %s_Z%d = true := by\n  decide +kernel\n\n"
          % (pname, pname, P, P, Kl, Rl, pname, KC))
        ctx = dict(b=bname, n=pname, p=P, seg=seg, S=S_, hd=hd, cm=cm, rm=rm, kk=kk, yl=M5.fr(yl), yh=M5.fr(yh),
                   mn=mn, Mn=Mn, D=MD, K=Kl, R=Rl, aseg="segBox %d %d" % (cm, rm))
        w("""theorem %(n)s_divDiff {a b : ℝ}
    (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow a b)
    (huv : Icc %(yl)s %(yh)s ⊆ Icc a b) :
    DDOn Φ.P (%(mn)d / %(D)d) (%(Mn)d / %(D)d) %(yl)s %(yh)s := by
  have hx : %(b)s_cross.check %(p)d (yzQB %(p)d) (chainLastAff (%(aseg)s) %(b)s) = true := by
    rw [%(b)s_lastAll]; exact %(b)s_crossChk
  have hpx : %(n)s_cross.check %(p)d (yzQB %(p)d) %(K)s %(R)s (chainLastQ (%(seg)s) %(n)s) = true := by
    rw [%(n)s_lastAll]; exact %(n)s_crossChk
  have hT : chainTimeQ %(n)s = chainTimeAff %(b)s := by
    have h1 : sameDen %(hd)d (%(n)s.map PStepDataQ.toSD) = true := by decide +kernel
    have h2 : sumHn (%(n)s.map PStepDataQ.toSD) = %(S)d := by decide +kernel
    have h3 : sameDen %(hd)d (%(b)s.map AStepData.toSD) = true := by decide +kernel
    have h4 : sumHn (%(b)s.map AStepData.toSD) = %(S)d := by decide +kernel
    unfold chainTimeQ chainTimeAff; rw [chainTime_sameDen h1, chainTime_sameDen h3, h2, h4]
  have := yz_seg_divDiffQ (p := %(p)d) (m := %(cm)d) (r := %(rm)d) (kk := %(kk)d) (by norm_num)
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
    return dict(j=j, name=pname, steps=len(steps), m=mn / MD, M=Mn / MD, mn=mn, Mn=Mn, yl=str(yl), yh=str(yh),
                gen=time.time() - t0, rho=rm / 2.0 ** P, **ci)

def main():
    an, bn, den, nseg = map(int, sys.argv[1:5]); pre, outdir = sys.argv[5], sys.argv[6]
    C = int(sys.argv[8]) if len(sys.argv) > 8 else 1
    j0, j1 = (int(sys.argv[9]), int(sys.argv[10])) if len(sys.argv) > 10 else (0, nseg)
    a, b = Fraction(an, den), Fraction(bn, den); cuts = [a + (b - a) * j / nseg for j in range(nseg + 1)]
    log = os.path.join(os.path.dirname(os.path.abspath(__file__)), "m5_%s.jsonl" % pre)
    for j in range(j0, j1):
        r = emit_seg(outdir, pre, j, cuts[j], cuts[j + 1], 20, 1e-20, 1024, C)
        print(json.dumps(r), flush=True)
        with open(log, "a") as f: f.write(json.dumps(r) + "\n")

if __name__ == "__main__":
    main()
