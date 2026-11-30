#!/usr/bin/env python3
"""Cycle-4 legs 1 and 4-9 in the coordinates of notes/c4_formats.md (Lean data/cert modules + cross-check jsonl).
Untrusted generator.  The step arithmetic is that of gen_m6_c4.py (imported, not edited); this file adds:

* the per-leg signed permutation sigma and time scale kappa = 2^k of c4_formats.md §1.2, with the asserted
  section maps sigma^-1(start(s)) = S_in(s), sigma^-1(w_out, s) = S_out(s);
* the start forms segBoxL / segBoxL2 / pairSegQL / pairSegQL2 (§2), emitted as calls;
* an exact emulation of the Lean checks that are new in c4_formats.md: winGenB (two ofRat endpoints,
  notes/c4_wingen_arith.md), aboveLevelB, legWinOK, chainWinOK/endAvoidB (leg 1, QB0 = yzQBs 128 5) and
  tubeOK 128 (yzQB 128) 0 1 false 3 on sigma^-1 of the tube boxes; every leg is checked before it is written;
* chaining of the legs (I_n = [EL.Pln, EH.Phn] / 2^128 = centres of the next leg's endpoint runs), closure and
  the slope product.

usage: gen_c4_legs.py [--legs 1,4,5,6,7,8,9] [--leanout DIR] [--jsonldir DIR] [--nolean] [--summary F]
"""
import sys, os, json, time, math, argparse
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
ap = argparse.ArgumentParser()
ap.add_argument("--legs", default="1,4,5,6,7,8,9")
ap.add_argument("--leanout", default=os.path.join(HERE, "..", "lean", "Hilbert16", "Ode", "C4Slice"))
ap.add_argument("--jsonldir", default=HERE)
ap.add_argument("--nolean", action="store_true")
ap.add_argument("--summary", default="")
ap.add_argument("--m6leg4", action="store_true", help="also write cert/m6_c4_leg4.jsonl (same records as c4_leg4.jsonl)")
opt = ap.parse_args()
import gen_m6_c4 as C            # parses its own defaults (c0): N = 20, tol = 1e-20, tubefuel = 2
import c4_tube_precheck as T     # Num/Ball.lean emulation (add/mul/ofRat/fieldB/wcB/wSignRec)
from gen_m2_steps import ZERO, zval, lb, ofrat
A, G, Q2 = C.A, C.G, C.Q2
P = C.P; assert P == 128 and T.P == 128
MD = 10 ** 24; RDEN = 10 ** 30
BRACKET = C.BRACKET

# leg: (swap, n1, n2, start kind, w_in, w_out, k)   -- c4_formats.md §1.2
SPEC = {1: (True, True, False, "B", 0, -1, 5), 2: (True, True, False, "A", -1, -10, 8),
        3: (True, True, False, "A", -10, -50, 11), 4: (False, True, True, "B", -50, 0, 13),
        5: (True, False, True, "B", 0, 50, 13), 6: (True, False, True, "A", 50, 10, 11),
        7: (False, False, False, "B", 10, 4, 10), 8: (False, False, False, "A", 4, 1, 7),
        9: (False, False, False, "A", 1, 0, 5)}
SECMAP = {0: lambda s: (0, s), 1: lambda s: (s, 1), 2: lambda s: (s, 10), 3: lambda s: (s, 50), 4: lambda s: (0, -s),
          5: lambda s: (-s, 50), 6: lambda s: (-s, 10), 7: lambda s: (4, s), 8: lambda s: (1, s)}

def lbool(b): return "true" if b else "false"
def lint(z): return "(%d)" % z if z < 0 else "%d" % z

class SLeg(C.Leg):
    def __init__(s, n):
        sw, n1, n2, kind, win_, wout, k = SPEC[n]
        s.n = n; s.i = i = n - 1; s.src, s.tgt = C.SEC[i], C.SEC[i + 1]
        _, s.j, v, win, dr = s.tgt
        assert sw == (s.j == 1), "swap vs target section"
        s.s1 = -1 if n1 else 1; s.s2 = -1 if n2 else 1
        assert s.s1 == -dr, "u1 must decrease through w_out"
        s.w = s.s1 * v; assert s.w == wout, (s.w, wout)
        s.kind, s.w_in, s.k, s.kap, s.sigma = kind, win_, k, 2 ** k, (sw, n1, n2)
        s.kap_old = C.kappa_of(i)
        s.win = tuple(sorted((s.s2 * win[0], s.s2 * win[1])))   # target window, in u2 (= S_out parameter)
        s.Q = s.conjQB()
        s.check_sections()
    def other_u_to_z(s, b): return b                           # u2 at the crossing IS the target parameter
    def zinv(s, u):                                            # sigma^-1 on exact pairs
        z = [None, None]
        for kk, (idx, sg) in enumerate(s.z_of_u()): z[kk] = sg * u[idx]
        return tuple(z)
    def check_sections(s):
        si, so = int(s.src[0][1:]), int(s.tgt[0][1:])
        for t in (Fr(3, 7), Fr(-11, 5)):
            u = (s.w_in, t) if s.kind == "A" else (-t, s.w_in)
            assert s.zinv(u) == SECMAP[si](t), ("start section", s.n)
            assert s.zinv((s.w, t)) == SECMAP[so](t), ("target section", s.n)
    def start_X(s, lo, hi):
        cm = int(((lo + hi) / 2) * 2 ** P); rm = int(-(-((hi - lo) / 2) * 2 ** P // 1)) + 2
        w = s.w_in; const = ((w < 0, abs(w) << P, 0), (w < 0, 0, 0))
        if s.kind == "A": zc = cm; X = (const, ((zc < 0, abs(zc), 0), (False, rm, 0)))
        else: zc = -cm; X = (((zc < 0, abs(zc), 0), (True, rm, 0)), const)
        return X, cm, rm
    def call(s, r):
        zc = r["cm"] if s.kind == "A" else -r["cm"]
        return (zc < 0, abs(zc), r["rm"])
    def segbox(s, cneg, m, r):                                 # segBoxL / segBoxL2 (Lean), emulated
        w = s.w_in; c = ((w < 0, abs(w) << P, 0), (w < 0, 0, 0))
        return (c, ((cneg, m, 0), (False, r, 0))) if s.kind == "A" else (((cneg, m, 0), (True, r, 0)), c)
    def lsigma(s): return "⟨%s, %s, %s⟩" % tuple(lbool(b) for b in s.sigma)
    def segname(s): return "segBoxL" if s.kind == "A" else "segBoxL2"
    def pairname(s): return "pairSegQL" if s.kind == "A" else "pairSegQL2"
    def udesc(s):
        nm = {}
        for kk, (idx, sg) in enumerate(s.z_of_u()): nm[idx] = ("" if sg > 0 else "−") + "xy"[kk]
        return "(%s, %s)" % (nm[0], nm[1])

# ------------------------------------------------------------------ emulations of the Lean checks
def appinv(L, E): return tuple(L.zballs(E))                      # SPerm.appB sigma.inv
def ilo(b): return zval(b) - b[2]
def ihi(b): return zval(b) + b[2]
def geRat(b, n, d): return d > 0 and n * 2 ** P <= ilo(b) * d
def leRat(b, n, d): return d > 0 and ihi(b) * d <= n * 2 ** P
def winMiss(L, E):
    Z = appinv(L, E)
    return T.posB(Z[0]) or T.negB(Z[0]) or geRat(Z[1], 1, 1) or leRat(Z[1], 0, 1)
def aboveLevel(w, data): return all(T.posB(T.sub(st["E"][0], T.ofInt(w))) for st in data)
def chainWin(L, X0, data):
    Q0 = T.yzQB(2 ** 5); bad = []; X = X0; cl = []
    for k, st in enumerate(data):
        E = appinv(L, st["E"]); ok = winMiss(L, st["E"]); how = "winMiss" if ok else None
        if not ok:
            sc = dict(N=st["N"], hn=st["hn"], hd=st["hd"], A=st["A"], E=E, X1=appinv(L, A.hull2(st["X1"])))
            ok = G.avoidB(P, Q0, sc, appinv(L, A.hull2(X))); how = "avoidB(yzQBs 128 5)" if ok else None
        cl.append(how)
        if not ok: bad.append(k)
        X = st["X1"]
    return bad, cl
def x0ok(X): return T.posB(X[0]) or T.negB(X[0]) or T.posB(X[1])
def tube(L, boxes, fuel):
    res = dict(fail=[], minmarg=None, minrel=None, maxdepth=0, x0fail=[])
    for k, E in enumerate(boxes):
        X = appinv(L, E); st = dict(depth=0, up=None, fail=False)
        ok = T.wSignRec(T.yzQB(), fuel, X, st)
        if not ok: res["fail"].append(k)
        if not x0ok(X): res["x0fail"].append(k)
        res["maxdepth"] = max(res["maxdepth"], st["depth"])
        if st["up"] is not None:
            marg = -st["up"]; wc = T.wcB(T.yzQB(), 0, 1, ((X[0][0], X[0][1], 0), (X[1][0], X[1][1], 0)))
            rel = marg / -Fr(zval(wc), 2 ** P) if zval(wc) < 0 else Fr(0)
            if res["minmarg"] is None or marg < res["minmarg"][0]: res["minmarg"] = (marg, k, st["depth"])
            if res["minrel"] is None or rel < res["minrel"][0]: res["minrel"] = (rel, k, st["depth"])
    return res

def wingen(QB, D1, D2, X, Rln, Rhn, Rld, Rhd, mn, Mn, md, Mdd):
    F = T.fieldB(QB, X); Rl = T.ofRat(Rln, Rld); Rh = T.ofRat(Rhn, Rhd)
    Vl = T.sub(D2, T.mul(Rl, D1)); Vh = T.sub(D2, T.mul(Rh, D1))
    return (T.negB(F[0]) and T.negB(T.sub(T.mul(Rh, F[0]), F[1])) and T.negB(T.sub(F[1], T.mul(Rl, F[0]))) and
            geRat(Vl, mn, md) and geRat(Vh, mn, md) and leRat(Vl, Mn, Mdd) and leRat(Vh, Mn, Mdd))

def pair_run(L, lo, hi):
    r = C.run_leg(L, lo, hi, C.args.N, C.args.tol); cm, rm = r["cm"], r["rm"]
    kk = -(-(rm * rm) // (2 * 2 ** P)); K = (False, kk, kk); Rho = (False, 0, rm)
    Z = []
    for f in r["X0"]:
        if f[1][1] == 0: Z.append((((f[0], ZERO), (ZERO, ZERO)), Q2.qz()))
        else:
            sg = f[1][0]; Z.append(((((f[0][0], f[0][1], 0), (sg, rm, 0)), (ZERO, ZERO)), Q2.qofB((sg, 1 << P, 0))))
    Z0 = Z = tuple(Z); ps = []
    for st in r["data"]:
        s_ = Q2.PSQ(L.Q, K, Rho, st["N"], st["hn"], st["hd"], Z); ps.append(s_); Z = s_.Z1
    cst = r["cr"]["step"]; c, rr = r["cr"]["c"], r["cr"]["r"]
    sc = Q2.PSQ(L.Q, K, Rho, cst["N"], cst["hn"], cst["hd"], Z)
    assert G.negB(G.dxE(P, L.Q, dict(E=sc.E, N=cst["N"]))), "pair crossing step: u1dot not < 0 on E"
    o = sc.outAt((False, c, rr))
    D1, D2 = Q2.qhull(o[0][1]), Q2.qhull(o[1][1]); Bx = (Q2.posB(Rho, o[0]), Q2.posB(Rho, o[1]))
    # ---- winGenB (Pair2Leg.lean), notes/c4_wingen_arith.md
    F1, F2 = T.fieldB(L.Q, Bx); assert T.negB(F1), "winGenB needs F1 < 0 on B"
    f1l, f1h, f2l, f2h = T.lo(F1), T.hi(F1), T.lo(F2), T.hi(F2)
    Rs = [x / y for x in (f2l, f2h) for y in (f1l, f1h)]; Rl, Rh = min(Rs), max(Rs)
    for wid in (1, 10, 100, 1000, 10 ** 4, 10 ** 5, 10 ** 6):
        Rln = math.floor(Rl * RDEN) - wid; Rhn = math.ceil(Rh * RDEN) + wid
        RlB, RhB = T.ofRat(Rln, RDEN), T.ofRat(Rhn, RDEN)
        if T.negB(T.sub(T.mul(RhB, F1), F2)) and T.negB(T.sub(F2, T.mul(RlB, F1))): break
    else: raise RuntimeError("no R passes the strict R-checks")
    Vl = T.sub(D2, T.mul(RlB, D1)); Vh = T.sub(D2, T.mul(RhB, D1))
    lo_i = min(ilo(Vl), ilo(Vh)); hi_i = max(ihi(Vl), ihi(Vh))
    mn = (lo_i * MD) // 2 ** P; Mn = -((-hi_i * MD) // 2 ** P)
    assert wingen(L.Q, D1, D2, Bx, Rln, Rhn, RDEN, RDEN, mn, Mn, MD, MD), "winGenB emulation false"
    # exact corner interval (old generator), for comparison
    d1l, d1h, d2l, d2h = T.lo(D1), T.hi(D1), T.lo(D2), T.hi(D2)
    pr = [x * y for x in (Rl, Rh) for y in (d1l, d1h)]; ml, mh = d2l - max(pr), d2h - min(pr)
    return dict(run=r, K=K, Rho=Rho, kk=kk, Z0=Z0, ps=ps, sc=sc, c=c, r=rr, D1=D1, D2=D2, Bx=Bx, F1=F1, F2=F2,
                R=(Rl, Rh), Rn=(Rln, Rhn), Rwid=wid, Vl=Vl, Vh=Vh, mn=mn, Mn=Mn, m_exact=ml, M_exact=mh,
                mn_exact=(ml.numerator * MD) // ml.denominator, Mn_exact=-((-mh.numerator * MD) // mh.denominator))

# ------------------------------------------------------------------ Lean emitters
def mdoc(L, what): return "/-! Cycle-4 leg %d (%s → %s): %s. Generated by `cert/gen_c4_legs.py`. -/\n\n" % (L.n, L.src[0], L.tgt[0], what)
HDR = "set_option linter.constructorNameAsVariable false\nset_option linter.style.longLine false\n\n"
def banner(L, what):
    return ("-- Cycle-4 leg %d (%s → %s), %s.  Generated by cert/gen_c4_legs.py (notes/c4_formats.md).\n"
            "-- Coordinates u = σ z with σ = %s, u = %s; field (yzQ.scale 2^%d).conj σ.\n" %
            (L.n, L.src[0], L.tgt[0], what, L.lsigma(), L.udesc(), L.k))

def lean_qb(path, L):
    order = ["a₁", "a₂", "a₃", "a₄", "a₅", "b₁", "b₂", "b₃", "b₄", "b₅"]; q = L.Qrat[0] + L.Qrat[1]
    nm = "c4L%dQB" % L.n
    with open(path, "w") as f:
        w = f.write
        w(banner(L, "field coefficients") + "import Hilbert16.Ode.Pair2Seg\n\n" + mdoc(L, "field coefficients") + "namespace H16Num\n\n")
        w("/-- Leg %d: coefficients of `(yzQ.scale 2^%d).conj %s` (u = %s), as dyadic balls `B.ofRat 128 n d`\n"
          "(`d` already multiplied by κ = %d). -/\n" % (L.n, L.k, L.lsigma(), L.udesc(), L.kap))
        w("def %s : QF B where\n" % nm)
        for o, c, b in zip(order, q, L.Q[0] + L.Q[1]):
            assert ofrat(P, c.numerator, c.denominator) == b == T.ofRat(c.numerator, c.denominator)
            w("  %s := B.ofRat 128 (%d) %d\n" % (o, c.numerator, c.denominator))
        w("\nend H16Num\n")

def lean_aff(path, L, tag, kind, r, extra_imports, extra_thms):
    nm = "c4L%d%s" % (L.n, tag); qb = "c4L%dQB" % L.n; data, cr = r["data"], r["cr"]; K = len(data)
    cneg, m, rr = L.call(r); assert L.segbox(cneg, m, rr) == r["X0"]
    with open(path, "w") as f:
        w = f.write
        w(banner(L, "%s: C0 affine run (%d steps + crossing step)" % (kind, K)))
        w("import Hilbert16.Ode.C4Slice.C4L%dQB\nimport Hilbert16.Ode.AffLeg\n" % L.n)
        for im in extra_imports: w("import %s\n" % im)
        w("\n" + mdoc(L, "%s run" % kind) + "open Set\n\nnamespace H16Num\n\n" + HDR)
        w("def %s_X0 : AF2 := %s 128 %s %s %d %d\n\n" % (nm, L.segname(), lint(L.w_in), lbool(cneg), m, rr))
        for k, st in enumerate(data):
            w("def %s_c%d : List AStepData := [\n  %s]\n\n" % (nm, k, A.sd(st)))
            w("def %s_X%d : AF2 := %s\n\n" % (nm, k + 1, A.laf2(st["X1"])))
            w("theorem %s_chk%d : checkChainAff 128 %s %s_X%d %s_c%d = true := by\n  decide +kernel\n\n" % (nm, k, qb, nm, k, nm, k))
            w("theorem %s_last%d : chainLastAff %s_X%d %s_c%d = %s_X%d := by decide +kernel\n\n" % (nm, k, nm, k, nm, k, nm, k + 1))
        w("def %s : List AStepData := %s\n\n" % (nm, " ++ (".join("%s_c%d" % (nm, k) for k in range(K)) + ")" * (K - 1)))
        chk = "%s_chk%d" % (nm, K - 1)
        for k in reversed(range(K - 1)): chk = "checkChainAff_append_of %s_chk%d %s_last%d (%s)" % (nm, k, nm, k, chk)
        w("theorem %s_check : checkChainAff 128 %s %s_X0 %s = true :=\n  %s\n\n" % (nm, qb, nm, nm, chk))
        lst = "%s_last%d" % (nm, K - 1)
        for k in reversed(range(K - 1)): lst = "(chainLastAff_append_of %s_last%d).trans (%s)" % (nm, k, lst)
        w("theorem %s_lastAll : chainLastAff %s_X0 %s = %s_X%d :=\n  %s\n\n" % (nm, nm, nm, nm, K, lst))
        pb = cr["Pball"]; D = 2 ** P
        pln, phn = ilo(pb), ihi(pb)
        w("def %s_cross : ACross :=\n  ⟨%s,\n   %d, %d, %d, %d, %d, %d⟩\n\n" % (nm, A.sd(cr["step"]), cr["c"], cr["r"], pln, D, phn, D))
        w("theorem %s_crossL : ACrossL.check 128 %s %s %s_X%d %s_cross = true := by\n  decide +kernel\n\n" % (nm, qb, lint(L.w), nm, K, nm))
        w("theorem %s_above : aboveLevelB 128 %s %s = true := by\n  decide +kernel\n\n" % (nm, lint(L.w), nm))
        for t in extra_thms: w(t.replace("@", nm))
        w("end H16Num\n")

def lean_pair(outdir, L, pf, box, G_=10):
    pre = "C4L%d" % L.n; low = "c4L%d" % L.n; qb = "%sQB" % low; qbmod = "%sQB" % pre
    pname = "%sD0" % low; ps = pf["ps"]; KC = len(ps); Kl, Rl = lb(pf["K"]), lb(pf["Rho"])
    def Zn(k): return "%s_Z%d" % (pname, k)
    groups = [list(range(k, min(k + G_, KC))) for k in range(0, KC, G_)]; files = []
    cneg, m, rr = L.call(pf["run"]); assert (cneg, m, rr) == L.call(box)
    p = os.path.join(outdir, "%sPair0Z.lean" % pre); files.append(p)
    with open(p, "w") as f:
        w = f.write
        w(banner(L, "order-2 pair run: start and step data"))
        w("import Hilbert16.Ode.C4Slice.%s\nimport Hilbert16.Ode.SegLine\n\n" % qbmod + mdoc(L, "pair run, data") + "namespace H16Num\n\n" + HDR)
        w("def %s : KQ2 := %s 128 %s %s %d %d\n\n" % (Zn(0), L.pairname(), lint(L.w_in), lbool(cneg), m, rr))
        for k, s_ in enumerate(ps):
            w("def %s_c%d : List PStepDataQ := [\n  %s]\n\n" % (pname, k, Q2.psd(s_)))
            w("def %s : KQ2 := %s\n\n" % (Zn(k + 1), Q2.lk2(s_.Z1)))
        w("end H16Num\n")
    for g, idx in enumerate(groups):
        p = os.path.join(outdir, "%sPair0K%d.lean" % (pre, g)); files.append(p)
        with open(p, "w") as f:
            w = f.write
            w(banner(L, "order-2 pair run: step checks %d–%d" % (idx[0], idx[-1])))
            w("import Hilbert16.Ode.C4Slice.%sPair0Z\n\n" % pre + mdoc(L, "pair run, step checks") + "namespace H16Num\n\n" + HDR)
            for k in idx:
                w("theorem %s_chk%d : checkChainQ 128 %s %s %s %s %s_c%d = true := by\n  decide +kernel\n\n" % (pname, k, qb, Kl, Rl, Zn(k), pname, k))
                w("theorem %s_last%d : chainLastQ %s %s_c%d = %s := by decide +kernel\n\n" % (pname, k, Zn(k), pname, k, Zn(k + 1)))
            w("end H16Num\n")
    p = os.path.join(outdir, "%sPair0.lean" % pre); files.append(p)
    sc = pf["sc"]; c, r = pf["c"], pf["r"]
    assert (sc.hn, sc.hd) == (box["cr"]["step"]["hn"], box["cr"]["step"]["hd"]) and (c, r) == (box["cr"]["c"], box["cr"]["r"])
    with open(p, "w") as f:
        w = f.write
        w(banner(L, "order-2 pair run: chain, crossing step, window"))
        w("import Hilbert16.Ode.C4Slice.%sPair0Z\n" % pre)
        for g in range(len(groups)): w("import Hilbert16.Ode.C4Slice.%sPair0K%d\n" % (pre, g))
        w("import Hilbert16.Ode.Pair2Leg\n")
        w("\n" + mdoc(L, "pair run, chain, crossing step and window") + "namespace H16Num\n\n" + HDR)
        w("def %s : List PStepDataQ := %s\n\n" % (pname, " ++ (".join("%s_c%d" % (pname, k) for k in range(KC)) + ")" * (KC - 1)))
        chk = "%s_chk%d" % (pname, KC - 1)
        for k in reversed(range(KC - 1)): chk = "checkChainQ_append_of %s_chk%d %s_last%d (%s)" % (pname, k, pname, k, chk)
        w("theorem %s_check : checkChainQ 128 %s %s %s %s %s = true :=\n  %s\n\n" % (pname, qb, Kl, Rl, Zn(0), pname, chk))
        lst = "%s_last%d" % (pname, KC - 1)
        for k in reversed(range(KC - 1)): lst = "(chainLastQ_append_of %s_last%d).trans (%s)" % (pname, k, lst)
        w("theorem %s_lastAll : chainLastQ %s %s = %s :=\n  %s\n\n" % (pname, Zn(0), pname, Zn(KC), lst))
        w("/-- Pair crossing step (the step that contains the crossing-time ball [c−r, c+r]). -/\n")
        w("def %s_crossStep : PStepDataQ :=\n  %s\n\n" % (pname, Q2.psd(sc)))
        w("def %s_sc : PStepQ := %s_crossStep.cert %s\n\n" % (pname, pname, Zn(KC)))
        w("theorem %s_crossStepChk : %s_sc.check 128 %s %s %s = true ∧ ((%s_sc.ball 128 %s).dxE 128 %s).negB = true := by\n"
          "  constructor <;> decide +kernel\n\n" % (pname, pname, qb, Kl, Rl, pname, Rl, qb))
        Tb = "⟨false, %d, %d⟩" % (c, r)
        w("/-- Inputs of the window check: D1, D2 = hulls of the divided-difference forms of (u1, u2) on the\n"
          "crossing-time ball Tb = [c−r, c+r]; B = position box there (posBQ). -/\n")
        w("theorem %s_winData :\n    (Q2.hull (%s_sc.outAt 128 %s %s %s).1.2, Q2.hull (%s_sc.outAt 128 %s %s %s).2.2,\n"
          "     posBQ 128 %s (%s_sc.outAt 128 %s %s %s).1, posBQ 128 %s (%s_sc.outAt 128 %s %s %s).2) =\n"
          "    (%s, %s, %s, %s) := by decide +kernel\n\n" %
          (pname, pname, qb, Kl, Tb, pname, qb, Kl, Tb, Rl, pname, qb, Kl, Tb, Rl, pname, qb, Kl, Tb,
           lb(pf["D1"]), lb(pf["D2"]), lb(pf["Bx"][0]), lb(pf["Bx"][1])))
        Rln, Rhn = pf["Rn"]
        w("/-- The two ends `R_l = Rln/Rld`, `R_h = Rhn/Rhd` of the field-ratio interval used by `winGenB`. -/\n")
        w("def %s_R : (ℤ × ℕ) × (ℤ × ℕ) := ((%d, %d), (%d, %d))\n\n" % (pname, Rln, RDEN, Rhn, RDEN))
        w("theorem %s_win : winGenB 128 %s %s %s (%s, %s) %s %s %d %d %s %s %d %d = true := by\n  decide +kernel\n\n" %
          (pname, qb, lb(pf["D1"]), lb(pf["D2"]), lb(pf["Bx"][0]), lb(pf["Bx"][1]), lint(Rln), lint(Rhn), RDEN, RDEN,
           lint(pf["mn"]), lint(pf["Mn"]), MD, MD))
        w("/-- Slope bounds of the leg map (over `10^24`), the `mn`, `Mn` of `%s_win`. -/\n"
          "def %s_slope : ℤ × ℤ := (%d, %d)\n\nend H16Num\n" % (pname, pname, pf["mn"], pf["Mn"]))
    return files

# ------------------------------------------------------------------ one leg
def JF(q): q = Fr(q); return [q.numerator, q.denominator]
def emit_leg(n, lo, hi, src):
    t0 = time.time(); L = SLeg(n); pre = "C4L%d" % n; low = "c4L%d" % n
    recs = [dict(kind="header", leg=n, src=L.src[0], tgt=L.tgt[0], j=L.j, s1=L.s1, s2=L.s2, w=L.w, kappa=L.kap, P=P,
                 N=C.args.N, tol=repr(C.args.tol), HD=C.HD, Qrat=[JF(q) for q in L.Qrat[0] + L.Qrat[1]],
                 QB=[C.JB(b) for b in L.Q[0] + L.Q[1]], input_lo=JF(lo), input_hi=JF(hi), input_src=src,
                 sigma=list(L.sigma), start_kind=L.kind, w_in=L.w_in, w_out=L.w, k=L.k,
                 conventions="balls [sign,m,r] = (+-m ± r)/2^P; AF2 = ((x0,x1),(y0,y1)) value x0 + x1*delta; "
                             "u = sigma z (notes/c4_formats.md §1.2); u2 at the crossing = target section parameter")]
    box = C.run_leg(L, lo, hi, C.args.N, C.args.tol)
    cb = L.call(box); recs[0]["box_call"] = [L.segname(), L.w_in, cb[0], cb[1], cb[2]]
    recs += C.aff_records(L, "box", box["X0"], box["data"], box["cr"], {})
    eps = []
    for e, y in enumerate((lo, hi)):
        r = C.run_leg(L, y, y, C.args.N, C.args.tol); eps.append(r); ce = L.call(r)
        assert ce[2] == 2
        er = C.aff_records(L, "ep", r["X0"], r["data"], r["cr"], dict(ep=e, y=JF(y)))
        er[0]["call"] = [L.segname(), L.w_in, ce[0], ce[1], ce[2]]; recs += er
    ELlo, ELhi = T.lo(eps[0]["cr"]["Pball"]), T.hi(eps[0]["cr"]["Pball"])
    EHlo, EHhi = T.lo(eps[1]["cr"]["Pball"]), T.hi(eps[1]["cr"]["Pball"])
    assert ELhi < EHlo, "endpoint images not ordered (slope sign)"
    Ilo, Ihi = ELlo, EHhi
    pf = pair_run(L, lo, hi)
    assert [s_["hn"] for s_ in pf["run"]["data"]] == [s_["hn"] for s_ in box["data"]], "pair steps != box steps"
    assert pf["mn"] > 0, "slope not positive"
    # Lean-check emulations
    chk = {}
    for tag, r in (("B", box), ("EL", eps[0]), ("EH", eps[1])):
        assert aboveLevel(L.w, r["data"]), "aboveLevelB fails on %s" % tag
        assert G.negB(G.dxE(P, L.Q, r["cr"]["step"])), "F1 < 0 at the crossing (%s)" % tag
    tb = [st["E"] for st in box["data"]] + [box["cr"]["step"]["E"]]
    if n == 1:
        bad, cl = chainWin(L, box["X0"], box["data"]); cw = winMiss(L, box["cr"]["step"]["E"])
        assert not bad and cw, ("chainWinOK", bad, cw)
        chk["winOK"] = dict(form="chainWinOK ∧ winMissB(cross)", clauses=cl)
    elif n == 9:
        bw = [k for k, st in enumerate(box["data"]) if not winMiss(L, st["E"])]
        assert not bw, ("legWinOK chain", bw); chk["winOK"] = dict(form="legWinOK chain boxes")
        chk["cross_box_touches_W"] = not winMiss(L, box["cr"]["step"]["E"])
    else:
        bw = [k for k, E in enumerate(tb) if not winMiss(L, E)]
        assert not bw, ("legWinOK tubeBoxes", bw); chk["winOK"] = dict(form="legWinOK tubeBoxes")
    t3 = tube(L, tb, 3); t2 = tube(L, tb, 2)
    assert not t3["fail"] and not t3["x0fail"], ("tubeOK fuel 3", t3["fail"], t3["x0fail"])
    chk["tube3"] = dict(minmarg=float(t3["minmarg"][0]), minmarg_box=t3["minmarg"][1], minrel=float(t3["minrel"][0]),
                        minrel_box=t3["minrel"][1], maxdepth=t3["maxdepth"], fuel2_fail=t2["fail"], boxes=len(tb))
    for k, s_ in enumerate(pf["ps"]):
        recs.append(dict(kind="pair_step", i=k, N=s_.N, hn=s_.hn, hd=s_.hd, A=s_.A, E=C.JP(s_.E), AD=s_.AD, ED=C.JP(s_.ED), Z1=C.JKQ2(s_.Z1)))
    sc = pf["sc"]
    recs.append(dict(kind="pair_cross", N=sc.N, hn=sc.hn, hd=sc.hd, A=sc.A, E=C.JP(sc.E), AD=sc.AD, ED=C.JP(sc.ED), Z1=C.JKQ2(sc.Z1),
                     Z0=C.JKQ2(pf["Z0"]), K=C.JB(pf["K"]), Rho=C.JB(pf["Rho"]), c=pf["c"], r=pf["r"], D1=C.JB(pf["D1"]), D2=C.JB(pf["D2"]),
                     B=C.JP(pf["Bx"]), F1=C.JB(pf["F1"]), F2=C.JB(pf["F2"]), R=[JF(pf["R"][0]), JF(pf["R"][1])],
                     m=JF(pf["m_exact"]), M=JF(pf["M_exact"]), mn=pf["mn"], Mn=pf["Mn"], MD=MD,
                     mn_exact=pf["mn_exact"], Mn_exact=pf["Mn_exact"],
                     winGen=dict(Rln=pf["Rn"][0], Rld=RDEN, Rhn=pf["Rn"][1], Rhd=RDEN, widen=pf["Rwid"],
                                 Vl=C.JB(pf["Vl"]), Vh=C.JB(pf["Vh"]), call=[L.pairname(), L.w_in] + list(L.call(pf["run"])))))
    recs.append(dict(kind="image", leg=n, lo=JF(Ilo), hi=JF(Ihi), orient=1,
                     note="I_%d = [Pln of the EL crossing, Phn of the EH crossing] / 2^128; positive slope (winGenB mn > 0)" % n))
    nsteps = dict(box=len(box["data"]) + 1, ep=[len(r["data"]) + 1 for r in eps], pair=len(pf["ps"]) + 1)
    bad_u = sum(1 for x in recs if x["kind"].endswith("_step") and x.get("avoid_u") is False)
    bad_o = sum(1 for x in recs if x["kind"].endswith("_step") and "avoid_orig" in x and x["avoid_orig"] is None)
    assert bad_u == 0, "u-coordinate avoidB (checkChainAff) fails"
    Tlo = Fr(sum(s_["hn"] for s_ in box["data"]), C.HD) + Fr(box["cr"]["c"] - box["cr"]["r"], 2 ** P)
    summ = dict(kind="summary", leg=n, steps=nsteps, slope=[pf["mn"], pf["Mn"]], MD=MD, image=[JF(Ilo), JF(Ihi)],
                kappa=L.kap, kappa_gen_m6=L.kap_old, tau_lb_F=JF(Tlo / L.kap), checks=chk,
                m_exact=JF(pf["m_exact"]), M_exact=JF(pf["M_exact"]), avoid_u_failures=bad_u, avoid_orig_failures=bad_o)
    recs.append(summ)
    out = os.path.join(opt.jsonldir, "c4_leg%d.jsonl" % n)
    with open(out, "w") as f:
        for x in recs: f.write(json.dumps(x, sort_keys=True) + "\n")
    if n == 4 and opt.m6leg4:
        with open(os.path.join(opt.jsonldir, "m6_c4_leg4.jsonl"), "w") as f:
            for x in recs: f.write(json.dumps(x, sort_keys=True) + "\n")
    files = []
    if not opt.nolean:
        od = os.path.abspath(opt.leanout); os.makedirs(od, exist_ok=True)
        p = os.path.join(od, "%sQB.lean" % pre); lean_qb(p, L); files.append(p)
        if n == 1:
            ex_i = ["Hilbert16.Ode.TimeScale"]
            ex_t = ["theorem @_winOK : chainWinOK 128 (yzQBs 128 5) σ23 @_X0 @ = true ∧\n"
                    "    winMissB 128 σ23 @_cross.step.E = true := by\n  constructor <;> decide +kernel\n\n"]
        elif n == 9:
            ex_i = []; ex_t = ["theorem @_winOK : legWinOK 128 %s (@.map AStepData.E) = true := by\n  decide +kernel\n\n" % L.lsigma()]
        else:
            ex_i = []; ex_t = ["theorem @_winOK : legWinOK 128 %s (tubeBoxes @ @_cross) = true := by\n  decide +kernel\n\n" % L.lsigma()]
        ex_t.append("theorem @_tubeOK : tubeOK 128 (yzQB 128) 0 1 false 3\n    ((tubeBoxes @ @_cross).map (SPerm.inv %s).appB) = true := by\n"
                    "  decide +kernel\n\n" % L.lsigma())
        for tag, kind, r, ei, et in (("B", "Box", box, ex_i, ex_t), ("EL", "EpLo", eps[0], [], []), ("EH", "EpHi", eps[1], [], [])):
            p = os.path.join(od, "%s%s.lean" % (pre, kind)); lean_aff(p, L, tag, kind, r, ei, et); files.append(p)
        files += lean_pair(od, L, pf, box)
    info = dict(leg=n, sigma=L.lsigma(), u=L.udesc(), kind=L.kind, kappa=L.kap, kappa_gen_m6=L.kap_old, steps=nsteps,
                input=[float(lo), float(hi)], I=[float(Ilo), float(Ihi)], Iw=float(Ihi - Ilo),
                slope=[pf["mn"] / MD, pf["Mn"] / MD], slope_exact=[float(pf["m_exact"]), float(pf["M_exact"])],
                winGen_R=[float(pf["R"][0]), float(pf["R"][1])], winGen_widen=pf["Rwid"],
                ball_excess=[float(pf["m_exact"] - Fr(pf["mn"], MD)), float(Fr(pf["Mn"], MD) - pf["M_exact"])],
                tube3=chk["tube3"], window=chk["winOK"]["form"], cross_touches_W=chk.get("cross_box_touches_W"),
                jsonl="cert/" + os.path.basename(out), lean_files=len(files), secs=round(time.time() - t0, 1))
    print(json.dumps(info), flush=True)
    return dict(I=(Ilo, Ihi), EP=(lo, hi), slope=(Fr(pf["mn"], MD), Fr(pf["Mn"], MD)), info=info,
                ep_centres=(eps[0]["cm"], eps[1]["cm"]), box=(box["cm"], box["rm"]))

def old_image(n):
    img = [json.loads(l) for l in open(os.path.join(HERE, "m6_c4_leg%d.jsonl" % n)) if '"kind": "image"' in l][0]
    return Fr(*img["lo"]), Fr(*img["hi"])
def old_input(n):
    h = json.loads(open(os.path.join(HERE, "m6_c4_leg%d.jsonl" % n)).readline())
    return Fr(*h["input_lo"]), Fr(*h["input_hi"])

def main():
    legs = [int(x) for x in opt.legs.split(",")]; res = {}; summary = dict(legs=[])
    for n in legs:
        if n == 1: lo, hi = BRACKET; src = "bracket [a, b] (gen_m6_c4.BRACKET)"
        elif n - 1 in res: lo, hi = res[n - 1]["I"]; src = "image of leg %d (this run)" % (n - 1)
        else: lo, hi = old_image(n - 1); src = "image record of m6_c4_leg%d.jsonl (unchanged leg)" % (n - 1)
        res[n] = emit_leg(n, lo, hi, src); summary["legs"].append(res[n]["info"])
        if n == 1:
            assert res[1]["I"] == old_input(2), "I_1 != input of the existing leg 2"
            assert res[1]["I"] == old_image(1), "I_1 differs from the old leg-1 image"
    for n in legs:
        if n + 1 in res: assert res[n + 1]["EP"] == res[n]["I"]
    if all(k in res for k in (1, 4, 5, 6, 7, 8, 9)):
        a, b = BRACKET; I9 = res[9]["I"]
        assert a < I9[0] and I9[1] < b, "I_9 not inside (a, b)"
        s2, s3 = [None, None], [None, None]
        for k, nn in ((2, 2), (3, 3)):
            pc = [json.loads(l) for l in open(os.path.join(HERE, "m6_c4_leg%d.jsonl" % nn)) if '"kind": "pair_cross"' in l][0]
            res[nn] = dict(slope=(Fr(pc["mn"], pc["MD"]), Fr(pc["Mn"], pc["MD"])))
        lo_p = hi_p = Fr(1)
        for nn in range(1, 10): lo_p *= res[nn]["slope"][0]; hi_p *= res[nn]["slope"][1]
        assert 0 < lo_p and hi_p < 1
        summary.update(closure=dict(I9=[float(I9[0]), float(I9[1])], Pa_minus_a=float(I9[0] - a), b_minus_Pb=float(b - I9[1]),
                                    I9_exact=[JF(I9[0]), JF(I9[1])]),
                       slope_product=[float(lo_p), float(hi_p)])
        print(json.dumps(dict(closure=summary["closure"], slope_product=summary["slope_product"])), flush=True)
    if opt.summary: json.dump(summary, open(opt.summary, "w"), indent=1, sort_keys=True, default=str)

if __name__ == "__main__":
    main()
