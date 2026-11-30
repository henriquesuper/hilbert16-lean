#!/usr/bin/env python3
"""M6 cycle-4 generator, PHASE 1 (measurement only; writes no Lean).  Untrusted.

Leg chain S0 -> S1 -> ... -> S8 -> S0 (notes/c4_design.md §3.1).  Each leg integrates the CONSTANT-scaled field
F/kappa (kappa = 2^k) in signed-permuted coordinates u = (s1*z_j, s2*z_{1-j}) where the target section is
z_j = v, chosen so that u1 DEcreases through w = s1*v at the crossing (design §3.3 convention).  The arithmetic
is the existing dyadic-ball / affine / order-2 code of gen_m2_steps, gen_m3_return, gen_m4_bracket,
gen_m5_divdiff, gen_m5_q2 (imported, not edited), so step data are of the kind the existing checkers accept.

New (no Lean counterpart yet, see design §3.3): level crossing u1 = w (CrossLevel), window avoidance with the
extra "E.y >= 1" clause (AvoidWin), general window slope  [P] in [D2] - [F2/F1](B) * [D1]  (WindowGen), where
D1, D2 are the order-2 divided-difference forms at the crossing-time ball and B the position box there.

usage: gen_m6_c4.py emit LEG [--jsonl F] [--leanout DIR] [--nolean] [--tubefuel 2]   slice certificate data (JSONL) + PROVISIONAL Lean
       gen_m6_c4.py c0 [--tol T] [--N N]          whole-bracket + endpoint C0 chain, per-leg steps / boxes
       gen_m6_c4.py pair LEG [--ratio R] [--maxdepth D] [--prec P]   order-2 pair runs on leg LEG's input
"""
import sys, os, time, json, math, argparse
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
ap = argparse.ArgumentParser()
ap.add_argument("mode"); ap.add_argument("leg", nargs="?", type=int, default=0)
ap.add_argument("--tol", type=float, default=1e-20); ap.add_argument("--N", type=int, default=20)
ap.add_argument("--prec", type=int, default=128); ap.add_argument("--ratio", type=float, default=1.5)
ap.add_argument("--maxdepth", type=int, default=7); ap.add_argument("--ks", type=float, default=25.0)
ap.add_argument("--legin", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "m6_c4_c0.json"))
ap.add_argument("--maxseg", type=int, default=0); ap.add_argument("--out", default="")
ap.add_argument("--leanout", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean", "Hilbert16", "Ode", "C4Slice"))
ap.add_argument("--jsonl", default=""); ap.add_argument("--nolean", action="store_true")
ap.add_argument("--tubefuel", type=int, default=2,
                help="step admissibility also requires the cycle-4 tube test W1 < 0 (wSignRec, this fuel) on E; -1 = off")
args = ap.parse_args() if __name__ == "__main__" else ap.parse_args(["c0"])
import gen_m4_bracket as A
A.P = args.prec                                    # precision experiment (module globals read at call time)
import gen_m3_return as G, gen_m5_divdiff as M5
M5.P = A.P
import gen_m5_q2 as Q2
Q2.P = A.P; Q2.S = (False, 0, 1 << A.P)
from gen_m2_steps import ZERO, add, neg, mul, ofrat, zval, jets
P = A.P
HD = 1 << 16                                       # one denominator for all legs; hn is free (Lean accepts any)

# Yu-Zeng field, monomials (x, y, x^2, xy, y^2)
FA = [Fr(-1, 50000000), Fr(-1), Fr(-10), Fr(49, 10), Fr(1)]
FB = [Fr(1), Fr(0), Fr(1), Fr(-6027, 250), Fr(0)]
# sections: (name, j, v, window on other coord (lo, hi), crossing direction of z_j)
SEC = [("S0", 0, 0, (0, 1), -1), ("S1", 1, 1, (-3, 0), +1), ("S2", 1, 10, (-10, 0), +1), ("S3", 1, 50, (-30, 0), +1),
       ("S4", 0, 0, (100, 400), +1), ("S5", 1, 50, (10, 80), -1), ("S6", 1, 10, (10, 60), -1),
       ("S7", 0, 4, (0, 2), -1), ("S8", 0, 1, (0, 1), -1), ("S0", 0, 0, (0, 1), -1)]
LEGMAX = [1.0, 10.0, 50.0, 170.4, 170.4, 50.0, 25.1, 4.0, 1.0]   # max |z| on leg (float orbit, design §1/§3.1)
BRACKET = (Fr(444261, 10000000), Fr(444281, 10000000))

def kappa_of(i): return 2 ** max(0, math.ceil(math.log2(max(1.0, args.ks * LEGMAX[i]))))

class Leg:
    def __init__(s, i):
        s.i = i; s.src, s.tgt = SEC[i], SEC[i + 1]
        _, s.j, v, s.win, dr = s.tgt
        s.s1 = -dr; s.s2 = 1; s.w = s.s1 * v; s.kap = kappa_of(i)
        s.Q = s.conjQB()
    def z_of_u(s):       # z coordinate k = sign * u_idx :  returns [(idx, sign) for x, (idx, sign) for y]
        return [(0, s.s1), (1, s.s2)] if s.j == 0 else [(1, s.s2), (0, s.s1)]
    def conjQB(s):
        (ix, sx), (iy, sy) = s.z_of_u()
        # monomials of z in terms of u-monomials (u1, u2, u1^2, u1u2, u2^2)
        def lin(idx, sg): return {(1, 0) if idx == 0 else (0, 1): Fr(sg)}
        def prod(p, q):
            r = {}
            for (a, b), c in p.items():
                for (e, f), d in q.items(): r[(a + e, b + f)] = r.get((a + e, b + f), 0) + c * d
            return r
        X, Y = lin(ix, sx), lin(iy, sy); mons = [X, Y, prod(X, X), prod(X, Y), prod(Y, Y)]
        def poly(co):
            r = {}
            for c, mo in zip(co, mons):
                for k, d in mo.items(): r[k] = r.get(k, 0) + c * d
            return r
        Fz = [poly(FA), poly(FB)]
        zj = 0 if s.j == 0 else 1
        Fu = [{k: s.s1 * c for k, c in Fz[zj].items()}, {k: s.s2 * c for k, c in Fz[1 - zj].items()}]
        order = [(1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
        s.Qrat = [[Fu[c].get(k, Fr(0)) / s.kap for k in order] for c in (0, 1)]
        return tuple([ofrat(P, q.numerator, q.denominator) for q in row] for row in s.Qrat)
    # ----- coordinates
    def other_u_to_z(s, b): return b if s.s2 > 0 else neg(b)   # orig coordinate of the target section param
    def zballs(s, ub):   # ub = (u1 ball, u2 ball) -> (x ball, y ball)
        out = []
        for idx, sg in s.z_of_u(): out.append(ub[idx] if sg > 0 else neg(ub[idx]))
        return out
    def start_X(s, lo, hi):
        """AF2 for {src section} x [lo, hi] (other coordinate), in u coordinates."""
        _, jp, vp, _, _ = s.src
        cm = int(((lo + hi) / 2) * 2 ** P); rm = int(-(-((hi - lo) / 2) * 2 ** P // 1)) + 2
        var = ((cm < 0, abs(cm), 0), (False, rm, 0)); const = ((vp < 0, abs(vp) << P, 0), ZERO)
        zf = [const, var] if jp == 0 else [var, const]           # (x form, y form)
        u = [None, None]
        for k, (idx, sg) in enumerate(s.z_of_u()):
            f = zf[k]; u[idx] = f if sg > 0 else (neg(f[0]), neg(f[1]))
        return tuple(u), cm, rm
    def wball(s): return (s.w < 0, abs(s.w) << P, 0)

def avoidW(L, st, X0):
    """E misses W = {0} x (0,1) (orig coords): existing avoidB clauses + new 'E.y >= 1' (AvoidWin)."""
    E = st["E"]; Ex, Ey = L.zballs(E)
    jE = jets(P, L.Q, E[0], E[1], 1); Fx = L.zballs((jE[0][1], jE[1][1]))[0]
    X0x = L.zballs(A.hull2(X0))[0]; X1x = L.zballs(A.hull2(st["X1"]))[0]
    one = (False, 1 << P, 0)
    return (G.negB(Ey) or G.nonnegB(add(Ey, neg(one))) or G.posB(Ex) or G.negB(Ex) or
            (G.negB(Fx) and (G.nonposB(X0x) or G.posB(X1x))) or (G.posB(Fx) and (G.nonnegB(X0x) or G.negB(X1x))))

def tube_ok(L, st):
    """Cycle-4 tube (notes/c4_tube_precheck.md): W1 < 0 on E mapped back to original coordinates, with the Lean
    checker emulation of cert/c4_tube_precheck.py (wSignRec, fuel args.tubefuel).  Legs whose boxes all pass
    anyway (legs 2-4) get exactly the same steps as without this test."""
    if args.tubefuel < 0: return True
    import c4_tube_precheck as T
    X = tuple(L.zballs(st["E"]))
    return T.wSignRec(T.yzQB(), args.tubefuel, X, dict(depth=0, up=None, fail=False))

def near_target(L, X):
    H = A.hull2(X); oz = zval(L.other_u_to_z(H[1])) / 2.0 ** P
    return (zval(H[0]) - zval(L.wball())) > 0 and L.win[0] < oz < L.win[1]

def zero_level(L, N, X):
    jX = jets(P, L.Q, A.hull2(X)[0], A.hull2(X)[1], N)
    cs = [zval(b) / 2.0 ** P for b in jX[0]]; cs[0] -= L.w
    f = lambda t: sum(c * t ** k for k, c in enumerate(cs)); df = lambda t: sum(k * c * t ** (k - 1) for k, c in enumerate(cs) if k)
    t = 0.0
    for _ in range(80):
        d = df(t)
        if d == 0: return None
        t -= f(t) / d
        if abs(t) > 1e6: return None
    return t if abs(f(t)) < 1e-12 * max(1, abs(L.w)) else None

def across_level(L, N, X, hmax):
    """Copy of gen_m4_bracket.across with x -> u1 - w (CrossLevel)."""
    H = A.hull2(X); s = zero_level(L, N, X); W = L.wball()
    if s is None or s <= 0 or s > hmax: return None
    for fac in (1.25, 1.5, 2.0, 3.0):
        hn = int(s * fac * HD) + 1
        try: st = A.astep(L.Q, N, hn, HD, X)
        except RuntimeError: continue
        if not G.negB(G.dxE(P, L.Q, st)): continue
        jc = jets(P, L.Q, H[0], H[1], 1); sp = abs(zval(jc[0][1])) / 2.0 ** P
        w = max(H[0][2] / 2.0 ** P, 1e-40) / max(sp, 1e-30) * 1.02
        c = int(round(s * 2 ** P))
        for _ in range(4):        # exact-centre Newton refinement (float Newton is only ~1e-16 relative)
            oc = A.aout(L.Q, N, X, st["E"], (False, c, 0)); vc = zval(add(oc[0][0], neg(W)))
            c += int(round(vc / max(sp, 1e-30)))     # u1 decreasing: dt = +u1/|u1dot|
        for _ in range(120):
            r = int(w * 2 ** P) + 1
            if r > c or (c + r) * HD > hn * 2 ** P: break
            o1 = A.aout(L.Q, N, X, st["E"], (False, c - r, 0)); o2 = A.aout(L.Q, N, X, st["E"], (False, c + r, 0))
            if G.posB(add(A.hull(o1[0]), neg(W))) and G.negB(add(A.hull(o2[0]), neg(W))):
                ob = A.aout(L.Q, N, X, st["E"], (False, c, r))
                return dict(step=st, c=c, r=r, Pball=L.other_u_to_z(A.hull(ob[1])))
            w *= 1.15
    return None

def run_leg(L, lo, hi, N, tol, maxsteps=3000):
    """C0 affine run of {src} x [lo, hi] to the target section.  Returns dict or raises RuntimeError."""
    X, cm, rm = L.start_X(lo, hi); X0 = X; data = []; h = 1e-3; t = 0
    while True:
        if data and near_target(L, X):
            cr = across_level(L, N, X, 64 * h)
            if cr is not None:
                pb = cr["Pball"]; plo = Fr(zval(pb) - pb[2], 2 ** P); phi = Fr(zval(pb) + pb[2], 2 ** P)
                T = Fr(sum(d["hn"] for d in data), HD) + Fr(cr["c"], 2 ** P)
                return dict(data=data, cr=cr, cm=cm, rm=rm, X0=X0, lo=plo, hi=phi, T=T / L.kap)
        ch = None; hh = h * 1.6
        if data and near_target(L, X):
            zs = zero_level(L, N, X)
            if zs is not None and zs > 0:
                H = A.hull2(X); jc = jets(P, L.Q, H[0], H[1], 1)
                rs = (H[0][2] / 2.0 ** P) / max(abs(zval(jc[0][1])) / 2.0 ** P, 1e-30)
                hh = min(hh, max(0.5 * (zs - 1.1 * rs), 0.05 * zs))
        for _ in range(60):
            hn = max(1, int(hh * HD))
            try: st = A.astep(L.Q, N, hn, HD, X)
            except (RuntimeError, AssertionError): st = None
            if st and G.remrad(P, L.Q, st) <= tol * 2 ** P and avoidW(L, st, X) and tube_ok(L, st): ch = st; break
            hh *= 0.75
            if hh * HD < 1: break
        if ch is None: raise RuntimeError("no admissible step at u=%s after %d steps" % (
            [zval(b) / 2.0 ** P for b in A.hull2(X)], len(data)))
        h = ch["hn"] / HD; data.append(ch); X = ch["X1"]
        if len(data) > maxsteps: raise RuntimeError("too many steps (%d)" % len(data))

def c0_interval(L, lo, hi, N, tol, depth=0, maxdepth=4):
    """Whole-interval run; on failure split in 2 (recursively).  Returns list of run summaries."""
    try:
        r = run_leg(L, lo, hi, N, tol)
        rad = max(A.hull2(r["data"][-1]["X1"])[0][2], A.hull2(r["data"][-1]["X1"])[1][2]) / 2.0 ** P
        return [dict(lo=lo, hi=hi, steps=len(r["data"]) + 1, plo=r["lo"], phi=r["hi"], T=r["T"], rad=rad)]
    except RuntimeError as e:
        if depth >= maxdepth: raise
        print("   leg %d split depth %d (%s)" % (L.i + 1, depth + 1, e), flush=True)
        mid = (lo + hi) / 2
        return c0_interval(L, lo, mid, N, tol, depth + 1, maxdepth) + c0_interval(L, mid, hi, N, tol, depth + 1, maxdepth)

def cmd_c0():
    """Endpoint point runs leg by leg (I_i = hull of the images of the rational endpoints of I_{i-1}; valid as
    the image of I_{i-1} once DDOn gives monotonicity), then one whole-interval box per leg on I_{i-1}
    (split in 2 on failure) to see whether wrapping forces several boxes."""
    res = dict(N=args.N, tol=args.tol, prec=P, legs=[]); I = BRACKET; t0 = time.time()
    for i in range(9):
        L = Leg(i); t1 = time.time(); ep = []
        for y in I:
            r = run_leg(L, y, y, args.N, args.tol); ep.append((r["lo"], r["hi"], len(r["data"]) + 1, r["T"]))
        nlo = min(e[0] for e in ep); nhi = max(e[1] for e in ep)
        rec = dict(leg=i + 1, kappa=L.kap, inlo=str(I[0]), inhi=str(I[1]), inw=float(I[1] - I[0]),
                   ep_steps=[e[2] for e in ep], ep_rad=[float(e[1] - e[0]) / 2 for e in ep],
                   orient=1 if ep[1][0] > ep[0][1] else -1, T=[float(e[3]) for e in ep],
                   outlo=str(nlo), outhi=str(nhi), outw=float(nhi - nlo))
        try:
            boxes = c0_interval(L, I[0], I[1], args.N, args.tol, maxdepth=3)
            rec.update(boxes=len(boxes), box_steps=sum(b["steps"] for b in boxes),
                       box_imgw=float(max(b["phi"] for b in boxes) - min(b["plo"] for b in boxes)))
        except RuntimeError as e: rec.update(boxes=None, box_err=str(e)[:100])
        rec["secs"] = round(time.time() - t1, 1)
        print(json.dumps(rec), flush=True); res["legs"].append(rec); I = (nlo, nhi)
    res["final"] = (str(I[0]), str(I[1])); res["finalf"] = (float(I[0]), float(I[1])); res["secs"] = round(time.time() - t0, 1)
    res["bracket"] = dict(legs=res["legs"])
    print("DONE final", res["finalf"], "secs", res["secs"], flush=True)
    json.dump(res, open(args.out or args.legin, "w"), indent=1)

# ----------------------------------------------------------------------------------------------- pair runs
def pair_seg(L, lo, hi, N, tol):
    """C0 box run + order-2 pair run (gen_m5_q2.PSQ, same steps) + general window slope at the crossing."""
    r = run_leg(L, lo, hi, N, tol); cm, rm = r["cm"], r["rm"]
    kk = -(-(rm * rm) // (2 * 2 ** P)); K = (False, kk, kk); Rho = (False, 0, rm)
    X0 = r["X0"]; Z = []
    for f in X0:          # f = (centre ball, noise ball): constant coordinate iff noise is ZERO
        if f[1][1] == 0: Z.append((((f[0], ZERO), (ZERO, ZERO)), Q2.qz()))
        else:
            sg = f[1][0]
            Z.append(((((f[0][0], f[0][1], 0), (sg, rm, 0)), (ZERO, ZERO)), Q2.qofB((sg, 1 << P, 0))))
    Z = tuple(Z)
    for st in r["data"]:
        Z = Q2.PSQ(L.Q, K, Rho, st["N"], st["hn"], st["hd"], Z).Z1
    cst = r["cr"]["step"]; c, rr = r["cr"]["c"], r["cr"]["r"]
    s = Q2.PSQ(L.Q, K, Rho, cst["N"], cst["hn"], cst["hd"], Z)
    assert G.negB(G.dxE(P, L.Q, dict(E=s.E, N=cst["N"])))
    o = s.outAt((False, c, rr))
    D1, D2 = Q2.qhull(o[0][1]), Q2.qhull(o[1][1])
    B = (Q2.posB(Rho, o[0]), Q2.posB(Rho, o[1]))
    jB = jets(P, L.Q, B[0], B[1], 1); F1, F2 = jB[0][1], jB[1][1]
    iv = lambda b: (Fr(zval(b) - b[2], 2 ** P), Fr(zval(b) + b[2], 2 ** P))
    (f1l, f1h), (f2l, f2h), (d1l, d1h), (d2l, d2h) = iv(F1), iv(F2), iv(D1), iv(D2)
    assert f1h < 0
    Rs = [a / b for a in (f2l, f2h) for b in (f1l, f1h)]; Rl, Rh = min(Rs), max(Rs)
    prods = [a * b for a in (Rl, Rh) for b in (d1l, d1h)]
    ml, mh = d2l - max(prods), d2h - min(prods)
    if L.s2 < 0: ml, mh = -mh, -ml
    # start parameter = ORIGINAL other coordinate of the source section: start_X already gives the varying
    # u-coordinate the noise sign of z -> u, and the seeded derivative copies that sign, so no flip here.
    return dict(m=ml, M=mh, steps=len(r["data"]) + 1, D1=float(d1h - d1l), D2=float(d2h - d2l), R=(float(Rl), float(Rh)))

def cmd_pair():
    i = args.leg - 1; L = Leg(i)
    if args.legin.endswith(".log"): c0 = [json.loads(l) for l in open(args.legin) if l.startswith("{")][i]
    else: c0 = json.load(open(args.legin))["legs"][i]
    lo, hi = Fr(c0["inlo"]), Fr(c0["inhi"]); t0 = time.time()
    todo = [(lo, hi, 0)]; done = []; fails = 0
    while todo:
        a, b, d = todo.pop(0)
        try:
            r = pair_seg(L, a, b, args.N, args.tol); ok = (r["m"] > 0 and r["M"] <= args.ratio * r["m"]) or \
                (r["M"] < 0 and r["m"] >= args.ratio * r["M"])
        except (RuntimeError, AssertionError) as e:
            r = dict(err=str(e)[:80]); ok = False
        r.update(lo=float(a), hi=float(b), depth=d, ok=ok, t=round(time.time() - t0, 1))
        print(json.dumps({k: (float(v) if isinstance(v, Fr) else v) for k, v in r.items()}), flush=True)
        if ok: done.append((a, b, r))
        elif d < args.maxdepth: m = (a + b) / 2; todo += [(a, m, d + 1), (m, b, d + 1)]
        else: fails += 1; print("GIVE UP segment", float(a), float(b)); break
        if args.maxseg and len(done) + len(todo) > args.maxseg: print("maxseg cap"); break
    if done:
        mm = min(abs(r["m"]) if r["m"] > 0 else abs(r["M"]) for _, _, r in done)
        MM = max(abs(r["M"]) if r["m"] > 0 else abs(r["m"]) for _, _, r in done)
        sgn = 1 if done[0][2]["m"] > 0 else -1
    else: mm = MM = sgn = None
    summ = dict(leg=i + 1, kappa=L.kap, prec=P, ratio=args.ratio, segs=len(done), pending=len(todo), fails=fails,
                steps=sum(r["steps"] for _, _, r in done), sign=sgn, m=mm and float(mm), M=MM and float(MM),
                secs=round(time.time() - t0, 1), inw=float(hi - lo))
    print("SUMMARY", json.dumps(summ), flush=True)

# ================================================================================ emit (vertical slice, legs 2-4)
# Writes (1) cert/m6_c4_leg{n}.jsonl: the full certificate data as exact integers (balls = [sign, m, r] at
# scale 2^-P; rationals = [num, den]); deterministic (no timings), and (2) PROVISIONAL Lean files in
# lean/Hilbert16/Ode/C4Slice/ (NOT imported by Hilbert16.lean).  Files that only use existing checkers
# (checkChainAff / checkChainQ / AStep.check / PStepQ.check on the conjugated+scaled QF as a plain QF B) build
# today; the leg theorem (C4L{n}Leg.lean) needs the provisional lemmas and is NOT meant to build yet.
from gen_m2_steps import lb, lpair
MDQ = 10 ** 24
def JB(b): return [1 if b[0] else 0, b[1], b[2]]
def JP(X): return [JB(X[0]), JB(X[1])]
def JAF(X): return [[JB(X[0][0]), JB(X[0][1])], [JB(X[1][0]), JB(X[1][1])]]
def JQ2(a): return [[JB(a[0][0]), JB(a[0][1])], [JB(a[1][0]), JB(a[1][1])]]
def JKQ2(Z): return [[JQ2(Z[0][0]), JQ2(Z[0][1])], [JQ2(Z[1][0]), JQ2(Z[1][1])]]
def JF(q): q = Fr(q); return [q.numerator, q.denominator]
def bdy(b): return Fr(zval(b) - b[2], 2 ** P), Fr(zval(b) + b[2], 2 ** P)

def avoid_clause(L, st, X0):
    """Which AvoidWin clause (original coordinates, W = {0} x (0,1)) certifies this step; None if none."""
    E = st["E"]; Ex, Ey = L.zballs(E)
    jE = jets(P, L.Q, E[0], E[1], 1); Fx = L.zballs((jE[0][1], jE[1][1]))[0]
    X0x = L.zballs(A.hull2(X0))[0]; X1x = L.zballs(A.hull2(st["X1"]))[0]; one = (False, 1 << P, 0)
    for nm, ok in (("Ey<0", G.negB(Ey)), ("Ey>=1", G.nonnegB(add(Ey, neg(one)))), ("Ex>0", G.posB(Ex)),
                   ("Ex<0", G.negB(Ex)), ("x-dec", G.negB(Fx) and (G.nonposB(X0x) or G.posB(X1x))),
                   ("x-inc", G.posB(Fx) and (G.nonnegB(X0x) or G.negB(X1x)))):
        if ok: return nm
    return None

def aff_records(L, kind, X0, data, cr, extra):
    recs = [dict(kind=kind + "_start", X0=JAF(X0), **extra)]; X = X0
    for k, st in enumerate(data):
        recs.append(dict(kind=kind + "_step", i=k, N=st["N"], hn=st["hn"], hd=st["hd"], A=st["A"], E=JP(st["E"]),
                         X1=JAF(st["X1"]), remrad=G.remrad(P, L.Q, st),
                         avoid_u=bool(A.avoid(L.Q, st, X)), avoid_orig=avoid_clause(L, st, X), **extra))
        X = st["X1"]
    st = cr["step"]; pb = cr["Pball"]
    recs.append(dict(kind=kind + "_cross", N=st["N"], hn=st["hn"], hd=st["hd"], A=st["A"], E=JP(st["E"]), X1=JAF(st["X1"]),
                     c=cr["c"], r=cr["r"], w=L.w, Pball=JB(pb), Plo=JF(bdy(pb)[0]), Phi=JF(bdy(pb)[1]), **extra))
    return recs

def pair_full(L, lo, hi, N, tol):
    r = run_leg(L, lo, hi, N, tol); cm, rm = r["cm"], r["rm"]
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
    jB = jets(P, L.Q, Bx[0], Bx[1], 1); F1, F2 = jB[0][1], jB[1][1]
    (f1l, f1h), (f2l, f2h), (d1l, d1h), (d2l, d2h) = bdy(F1), bdy(F2), bdy(D1), bdy(D2)
    assert f1h < 0, "WindowGen needs F1 < 0 on B"
    Rs = [x / y for x in (f2l, f2h) for y in (f1l, f1h)]; Rl, Rh = min(Rs), max(Rs)
    pr = [x * y for x in (Rl, Rh) for y in (d1l, d1h)]; ml, mh = d2l - max(pr), d2h - min(pr)
    if L.s2 < 0: ml, mh = -mh, -ml
    mn = (ml.numerator * MDQ) // ml.denominator; Mn = -((-mh.numerator * MDQ) // mh.denominator)
    return dict(run=r, K=K, Rho=Rho, kk=kk, Z0=Z0, ps=ps, sc=sc, c=c, r=rr, D1=D1, D2=D2, Bx=Bx, F1=F1, F2=F2,
                R=(Rl, Rh), m=ml, M=mh, mn=mn, Mn=Mn)

def leg_input(i):
    prev = os.path.join(os.path.dirname(os.path.abspath(__file__)), "m6_c4_leg%d.jsonl" % i)   # leg i = previous (1-based)
    c0 = json.load(open(args.legin))["legs"][i]
    lo, hi = Fr(c0["inlo"]), Fr(c0["inhi"]); src = "m6_c4_c0.json (endpoint chain)"
    if os.path.exists(prev):
        img = [json.loads(l) for l in open(prev) if '"kind": "image"' in l][0]
        plo, phi = Fr(*img["lo"]), Fr(*img["hi"])
        assert (plo, phi) == (lo, hi), "composition: image of leg %d != input of leg %d in c0 json" % (i, i + 1)
        src = "image record of m6_c4_leg%d.jsonl (== c0 json, checked)" % i
    return lo, hi, src

# ---------------------------------------------------------------------------------------- Lean emitters
HDR = "set_option linter.constructorNameAsVariable false\nset_option linter.style.longLine false\n\n"
PROV = "-- PROVISIONAL cycle-4 slice file, generated by cert/gen_m6_c4.py.  NOT imported by Hilbert16.lean.\n" \
       "-- Provisional names: see the table at the top of notes/c4_slice.md.\n"
def bal(b): return lb(b)

def lean_qb(path, nm, L):
    order = ["a₁", "a₂", "a₃", "a₄", "a₅", "b₁", "b₂", "b₃", "b₄", "b₅"]; q = L.Qrat[0] + L.Qrat[1]
    with open(path, "w") as f:
        w = f.write
        w(PROV + "import Hilbert16.Ode.Pair2Seg\n\nnamespace H16Num\n\n")
        w("/-- PROVISIONAL.  Leg %d: coefficients of κ⁻¹ • (Yu–Zeng field in u = (%s, %s)), κ = %d, as dyadic balls\n"
          "(`B.ofRat 128 n d`, d already multiplied by κ).  To become `(QF.conj σ (yzQB 128)).scale %d`-style data\n"
          "with an enclosure lemma `QF.Encl 128 %s (QF.conjScale …)` (names provisional). -/\n" %
          (L.i + 1, ("u1=%s" % ("y" if L.j else "x")) if L.s1 > 0 else ("u1=-%s" % ("y" if L.j else "x")),
           "u2=%s" % ("x" if L.j else "y") if L.s2 > 0 else "u2=-%s" % ("x" if L.j else "y"), L.kap, L.kap, nm))
        w("def %s : QF B where\n" % nm)
        for o, c in zip(order, q): w("  %s := B.ofRat 128 (%d) %d\n" % (o, c.numerator, c.denominator))
        for o, c, b in zip(order, q, L.Q[0] + L.Q[1]): assert ofrat(P, c.numerator, c.denominator) == b
        w("\nend H16Num\n")

def lean_aff(path, nm, qb, qbmod, X0, data, cr, L, kind):
    """C0 affine chain, one step per theorem, + crossing (existing ACross if w = 0, else explicit level check)."""
    K = len(data)
    with open(path, "w") as f:
        w = f.write
        w(PROV + "-- %s: C0 affine run of leg %d (%d steps + crossing step), checked with the EXISTING checkChainAff\n"
          "-- on the conjugated+scaled QF (its built-in avoidB is the u-coordinate test, see notes/c4_slice.md).\n" % (kind, L.i + 1, K))
        w("import Hilbert16.Ode.C4Slice.%s\n\nopen Set\n\nnamespace H16Num\n\n" % qbmod + HDR)
        w("/-- PROVISIONAL start AF2 (to become `segBoxL …`). -/\ndef %s_X0 : AF2 := %s\n\n" % (nm, A.laf2(X0)))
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
        pb = cr["Pball"]; plo, phi = bdy(pb); D = 2 ** P
        assert plo.denominator in (1, 2) or D % plo.denominator == 0
        pln, phn = plo * D, phi * D; assert pln.denominator == 1 and phn.denominator == 1
        w("/-- Crossing data (ACross used as a container; for w ≠ 0 the check is the provisional `ACrossL.check`). -/\n")
        w("def %s_cross : ACross :=\n  ⟨%s,\n   %d, %d, %d, %d, %d, %d⟩\n\n" % (nm, A.sd(cr["step"]), cr["c"], cr["r"], int(pln), D, int(phn), D))
        if L.w == 0:
            w("theorem %s_crossChk : %s_cross.check 128 %s %s_X%d = true := by\n  decide +kernel\n\n" % (nm, nm, qb, nm, K))
        else:
            W = "⟨%s, %d, 0⟩" % ("true" if L.w < 0 else "false", abs(L.w) << P)
            w("/-- Level-crossing check written out with existing pieces: `ACross.check` with `x` replaced by `u1 − w`,\n"
              "w = %d (the provisional `ACrossL.check 128 QB w X d` should unfold to exactly this). -/\n" % L.w)
            w("def %s_sc : AStep := %s_cross.step.cert %s_X%d\n\n" % (nm, nm, nm, K))
            w("theorem %s_crossLvl : (%s_sc.check 128 %s && (%s_sc.ball.dxE 128 %s).negB &&\n"
              "    Nat.ble %s_cross.r %s_cross.c && Nat.blt 0 %s_cross.step.hd &&\n"
              "    Nat.ble ((%s_cross.c + %s_cross.r) * %s_cross.step.hd) (%s_cross.step.hn * 2 ^ 128) &&\n"
              "    (B.sub (AF.hull (%s_sc.outAt 128 %s %s_cross.T1).1) %s).posB &&\n"
              "    (B.sub (AF.hull (%s_sc.outAt 128 %s %s_cross.T2).1) %s).negB &&\n"
              "    ballInRat 128 (AF.hull (%s_sc.outAt 128 %s %s_cross.Tb).2) %s_cross.Pln %s_cross.Pld %s_cross.Phn %s_cross.Phd) = true := by\n"
              "  decide +kernel\n\n" % ((nm, nm, qb, nm, qb) + (nm,) * 3 + (nm,) * 4 + (nm, qb, nm, W, nm, qb, nm, W) + (nm, qb, nm) + (nm,) * 4))
        w("end H16Num\n")

def lean_pair(outdir, pre, low, qb, qbmod, pf, L, G_=10):
    pname = "%sD0" % low; ps = pf["ps"]; KC = len(ps); Kl, Rl = lb(pf["K"]), lb(pf["Rho"])
    def Zn(k): return "%s_Z%d" % (pname, k)
    groups = [list(range(k, min(k + G_, KC))) for k in range(0, KC, G_)]; files = []
    p = os.path.join(outdir, "%sPair0Z.lean" % pre); files.append(p)
    with open(p, "w") as f:
        w = f.write
        w(PROV + "import Hilbert16.Ode.C4Slice.%s\n\nnamespace H16Num\n\n" % qbmod + HDR)
        w("/-- PROVISIONAL pair start (to become `pairSegQL …`). -/\ndef %s : KQ2 := %s\n\n" % (Zn(0), Q2.lk2(pf["Z0"])))
        for k, s_ in enumerate(ps):
            w("def %s_c%d : List PStepDataQ := [\n  %s]\n\n" % (pname, k, Q2.psd(s_)))
            w("def %s : KQ2 := %s\n\n" % (Zn(k + 1), Q2.lk2(s_.Z1)))
        w("end H16Num\n")
    for g, idx in enumerate(groups):
        p = os.path.join(outdir, "%sPair0K%d.lean" % (pre, g)); files.append(p)
        with open(p, "w") as f:
            w = f.write
            w(PROV + "import Hilbert16.Ode.C4Slice.%sPair0Z\n\nnamespace H16Num\n\n" % pre + HDR)
            for k in idx:
                w("theorem %s_chk%d : checkChainQ 128 %s %s %s %s %s_c%d = true := by\n  decide +kernel\n\n" % (pname, k, qb, Kl, Rl, Zn(k), pname, k))
                w("theorem %s_last%d : chainLastQ %s %s_c%d = %s := by decide +kernel\n\n" % (pname, k, Zn(k), pname, k, Zn(k + 1)))
            w("end H16Num\n")
    p = os.path.join(outdir, "%sPair0.lean" % pre); files.append(p)
    sc = pf["sc"]; c, r = pf["c"], pf["r"]
    with open(p, "w") as f:
        w = f.write
        w(PROV + "import Hilbert16.Ode.C4Slice.%sPair0Z\n" % pre)
        for g in range(len(groups)): w("import Hilbert16.Ode.C4Slice.%sPair0K%d\n" % (pre, g))
        w("\nnamespace H16Num\n\n" + HDR)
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
        w("/-- Inputs of the WindowGen check, pinned by the kernel: D1, D2 = hulls of the divided-difference forms of\n"
          "(u1, u2) on the crossing-time ball Tb = [c−r, c+r]; B = position box there (posBQ). -/\n")
        w("theorem %s_winData :\n    (Q2.hull (%s_sc.outAt 128 %s %s %s).1.2, Q2.hull (%s_sc.outAt 128 %s %s %s).2.2,\n"
          "     posBQ 128 %s (%s_sc.outAt 128 %s %s %s).1, posBQ 128 %s (%s_sc.outAt 128 %s %s %s).2) =\n"
          "    (%s, %s, %s, %s) := by decide +kernel\n\n" %
          (pname, pname, qb, Kl, Tb, pname, qb, Kl, Tb, Rl, pname, qb, Kl, Tb, Rl, pname, qb, Kl, Tb,
           lb(pf["D1"]), lb(pf["D2"]), lb(pf["Bx"][0]), lb(pf["Bx"][1])))
        w("/-- Result (untrusted until WindowGen exists): DDOn (leg map) (%d / 10^24) (%d / 10^24) on the leg input. -/\n"
          "def %s_slope : ℤ × ℤ := (%d, %d)\n\nend H16Num\n" % (pf["mn"], pf["Mn"], pname, pf["mn"], pf["Mn"]))
    return files

def lean_leg(path, pre, low, L, lo, hi, img, pf, qb):
    with open(path, "w") as f:
        w = f.write
        w(PROV + "-- NOT BUILDABLE YET: uses provisional lemmas (QFConj, TimeScale, CrossLevel, SegLine, AvoidWin, WindowGen,\n"
          "-- Pair2Leg, AffLeg, LegMap).  This is the intended statement shape of the leg theorem.\n")
        w("import Hilbert16.Ode.C4Slice.%sBox\nimport Hilbert16.Ode.C4Slice.%sEpLo\nimport Hilbert16.Ode.C4Slice.%sEpHi\n"
          "import Hilbert16.Ode.C4Slice.%sPair0\n-- import Hilbert16.Ode.LegMap   -- provisional\n\nopen Set\n\nnamespace H16Num\n\n" % ((pre,) * 4))
        w("/-\nLeg %d: S%d → S%d, κ = %d, u = (%s·z_%d, z_%d).  Input I_%d = Icc (%d / %d) (%d / %d).\n"
          "Image I_%d = Icc (%d / %d) (%d / %d)  (from the endpoint runs + monotonicity).\n"
          "Slope DDOn bounds: [%d, %d] / 10^24.\n\n"
          "theorem %s_leg :\n  ∃ Lm : LegMap yuZengSystem.toFun (sec S%d) (sec S%d) (Icc lo%d hi%d) (Icc lo%d hi%d) W,\n"
          "    DDOn Lm.P (%d / 10^24) (%d / 10^24) lo%d hi%d ∧ ∀ y ∈ Icc lo%d hi%d, (%s chain time lower bound) / %d ≤ Lm.τ y\n"
          "-- proof sketch: AffLeg (from %s_check, %s_crossLvl, AvoidWin on the steps, QFConj+TimeScale transfer),\n"
          "--   Pair2Leg (from %s_check, %s_crossStepChk, %s_winData + WindowGen), MapsTo_of_DDOn with the endpoint runs.\n-/\n\nend H16Num\n" %
          (L.i + 1, L.i, L.i + 1, L.kap, "−1" if L.s1 < 0 else "1", L.j, 1 - L.j, L.i, lo.numerator, lo.denominator, hi.numerator, hi.denominator,
           L.i + 1, img[0].numerator, img[0].denominator, img[1].numerator, img[1].denominator, pf["mn"], pf["Mn"],
           low, L.i, L.i + 1, L.i, L.i, L.i + 1, L.i + 1, pf["mn"], pf["Mn"], L.i, L.i, L.i, L.i, "%sB" % low, L.kap,
           "%sB" % low, "%sB" % low, "%sD0" % low, "%sD0" % low, "%sD0" % low))

def cmd_emit():
    i = args.leg - 1; L = Leg(i); n = i + 1; pre = "C4L%d" % n; low = "c4L%d" % n; qb = "%sQB" % low
    lo, hi, src = leg_input(i)
    out = args.jsonl or os.path.join(os.path.dirname(os.path.abspath(__file__)), "m6_c4_leg%d.jsonl" % n)
    recs = [dict(kind="header", leg=n, src=L.src[0], tgt=L.tgt[0], j=L.j, s1=L.s1, s2=L.s2, w=L.w, kappa=L.kap, P=P, N=args.N,
                 tol=repr(args.tol), HD=HD, Qrat=[JF(q) for q in L.Qrat[0] + L.Qrat[1]], QB=[JB(b) for b in L.Q[0] + L.Q[1]],
                 input_lo=JF(lo), input_hi=JF(hi), input_src=src,
                 conventions="balls [sign,m,r] = (+-m ± r)/2^P; AF2 = ((x0,x1),(y0,y1)) value x0 + x1*delta; u-coordinates")]
    t0 = time.time()
    box = run_leg(L, lo, hi, args.N, args.tol)
    recs += aff_records(L, "box", box["X0"], box["data"], box["cr"], {})
    eps = []
    for e, y in enumerate((lo, hi)):
        r = run_leg(L, y, y, args.N, args.tol); eps.append(r)
        recs += aff_records(L, "ep", r["X0"], r["data"], r["cr"], dict(ep=e, y=JF(y)))
    ilo = min(bdy(r["cr"]["Pball"])[0] for r in eps); ihi = max(bdy(r["cr"]["Pball"])[1] for r in eps)
    orient = 1 if bdy(eps[1]["cr"]["Pball"])[0] > bdy(eps[0]["cr"]["Pball"])[1] else -1
    tgen_c0 = time.time() - t0
    pf = pair_full(L, lo, hi, args.N, args.tol)
    assert [s_["hn"] for s_ in pf["run"]["data"]] == [s_["hn"] for s_ in box["data"]], "pair steps != box steps"
    for k, s_ in enumerate(pf["ps"]):
        recs.append(dict(kind="pair_step", i=k, N=s_.N, hn=s_.hn, hd=s_.hd, A=s_.A, E=JP(s_.E), AD=s_.AD, ED=JP(s_.ED), Z1=JKQ2(s_.Z1)))
    sc = pf["sc"]
    recs.append(dict(kind="pair_cross", N=sc.N, hn=sc.hn, hd=sc.hd, A=sc.A, E=JP(sc.E), AD=sc.AD, ED=JP(sc.ED), Z1=JKQ2(sc.Z1),
                     Z0=JKQ2(pf["Z0"]), K=JB(pf["K"]), Rho=JB(pf["Rho"]), c=pf["c"], r=pf["r"], D1=JB(pf["D1"]), D2=JB(pf["D2"]),
                     B=JP(pf["Bx"]), F1=JB(pf["F1"]), F2=JB(pf["F2"]), R=[JF(pf["R"][0]), JF(pf["R"][1])],
                     m=JF(pf["m"]), M=JF(pf["M"]), mn=pf["mn"], Mn=pf["Mn"], MD=MDQ))
    sgn = 1 if pf["m"] > 0 else -1
    assert pf["m"] > 0 or pf["M"] < 0, "slope not sign-definite"
    assert sgn == orient, "pair slope sign %d != endpoint orientation %d" % (sgn, orient)
    recs.append(dict(kind="image", leg=n, lo=JF(ilo), hi=JF(ihi), orient=orient,
                     note="I_%d = [min, max] of the endpoint crossing balls; = image of I_%d by monotonicity (DDOn m>0 or M<0)" % (n, n - 1)))
    nsteps = dict(box=len(box["data"]) + 1, ep=[len(r["data"]) + 1 for r in eps], pair=len(pf["ps"]) + 1)
    bad_u = sum(1 for x in recs if x["kind"].endswith("_step") and x.get("avoid_u") is False)
    bad_o = sum(1 for x in recs if x["kind"].endswith("_step") and "avoid_orig" in x and x["avoid_orig"] is None)
    Tlo = Fr(sum(s_["hn"] for s_ in box["data"]), HD) + Fr(box["cr"]["c"] - box["cr"]["r"], 2 ** P)
    recs.append(dict(kind="summary", leg=n, steps=nsteps, m=JF(pf["m"]), M=JF(pf["M"]), image=[JF(ilo), JF(ihi)],
                     avoid_u_failures=bad_u, avoid_orig_failures=bad_o, tau_lb_F=JF(Tlo / L.kap)))
    with open(out, "w") as f:
        for x in recs: f.write(json.dumps(x, sort_keys=True) + "\n")
    files = []
    if not args.nolean:
        od = os.path.abspath(args.leanout); os.makedirs(od, exist_ok=True)
        p = os.path.join(od, "%sQB.lean" % pre); lean_qb(p, qb, L); files.append(p)
        qbmod = "%sQB" % pre
        for nm_, X0_, d_, cr_, kind in (("%sB" % low, box["X0"], box["data"], box["cr"], "Box"),
                                         ("%sEL" % low, eps[0]["X0"], eps[0]["data"], eps[0]["cr"], "EpLo"),
                                         ("%sEH" % low, eps[1]["X0"], eps[1]["data"], eps[1]["cr"], "EpHi")):
            p = os.path.join(od, "%s%s.lean" % (pre, kind)); lean_aff(p, nm_, qb, qbmod, X0_, d_, cr_, L, kind); files.append(p)
        files += lean_pair(od, pre, low, qb, qbmod, pf, L)
        p = os.path.join(od, "%sLeg.lean" % pre); lean_leg(p, pre, low, L, lo, hi, (ilo, ihi), pf, qb); files.append(p)
    print(json.dumps(dict(leg=n, kappa=L.kap, steps=nsteps, m=float(pf["m"]), M=float(pf["M"]), I=[float(ilo), float(ihi)],
                          Iw=float(ihi - ilo), avoid_u_failures=bad_u, avoid_orig_failures=bad_o, tau_lb_F=float(Tlo / L.kap),
                          jsonl=out, jsonl_bytes=os.path.getsize(out), lean_files=len(files),
                          lean_bytes=sum(os.path.getsize(p) for p in files), secs=round(time.time() - t0, 1))), flush=True)

if __name__ == "__main__":
    {"c0": cmd_c0, "pair": cmd_pair, "emit": cmd_emit}[args.mode]()
