#!/usr/bin/env python3
"""Cycle-4 tube pre-check (untrusted, pure stdlib, deterministic).

Reads cert/c4_leg{n}.jsonl (legs 1, 4-9) and cert/m6_c4_leg{2,3}.jsonl and, for every a-priori box E of the whole-input C0 run of
each leg (box_step records + the crossing step box_cross), mapped back to ORIGINAL coordinates (undo the leg's
signed permutation; E is a set of positions, so the kappa time scaling does not touch it):

 1. W1 < 0 with the Lean checker of notes/afftube_spec.md §2.1-2.2, emulated bit for bit (Num/Ball.lean B.add/
    B.neg/B.sub/B.mul/B.ofInt/B.ofRat, p = 128):  wcB p (yzQB p) 0 1 X = (x - 0)*G - (y - 1)*F, fieldB term order
    as QF.field, wSignRec with fuel 2 (B.halves 4-way split, recursively).  Also re-run with the kappa-scaled
    field (coefficients B.ofRat n (d*kappa)) to confirm the sign is invariant under the positive time scaling.
 2. legWinOK: x_hi < 0 or x_lo > 0 or y_lo >= 1 or y_hi <= 0 (box misses W = {0} x (0,1)).
 3. x = 0 condition of arc_W1_of_boxes: x_lo <= 0 <= x_hi  ->  y_lo > 0.
usage: c4_tube_precheck.py [--json OUT]
"""
import json, os, sys
from fractions import Fraction as Fr
P = 128
D = os.path.dirname(os.path.abspath(__file__))

# ---- Num/Ball.lean, B = (s : bool, m : nat, r : nat)

def leg_jsonl(n):
    """Valid data: cert/c4_leg{n}.jsonl (legs 1, 4-9, notes/c4_legs.md); legs 2-3: cert/m6_c4_leg{n}.jsonl."""
    f = os.path.join(D, "c4_leg%d.jsonl" % n)
    return f if os.path.exists(f) else os.path.join(D, "m6_c4_leg%d.jsonl" % n)

def add(a, b):
    if a[0] == b[0]: return (a[0], a[1] + b[1], a[2] + b[2])
    if b[1] <= a[1]: return (a[0], a[1] - b[1], a[2] + b[2])
    return (b[0], b[1] - a[1], a[2] + b[2])
def neg(a): return (not a[0], a[1], a[2])
def sub(a, b): return add(a, neg(b))
def mul(a, b): return (a[0] != b[0], (a[1] * b[1]) >> P, ((a[1] * b[2] + a[2] * b[1] + a[2] * b[2]) >> P) + 2)
def ofInt(n): return (n < 0, abs(n) << P, 0)
def ofRat(n, d): return (n < 0, (abs(n) << P) // d, 1)
def zval(b): return -b[1] if b[0] else b[1]
def posB(b): return (not b[0]) and b[2] < b[1]
def negB(b): return b[0] and b[2] < b[1]
def ofZ(z, r): return (z < 0, abs(z), r)
def halves(b):
    c = zval(b); h = (b[2] + 1) // 2
    return ofZ(c - h, h + 1), ofZ(c + h, h + 1)
def lo(b): return Fr(zval(b) - b[2], 2 ** P)
def hi(b): return Fr(zval(b) + b[2], 2 ** P)

def yzQB(k=1):    # yzQB p (YuZengStep.lean); k > 1: coefficients divided by kappa (QF.scale), all via ofRat/ofInt
    a = [(-1, 50000000), (-1, 1), (-10, 1), (49, 10), (1, 1)]; b = [(1, 1), (0, 1), (1, 1), (-6027, 250), (0, 1)]
    if k == 1:
        f = lambda n, d: ofInt(n) if d == 1 else ofRat(n, d)
        return [f(*t) for t in a], [f(*t) for t in b]
    return [ofRat(n, d * k) for n, d in a], [ofRat(n, d * k) for n, d in b]
def fieldB(Q, X):
    x, y = X; xx, xy, yy = mul(x, x), mul(x, y), mul(y, y)
    def row(c): return add(add(add(add(mul(c[0], x), mul(c[1], y)), mul(c[2], xx)), mul(c[3], xy)), mul(c[4], yy))
    return row(Q[0]), row(Q[1])
def wcB(Q, cx, cy, X):
    F, G = fieldB(Q, X)
    return sub(mul(sub(X[0], ofInt(cx)), G), mul(sub(X[1], ofInt(cy)), F))
def wSignRec(Q, n, X, stats, depth=0):
    """negative sign (cycle 4, pos = false).  stats: deepest level used, worst leaf upper bound."""
    w = wcB(Q, 0, 1, X)
    if negB(w):
        stats["depth"] = max(stats["depth"], depth); u = hi(w)
        if stats["up"] is None or u > stats["up"]: stats["up"] = u
        return True
    if n == 0: stats["fail"] = True; return False
    hx, hy = halves(X[0]), halves(X[1])
    r = True
    for a in hx:
        for b in hy:
            r = wSignRec(Q, n - 1, (a, b), stats, depth + 1) and r      # evaluate all leaves (stats); Lean's && is lazy
    return r

def toB(j): return (bool(j[0]), j[1], j[2])
def back(h, E):
    """u-coordinate box -> original (x, y) box: z_j = s1*u1, z_{1-j} = s2*u2 (exact on balls)."""
    u1, u2 = toB(E[0]), toB(E[1])
    a = u1 if h["s1"] > 0 else neg(u1); b = u2 if h["s2"] > 0 else neg(u2)
    return (a, b) if h["j"] == 0 else (b, a)

def main():
    Q1 = yzQB(); out = dict(legs=[]); t0 = Fr(0); glob = None; globrel = None; allwin = []
    for n in range(1, 10):
        R = [json.loads(l) for l in open(leg_jsonl(n))]
        h = R[0]; kap = h["kappa"]; Qk = yzQB(kap)
        steps = [r for r in R if r["kind"] == "box_step"] + [r for r in R if r["kind"] == "box_cross"]
        t = t0; rec = dict(leg=n, kappa=kap, boxes=len(steps), split=0, depth2=0, fail=0, kappa_disagree=0,
                           win_ok=0, win_fail=[], x0_boxes=0, x0_viol=[])
        for k, s in enumerate(steps):
            dt = Fr(s["hn"], s["hd"] * kap); X = back(h, s["E"])
            st = dict(depth=0, up=None, fail=False); ok = wSignRec(Q1, 2, X, st)
            stk = dict(depth=0, up=None, fail=False); okk = wSignRec(Qk, 2, X, stk)
            if ok != okk: rec["kappa_disagree"] += 1
            if not ok: rec["fail"] += 1
            if st["depth"] >= 1: rec["split"] += 1
            if st["depth"] >= 2: rec["depth2"] += 1
            xl, xh, yl, yh = lo(X[0]), hi(X[0]), lo(X[1]), hi(X[1])
            cross = s["kind"] == "box_cross"
            info = dict(leg=n, step=k, cross=cross, t0=float(t), t1=float(t + dt), x=[float(xl), float(xh)], y=[float(yl), float(yh)])
            if st["up"] is not None:
                marg = -st["up"]
                wc = wcB(Q1, 0, 1, ((X[0][0], X[0][1], 0), (X[1][0], X[1][1], 0)))   # W1 at the box centre
                rel = marg / -Fr(zval(wc), 2 ** P) if zval(wc) < 0 else Fr(0)
                if "minrel" not in rec or rel < rec["minrel"][0]: rec["minrel"] = (rel, dict(info, depth=st["depth"], wcentre=float(Fr(zval(wc), 2 ** P))))
                if globrel is None or rel < globrel[0]: globrel = (rel, dict(info, depth=st["depth"], wcentre=float(Fr(zval(wc), 2 ** P)), up=float(st["up"])))
                if glob is None or marg < glob[0]: glob = (marg, dict(info, depth=st["depth"], up=float(st["up"])))
                if "minmarg" not in rec or marg < rec["minmarg"][0]: rec["minmarg"] = (marg, dict(info, depth=st["depth"]))
            if xh < 0 or xl > 0 or yl >= 1 or yh <= 0: rec["win_ok"] += 1
            else: rec["win_fail"].append(info); allwin.append(info)
            if xl <= 0 <= xh:
                rec["x0_boxes"] += 1
                if not yl > 0: rec["x0_viol"].append(info)
            t += dt
        rec["Tchain"] = float(t - t0); t0 = t
        rec["minmarg"] = (float(rec["minmarg"][0]), rec["minmarg"][1]) if "minmarg" in rec else None
        rec["minrel"] = (float(rec["minrel"][0]), rec["minrel"][1]) if "minrel" in rec else None
        out["legs"].append(rec)
        print("leg %d k=%d boxes %d split %d (depth2 %d) fail %d kappa-disagree %d | min W1 margin %.3e at step %s t=%.6f | "
              "min rel %.3f (step %s) | legWinOK %d/%d | x0-boxes %d viol %d" % (n, kap, rec["boxes"], rec["split"], rec["depth2"], rec["fail"],
              rec["kappa_disagree"], rec["minmarg"][0] if rec["minmarg"] else float("nan"),
              rec["minmarg"][1]["step"] if rec["minmarg"] else "-", rec["minmarg"][1]["t0"] if rec["minmarg"] else 0,
              rec["minrel"][0], rec["minrel"][1]["step"], rec["win_ok"], rec["boxes"], rec["x0_boxes"], len(rec["x0_viol"])), flush=True)
    out["global_min_rel_margin"] = (float(globrel[0]), globrel[1])
    print("GLOBAL min relative W1 margin (-upper/|W1(centre)|) %.4f" % globrel[0], json.dumps(globrel[1]))
    out["global_min_margin"] = (float(glob[0]), glob[1]); out["window_touching"] = allwin; out["T_total"] = float(t0)
    print("GLOBAL min W1 margin %.4e" % glob[0], json.dumps(glob[1]))
    for w in allwin: print("WINDOW-TOUCHING", json.dumps(w))
    if len(sys.argv) > 2 and sys.argv[1] == "--json":
        json.dump(out, open(sys.argv[2], "w"), indent=1, sort_keys=True)

if __name__ == "__main__":
    main()
