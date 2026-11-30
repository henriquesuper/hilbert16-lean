#!/usr/bin/env python3
"""Cross-check the cycle-4 slice Lean data (lean/Hilbert16/Ode/C4Slice/C4L{n}*.lean) against the
generator logs cert/m6_c4_leg{n}.jsonl, for legs 2 and 3.

The Lean literals are the source (they are what the kernel checks); the jsonl is only a comparison.
Every literal is compared integer by integer, in the field order of the Lean structures:
  AStepData  ⟨N, hn, hd, A, E, X1⟩            <-> box_step / ep_step / *_cross
  ACross     ⟨step, c, r, Pln, Pld, Phn, Phd⟩  <-> box_cross / ep_cross (c, r, Plo, Phi)
  PStepDataQ ⟨N, hn, hd, A, E, AD, ED, Z1⟩     <-> pair_step / pair_cross
balls ⟨true/false, m, r⟩ <-> [1/0, m, r]. Also: the coefficients c4L{n}QB (B.ofRat 128 n d) against
header Qrat/QB, the start forms X0/Z0, the level w of the crossing check, K and Rho of the pair chain,
the pinned window data (D1, D2, B), the slope (mn, Mn), and the chaining I_n (leg 3 input = leg 2 image).
Rational pairs (crossing bounds Pln/Pld, Phn/Phd, endpoints, images) are compared by exact value, since the
jsonl may store them reduced; every such case where only the representation differs is listed.
Any difference stops the script with a non-zero exit code.

Usage: python3 cert/check_c4_slice_jsonl.py [legs...]   (default: 2 3)
"""
import json
import os
import re
import sys
from fractions import Fraction as Fr

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "lean", "Hilbert16", "Ode", "C4Slice")
P = 128
TOK = re.compile(r"\b(true|false)\b|(-?\d+)")
checked = 0
repr_notes = []


def fail(msg):
    print("MISMATCH:", msg)
    sys.exit(1)


def toks(text):
    out = []
    for b, n in TOK.findall(text):
        out.append(1 if b == "true" else 0 if b == "false" else int(n))
    return out


def flat(x):
    if isinstance(x, list):
        return [v for e in x for v in flat(e)]
    if isinstance(x, bool):
        return [int(x)]
    return [x]


def src(name):
    return open(os.path.join(LEAN, name + ".lean"), encoding="utf8").read()


def body(text, name):
    m = re.search(r"^(?:def|theorem) " + re.escape(name) + r" :(.*?):=(.*?)(?=\n\n|\Z)", text, re.S | re.M)
    if not m:
        fail("no definition " + name)
    return m.group(1), m.group(2)


def same(what, lean, js):
    global checked
    if lean != js:
        i = next((k for k in range(min(len(lean), len(js))) if lean[k] != js[k]), min(len(lean), len(js)))
        fail("%s: Lean %d tokens, jsonl %d tokens, first difference at %d: %s vs %s"
             % (what, len(lean), len(js), i, lean[i:i + 3], js[i:i + 3]))
    checked += 1


def chunks(text, prefix, typ):
    idx = sorted(int(k) for k in re.findall(r"^def " + re.escape(prefix) + r"(\d+) : " + typ + " :=", text, re.M))
    if idx != list(range(len(idx))) or not idx:
        fail("chunks %s: %s" % (prefix, idx))
    return [t for i in idx for t in toks(body(text, prefix + str(i))[1])]


def same_rat(what, lean_pairs, js_pairs):
    """Compare lists of (num, den) by exact value; note representation-only differences."""
    global checked
    if len(lean_pairs) != len(js_pairs):
        fail("%s: %d vs %d rationals" % (what, len(lean_pairs), len(js_pairs)))
    for (a, b), (c, d) in zip(lean_pairs, js_pairs):
        if Fr(a, b) != Fr(c, d):
            fail("%s: value %s/%s vs %s/%s" % (what, a, b, c, d))
        if (a, b) != (c, d):
            repr_notes.append("%s: Lean %s/%s, jsonl %s/%s (same value)" % (what, a, b, c, d))
    checked += 1


def step_toks(r):
    return [r["N"], r["hn"], r["hd"], r["A"]] + flat(r["E"]) + flat(r["X1"])


def pstep_toks(r):
    return [r["N"], r["hn"], r["hd"], r["A"]] + flat(r["E"]) + [r["AD"]] + flat(r["ED"]) + flat(r["Z1"])


def level_of(text, thm):
    st, _ = body(text, thm)
    lv = set(re.findall(r"B\.sub \(AF\.hull [^⟨]*?\)\.1\) ⟨(true|false), (\d+), 0⟩", st))
    if len(lv) != 1:
        fail("level literal in %s: %s" % (thm, lv))
    (s, m), = lv
    m = int(m)
    if m % (1 << P):
        fail("level in %s is not an integer: %d" % (thm, m))
    return (-1 if s == "true" else 1) * (m >> P)


def check_leg(n):
    recs = [json.loads(l) for l in open(os.path.join(ROOT, "cert", "m6_c4_leg%d.jsonl" % n)) if l.strip()]
    by = {}
    for r in recs:
        by.setdefault(r["kind"], []).append(r)
    hd = by["header"][0]
    pre = "c4L%d" % n
    # coefficients
    qb = src("C4L%dQB" % n)
    rats = [(int(a), int(b)) for a, b in re.findall(r"B\.ofRat 128 \((-?\d+)\) (\d+)", qb)]
    same("leg %d QB rationals" % n, flat([list(x) for x in rats]), flat(hd["Qrat"]))
    balls = [[1 if a < 0 else 0, (abs(a) << P) // b, 1] for a, b in rats]
    same("leg %d QB balls" % n, flat(balls), flat(hd["QB"]))
    # C0 runs: whole input box (B), endpoint lo (EL), endpoint hi (EH)
    for fname, tag, kstart, kstep, kcross, ep in [
            ("Box", "B", "box_start", "box_step", "box_cross", None),
            ("EpLo", "EL", "ep_start", "ep_step", "ep_cross", 0),
            ("EpHi", "EH", "ep_start", "ep_step", "ep_cross", 1)]:
        t = src("C4L%d%s" % (n, fname))
        sel = lambda k: [r for r in by[k] if ep is None or r.get("ep") == ep]
        st, cr = sel(kstart), sel(kcross)
        if len(st) != 1 or len(cr) != 1:
            fail("leg %d %s: %d starts, %d crossings" % (n, fname, len(st), len(cr)))
        same("leg %d %s X0" % (n, fname), toks(body(t, "%s%s_X0" % (pre, tag))[1]), flat(st[0]["X0"]))
        steps = sel(kstep)
        same("leg %d %s steps (%d)" % (n, fname, len(steps)), chunks(t, "%s%s_c" % (pre, tag), "List AStepData"),
             [v for r in steps for v in step_toks(r)])
        c = cr[0]
        ct = toks(body(t, "%s%s_cross" % (pre, tag))[1])
        same("leg %d %s crossing step, c, r" % (n, fname), ct[:-4], step_toks(c) + [c["c"], c["r"]])
        same_rat("leg %d %s crossing bounds" % (n, fname), [(ct[-4], ct[-3]), (ct[-2], ct[-1])],
                 [tuple(c["Plo"]), tuple(c["Phi"])])
        w = level_of(t, "%s%s_crossLvl" % (pre, tag))
        if w != hd["w"] or w != c["w"]:
            fail("leg %d %s level: Lean %d, header %d, crossing %d" % (n, fname, w, hd["w"], c["w"]))
    # endpoint runs start at the rational endpoints of the input interval
    eps = sorted(by["ep_start"], key=lambda r: r["ep"])
    same_rat("leg %d endpoint starts = input interval" % n, [tuple(eps[0]["y"]), tuple(eps[1]["y"])],
             [tuple(hd["input_lo"]), tuple(hd["input_hi"])])
    # order-2 pair run
    z = src("C4L%dPair0Z" % n)
    pc = by["pair_cross"][0]
    same("leg %d pair Z0" % n, toks(body(z, "%sD0_Z0" % pre)[1]), flat(pc["Z0"]))
    ps = by["pair_step"]
    same("leg %d pair steps (%d)" % (n, len(ps)), chunks(z, "%sD0_c" % pre, "List PStepDataQ"),
         [v for r in ps for v in pstep_toks(r)])
    p0 = src("C4L%dPair0" % n)
    same("leg %d pair crossing step" % n, toks(body(p0, "%sD0_crossStep" % pre)[1]), pstep_toks(pc))
    st, _ = body(p0, "%sD0_check" % pre)
    m = re.search(r"checkChainQ 128 " + pre + r"QB ⟨(true|false), (\d+), (\d+)⟩ ⟨(true|false), (\d+), (\d+)⟩", st)
    if not m:
        fail("leg %d: K/Rho literal not found" % n)
    same("leg %d K, Rho" % n, toks(m.group(0).split("QB", 1)[1]), flat(pc["K"]) + flat(pc["Rho"]))
    st, _ = body(p0, "%sD0_winData" % pre)
    rhs = st.rsplit(") =", 1)[1]
    same("leg %d window data D1, D2, B" % n, toks(rhs), flat(pc["D1"]) + flat(pc["D2"]) + flat(pc["B"]))
    same("leg %d slope" % n, toks(body(p0, "%sD0_slope" % pre)[1]), [pc["mn"], pc["Mn"]])
    return by


legs = [int(a) for a in sys.argv[1:]] or [2, 3]
data = {n: check_leg(n) for n in legs}
for n in legs:
    if n - 1 in data:
        img = data[n - 1]["image"][0]
        same_rat("leg %d input = leg %d image" % (n, n - 1),
                 [tuple(data[n]["header"][0]["input_lo"]), tuple(data[n]["header"][0]["input_hi"])],
                 [tuple(img["lo"]), tuple(img["hi"])])
for note in repr_notes:
    print("note (representation only):", note)
print("cross-check OK: legs %s, %d comparisons, Lean literals == jsonl" % (legs, checked))
