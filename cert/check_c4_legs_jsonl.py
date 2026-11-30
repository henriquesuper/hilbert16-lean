#!/usr/bin/env python3
"""Cross-check the cycle-4 Lean data of legs 1 and 4-9 (lean/Hilbert16/Ode/C4Slice/C4L{n}*.lean, written by
cert/gen_c4_legs.py in the formats of notes/c4_formats.md) against the generator logs cert/c4_leg{n}.jsonl.
Extension of cert/check_c4_slice_jsonl.py (legs 2-3, unchanged); for legs 2 and 3 this script reads
cert/m6_c4_leg{2,3}.jsonl and only uses them for the chaining checks.

The Lean literals are the source (they are what the kernel checks); the jsonl is only a comparison.
Every literal is compared integer by integer, in the field order of the Lean structures:
  AStepData  ⟨N, hn, hd, A, E, X1⟩            <-> box_step / ep_step / *_cross
  ACross     ⟨step, c, r, Pln, Pld, Phn, Phd⟩  <-> box_cross / ep_cross (c, r, Plo, Phi)
  PStepDataQ ⟨N, hn, hd, A, E, AD, ED, Z1⟩     <-> pair_step / pair_cross
balls ⟨true/false, m, r⟩ <-> [1/0, m, r]. Also: the coefficients c4L{n}QB (B.ofRat 128 n d) against
header Qrat/QB, the start forms X0/Z0, the level w of the crossing check, K and Rho of the pair chain,
the pinned window data (D1, D2, B), the slope (mn, Mn), and the chaining I_n (leg n+1 input = leg n image).
New for these legs: the start calls segBoxL/segBoxL2/pairSegQL/pairSegQL2 (arguments, and the emulated value
against the jsonl X0), the level of ACrossL.check in `_crossL`, the level of `_above`, the winGenB literals
`_R`/`_win` (R, D1, D2, B, mn, Mn, MD), and closure I_9 ⊂ (a, b).
Rational pairs (crossing bounds Pln/Pld, Phn/Phd, endpoints, images) are compared by exact value, since the
jsonl may store them reduced; every such case where only the representation differs is listed.
Any difference stops the script with a non-zero exit code.

Usage: python3 cert/check_c4_legs_jsonl.py [legs...]   (default: 1 4 5 6 7 8 9)
"""
import json
import os
import re
import sys
from fractions import Fraction as Fr

ROOT = os.environ.get("H16_ROOT") or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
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


def call_args(text, name, fn):
    _, rhs = body(text, name)
    m = re.fullmatch(r"\s*(segBoxL2?|pairSegQL2?) 128 \(?(-?\d+)\)? (true|false) (\d+) (\d+)\s*", rhs)
    if not m or m.group(1) != fn:
        fail("start call %s: %r" % (name, rhs[:80]))
    return [m.group(1), int(m.group(2)), m.group(3) == "true", int(m.group(4)), int(m.group(5))]


def segbox(fn, w, cneg, m, r):
    c = [[1 if w < 0 else 0, abs(w) << P, 0], [1 if w < 0 else 0, 0, 0]]
    if fn == "segBoxL":
        return [c, [[int(cneg), m, 0], [0, r, 0]]]
    return [[[int(cneg), m, 0], [1, r, 0]], c]


def level_of(text, thm, pat):
    st, _ = body(text, thm)
    m = re.search(pat, st)
    if not m:
        fail("level literal in %s" % thm)
    return int(m.group(1))


def check_leg(n):
    recs = [json.loads(l) for l in open(os.path.join(ROOT, "cert", "c4_leg%d.jsonl" % n)) if l.strip()]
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
        call = call_args(t, "%s%s_X0" % (pre, tag), "segBoxL" if hd["start_kind"] == "A" else "segBoxL2")
        jcall = hd["box_call"] if ep is None else st[0]["call"]
        same("leg %d %s start call" % (n, fname), flat([call[1], call[2], call[3], call[4]]), flat(jcall[1:]))
        if call[1] != hd["w_in"]:
            fail("leg %d %s start level %d != w_in %d" % (n, fname, call[1], hd["w_in"]))
        same("leg %d %s X0 (call value)" % (n, fname), flat(segbox(*call)), flat(st[0]["X0"]))
        steps = sel(kstep)
        same("leg %d %s steps (%d)" % (n, fname, len(steps)), chunks(t, "%s%s_c" % (pre, tag), "List AStepData"),
             [v for r in steps for v in step_toks(r)])
        c = cr[0]
        ct = toks(body(t, "%s%s_cross" % (pre, tag))[1])
        same("leg %d %s crossing step, c, r" % (n, fname), ct[:-4], step_toks(c) + [c["c"], c["r"]])
        same_rat("leg %d %s crossing bounds" % (n, fname), [(ct[-4], ct[-3]), (ct[-2], ct[-1])],
                 [tuple(c["Plo"]), tuple(c["Phi"])])
        w = level_of(t, "%s%s_crossL" % (pre, tag), r"ACrossL\.check 128 c4L\d+QB \(?(-?\d+)\)? ")
        wa = level_of(t, "%s%s_above" % (pre, tag), r"aboveLevelB 128 \(?(-?\d+)\)? ")
        if w != hd["w"] or w != c["w"] or wa != w or w != hd["w_out"]:
            fail("leg %d %s level: Lean %d, header %d, crossing %d" % (n, fname, w, hd["w"], c["w"]))
    # endpoint runs start at the rational endpoints of the input interval
    eps = sorted(by["ep_start"], key=lambda r: r["ep"])
    same_rat("leg %d endpoint starts = input interval" % n, [tuple(eps[0]["y"]), tuple(eps[1]["y"])],
             [tuple(hd["input_lo"]), tuple(hd["input_hi"])])
    # order-2 pair run
    z = src("C4L%dPair0Z" % n)
    pc = by["pair_cross"][0]
    zc = call_args(z, "%sD0_Z0" % pre, "pairSegQL" if hd["start_kind"] == "A" else "pairSegQL2")
    same("leg %d pair Z0 call (= Box call)" % n, flat(zc[1:]), flat(hd["box_call"][1:]))
    same("leg %d pair Z0 call (jsonl)" % n, flat(zc[1:]), flat(pc["winGen"]["call"][1:]))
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
    wg = pc["winGen"]
    same("leg %d R" % n, toks(body(p0, "%sD0_R" % pre)[1]), [wg["Rln"], wg["Rld"], wg["Rhn"], wg["Rhd"]])
    st, _ = body(p0, "%sD0_win" % pre)
    same("leg %d winGenB literals" % n, toks(st.split("QB", 1)[1]),
         flat(pc["D1"]) + flat(pc["D2"]) + flat(pc["B"]) + [wg["Rln"], wg["Rhn"], wg["Rld"], wg["Rhd"],
                                                            pc["mn"], pc["Mn"], pc["MD"], pc["MD"]] + [1])
    if not pc["mn"] > 0:
        fail("leg %d slope not positive" % n)
    bc = [r for r in by["box_cross"]][0]
    ct = toks(body(p0, "%sD0_crossStep" % pre)[1])
    if ct[1:3] != [bc["hn"], bc["hd"]] or [pc["c"], pc["r"]] != [bc["c"], bc["r"]]:
        fail("leg %d pair crossing step / window != Box crossing" % n)
    if [r["hn"] for r in ps] != [r["hn"] for r in by["box_step"]]:
        fail("leg %d pair hn sequence != Box hn sequence" % n)
    return by


legs = [int(a) for a in sys.argv[1:]] or [1, 4, 5, 6, 7, 8, 9]
data = {n: check_leg(n) for n in legs}
for n in (2, 3):
    f = os.path.join(ROOT, "cert", "m6_c4_leg%d.jsonl" % n)
    if n not in data and os.path.exists(f):
        rr = [json.loads(l) for l in open(f) if l.strip()]
        data[n] = {"header": [r for r in rr if r["kind"] == "header"], "image": [r for r in rr if r["kind"] == "image"]}
for n in sorted(data):
    if n - 1 in data and (n in legs or n - 1 in legs):
        img = data[n - 1]["image"][0]
        same_rat("leg %d input = leg %d image" % (n, n - 1),
                 [tuple(data[n]["header"][0]["input_lo"]), tuple(data[n]["header"][0]["input_hi"])],
                 [tuple(img["lo"]), tuple(img["hi"])])
if 1 in data and 9 in data:
    a, b = Fr(*data[1]["header"][0]["input_lo"]), Fr(*data[1]["header"][0]["input_hi"])
    i9 = data[9]["image"][0]
    if not (a < Fr(*i9["lo"]) and Fr(*i9["hi"]) < b):
        fail("closure: I_9 not inside (a, b)")
    checked += 1
for note in repr_notes:
    print("note (representation only):", note)
print("cross-check OK: legs %s, %d comparisons, Lean literals == jsonl" % (legs, checked))
