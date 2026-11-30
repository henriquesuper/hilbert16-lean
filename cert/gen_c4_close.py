#!/usr/bin/env python3
"""Emit the cycle-4 glue: lean/Hilbert16/Ode/C4Glue/Leg{1..9}.lean.

Leg n's glue restates the generator's certificates (lean/Hilbert16/Ode/C4Slice/C4L{n}*.lean; for
legs 2-3 also the existing glue lean/Hilbert16/Ode/C4Slice23.lean) and builds, with legMap_A /
legMap_B (Ode/LegKinds.lean), the theorem

  c4_leg{n}_G : ∃ L : LegMap yuZengSystem.toFun S_in S_out (Icc lo hi) (Icc lo' hi') _,
      DDOn L.P (mn/md) (Mn/Md) lo hi ∧ (τ lower bound) ∧ (arc in the run's boxes, original coords)

with [lo, hi] = [a, b] for leg 1 and the image of leg n-1 otherwise, and [lo', hi'] the bounds of
the endpoint runs' crossings (c4L{n}Olo, c4L{n}Ohi). Sections, σ, κ and start kinds follow
notes/c4_formats.md §1.2. Every number is read from the Lean data files (the source, cross-checked
against cert/c4_leg{n}.jsonl by cert/check_c4_legs_jsonl.py and cert/check_c4_slice_jsonl.py).
Untrusted: every claim is checked by Lean.

Usage: python3 cert/gen_c4_close.py
"""
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ODE = os.path.join(ROOT, "lean", "Hilbert16", "Ode")
D = os.path.join(ODE, "C4Slice")
OUT = os.path.join(ODE, "C4Glue")
BALL = r"⟨(?:true|false), \d+, \d+⟩"
A_, B_ = 444261, 444281          # the bracket [A_, B_] / 10^7

# leg: (σ, κ, kind, S_in, S_out, avoidance)
LEGS = {
    1: ("σ23", "(2 ^ 5)", "B", "verticalSection 0", "sec 1", "chain"),
    2: ("σ23", "256", "A", "sec 1", "sec 10", "win"),
    3: ("σ23", "2048", "A", "sec 10", "sec 50", "win"),
    4: ("⟨false, true, true⟩", "8192", "B", "sec 50", "vsecN 0", "win"),
    5: ("⟨true, false, true⟩", "8192", "B", "vsecN 0", "secN 50", "win"),
    6: ("⟨true, false, true⟩", "2048", "A", "secN 50", "secN 10", "win"),
    7: ("⟨false, false, false⟩", "1024", "B", "secN 10", "vsec 4", "win"),
    8: ("⟨false, false, false⟩", "128", "A", "vsec 4", "vsec 1", "win"),
    9: ("⟨false, false, false⟩", "32", "A", "vsec 1", "verticalSection 0", "final"),
}


def src(name):
    return open(os.path.join(D, name + ".lean"), encoding="utf8").read()


SLICE23 = open(os.path.join(ODE, "C4Slice23.lean"), encoding="utf8").read()


def stmt(text, name):
    m = re.search(r"^(?:def|theorem) " + re.escape(name) + r" :(.*?):=", text, re.S | re.M)
    assert m, name
    return m.group(1)


def start_call(n, run):
    """The start call `segBoxL(2) 128 w cneg m r` of run B / EL / EH (or pairSegQL(2) for D0)."""
    if n in (2, 3):
        s = stmt(SLICE23, "c4L%d%s_eq" % (n, {"B": "B_X0", "EL": "EL_X0", "EH": "EH_X0",
                                                 "D0": "D0_Z0"}[run]))
        call = s.split("=")[0].strip()
    else:
        f = {"B": "Box", "EL": "EpLo", "EH": "EpHi", "D0": "Pair0Z"}[run]
        t = src("C4L%d%s" % (n, f))
        m = re.search(r"^def c4L%d%s_%s : (?:AF2|KQ2) := (.*)$" % (n, run, "Z0" if run == "D0" else "X0"),
                      t, re.M)
        assert m, (n, run)
        call = m.group(1).strip()
    m = re.match(r"(segBoxL2?|pairSegQL2?) 128 (\(-?\d+\)|-?\d+) (true|false) (\d+) (\d+)$", call)
    assert m, call
    return call, m.group(1), int(m.group(2).strip("()")), m.group(3), int(m.group(4)), int(m.group(5))


def leg_data(n):
    box, p0 = src("C4L%dBox" % n), src("C4L%dPair0" % n)
    bcall, kind_fn, w1, cneg, m, r = start_call(n, "B")
    lcall, _, _, lneg, ml, rl = start_call(n, "EL")
    hcall, _, _, hneg, mh, rh = start_call(n, "EH")
    zcall = start_call(n, "D0")[0]
    assert rl == rh == 2 and lneg == hneg == cneg
    xs = SLICE23 if n in (2, 3) else box
    w2 = int(re.search(r"ACrossL\.check 128 c4L%dQB \(?(-?\d+)\)? c4L%dB_X\d+ c4L%dB_cross" % (n, n, n),
                       xs).group(1))
    chk = stmt(p0, "c4L%dD0_check" % n)
    k = re.search(r"⟨false, (\d+), (\d+)⟩ ⟨false, 0, (\d+)⟩", chk)
    assert k.group(1) == k.group(2) and int(k.group(3)) == r
    wd = stmt(p0, "c4L%dD0_winData" % n)
    lhs, rhs = wd.split(") =\n")[0], wd.split(") =\n")[1]
    o = re.search(r"(c4L%dD0_sc\.outAt 128 c4L%dQB %s %s)" % (n, n, BALL, BALL), lhs).group(1)
    balls = re.findall(BALL, rhs)
    assert len(balls) == 4
    win = stmt(SLICE23 if n in (2, 3) else p0, "c4L%dD0_win" % n)
    ints = [int(x) for x in re.findall(r"-?\d+", win.split("⟩)")[-1])]
    assert len(ints) == 8, (n, ints)
    Rln, Rhn, Rld, Rhd, mn, Mn, md, Md = ints
    return dict(bcall=bcall, kind=kind_fn, w1=w1, cneg=cneg, m=m, r=r, lcall=lcall, ml=ml,
                hcall=hcall, mh=mh, zcall=zcall, w2=w2, kk=int(k.group(1)), o=o, D1=balls[0],
                D2=balls[1], X="(%s, %s)" % (balls[2], balls[3]), mn=mn, Mn=Mn, md=md, Md=Md)


def zval_term(cneg, m):
    return "((zval %s %d : ℤ) : ℝ)" % (cneg, m)


def emit(n):
    sig, kap, kind, s_in, s_out, avoid = LEGS[n]
    d = leg_data(n)
    assert (kind == "A") == (d["kind"] == "segBoxL")
    W1 = "(%d)" % d["w1"] if d["w1"] < 0 else str(d["w1"])
    W2 = "(%d)" % d["w2"] if d["w2"] < 0 else str(d["w2"])
    if n == 1:
        lo, hi = "(%d / 10000000 : ℝ)" % A_, "(%d / 10000000 : ℝ)" % B_
        unf_prev = ""
    else:
        lo, hi = "c4L%dOlo" % (n - 1), "c4L%dOhi" % (n - 1)
        unf_prev = "c4L%dOlo, c4L%dOhi, c4L%dEL_cross, c4L%dEH_cross, " % (n - 1, n - 1, n - 1, n - 1)
    unf = "(try simp only [%szval])" % unf_prev   # leg 1: [a, b] are literals
    out = []
    w = out.append
    imports = ["Hilbert16.Ode.LegKinds", "Hilbert16.Ode.C4LegsEncl", "Hilbert16.Ode.C4Close"]
    if n in (2, 3):
        imports.append("Hilbert16.Ode.C4Slice23")
    else:
        imports += ["Hilbert16.Ode.C4Slice.C4L%d%s" % (n, f) for f in ("Box", "EpLo", "EpHi", "Pair0")]
    if n > 1:
        imports.append("Hilbert16.Ode.C4Glue.Leg%d" % (n - 1))
    w("/-\nCopyright (c) 2026 Ricky Alves. All rights reserved.\n"
      "Released under Apache 2.0 license as described in the file LICENSE.\nAuthors: Ricky Alves\n-/")
    w("\n".join("import " + i for i in imports))
    w("")
    w("/-!\n# Cycle 4, leg %d (`%s` → `%s`): the leg map from the certificates\n\n"
      "Generated by `cert/gen_c4_close.py`. Integrated in `u = σ z`, `σ = %s`,\n"
      "with the field `(yzQ.scale %s).conj σ`; start kind %s on `u%s = %d`, crossing `u₁ = %d`.\n"
      "Domain `[%s, %s]`%s.\n-/"
      % (n, s_in, s_out, sig, kap, kind, "₁" if kind == "A" else "₂", d["w1"], d["w2"],
         lo.replace("(", "").replace(" : ℝ)", ""), hi.replace("(", "").replace(" : ℝ)", ""),
         " (the bracket)" if n == 1 else " (the image of leg %d)" % (n - 1)))
    w("")
    w("open Set\n\nnamespace H16Num\n\nset_option linter.style.longLine false\n"
      "-- the unfolding lists are shared by the generated proofs; not every entry is used in each\n"
      "set_option linter.unusedSimpArgs false\n"
      "-- `try`: for leg 1 the domain ends are literals and need no unfolding\n"
      "set_option linter.unusedTactic false\n")
    if n not in (2, 3):
        w("theorem c4L%dB_X0_eq : %s = c4L%dB_X0 := rfl" % (n, d["bcall"], n))
        w("theorem c4L%dEL_X0_eq : %s = c4L%dEL_X0 := rfl" % (n, d["lcall"], n))
        w("theorem c4L%dEH_X0_eq : %s = c4L%dEH_X0 := rfl" % (n, d["hcall"], n))
        w("theorem c4L%dD0_Z0_eq : %s = c4L%dD0_Z0 := rfl\n" % (n, d["zcall"], n))
        w("theorem c4L%dD0_time : chainTimeQ c4L%dD0 = chainTimeAff c4L%dB := by" % (n, n, n))
        w("  have h1 : sameDen 65536 (c4L%dD0.map PStepDataQ.toSD) = true := by decide +kernel" % n)
        w("  have h2 : sameDen 65536 (c4L%dB.map AStepData.toSD) = true := by decide +kernel" % n)
        w("  have h3 : sumHn (c4L%dD0.map PStepDataQ.toSD) = sumHn (c4L%dB.map AStepData.toSD) := by" % (n, n))
        w("    decide +kernel")
        w("  unfold chainTimeQ chainTimeAff")
        w("  rw [chainTime_sameDen h1, chainTime_sameDen h2, h3]\n")
        w("/-- Leg %d image interval (crossing bounds of the endpoint runs). -/" % n)
        w("noncomputable def c4L%dOlo : ℝ := (c4L%dEL_cross.Pln : ℝ) / c4L%dEL_cross.Pld" % (n, n, n))
        w("noncomputable def c4L%dOhi : ℝ := (c4L%dEH_cross.Phn : ℝ) / c4L%dEH_cross.Phd\n" % (n, n, n))
    else:
        w("/-- Window ratio check of leg %d, restated for the glue. -/" % n)
        w("theorem c4L%dB_tubeOK : tubeOK 128 (yzQB 128) 0 1 false 3\n"
          "    ((tubeBoxes c4L%dB c4L%dB_cross).map (SPerm.inv σ23).appB) = true := by\n  decide +kernel\n" % (n, n, n))
    # endpoint bounds
    memf = "mem_segBoxL" if kind == "A" else "mem_segBoxL2"
    stp = (lambda y: "(((%d : ℤ) : ℝ), %s)" % (d["w1"], y)) if kind == "A" else \
          (lambda y: "(-%s, ((%d : ℤ) : ℝ))" % (y, d["w1"]))
    for tag, run, mm, yv, part in (("lo", "EL", d["ml"], lo, 1), ("hi", "EH", d["mh"], hi, 2)):
        w("theorem c4L%d_%sB {γ' : ℝ → ℝ × ℝ} {A' τ' : ℝ}" % (n, tag))
        w("    (hγ' : IsIntegralCurveOn γ' (aut ((yzQ.scale %s).conj %s).field) (Icc 0 A'))" % (kap, sig))
        w("    (h0 : γ' 0 = %s) (hτ' : τ' ∈ Icc 0 A') (hw : (γ' τ').1 = ((%d : ℤ) : ℝ))" % (stp(yv), d["w2"]))
        w("    (hab' : ∀ t ∈ Ico 0 τ', ((%d : ℤ) : ℝ) < (γ' t).1) :" % d["w2"])
        w("    (c4L%d%s_cross.Pln : ℝ) / c4L%d%s_cross.Pld ≤ (γ' τ').2 ∧" % (n, run, n, run))
        w("      (γ' τ').2 ≤ (c4L%d%s_cross.Phn : ℝ) / c4L%d%s_cross.Phd := by" % (n, run, n, run))
        w("  obtain ⟨δ, hδ, hX⟩ := %s (p := 128) (w := %s) (cneg := %s) (m := %d) (r := 2) (by norm_num)"
          % (memf, W1, d["cneg"], mm))
        w("    (%s := %s) (by %s; constructor <;> norm_num)" % ("v" if kind == "A" else "y", yv, unf))
        w("  exact firstHit_bound_of_run_G c4L%dQB_encl (by rw [c4L%d%s_X0_eq]; exact c4L%d%s_check)"
          % (n, n, run, n, run))
        w("    (by rw [c4L%d%s_X0_eq, c4L%d%s_lastAll]; exact c4L%d%s_crossL) c4L%d%s_above hδ hX hγ' h0 hτ' hw hab'\n"
          % (n, run, n, run, n, run, n, run))
    # the leg map
    seg = ("Icc (%s / 2 ^ 128 - (%d : ℝ) / 2 ^ 128) (%s / 2 ^ 128 + (%d : ℝ) / 2 ^ 128)"
           % (zval_term(d["cneg"], d["m"]), d["r"], zval_term(d["cneg"], d["m"]), d["r"])) if kind == "A" else \
          ("Icc (-(%s / 2 ^ 128) - (%d : ℝ) / 2 ^ 128) (-(%s / 2 ^ 128) + (%d : ℝ) / 2 ^ 128)"
           % (zval_term(d["cneg"], d["m"]), d["r"], zval_term(d["cneg"], d["m"]), d["r"]))
    if avoid == "win":
        av = "(legAvoid_of_legWinOK c4L%dQB_encl hc hx c4L%dB_winOK)" % (n, n)
    elif avoid == "final":
        av = "(legAvoid_final c4L%dQB_encl hc c4L%dB_winOK hfin)" % (n, n)
    else:
        av = "(legAvoid_chain (yzQBs_encl 128 5) c4L%dQB_encl hc hx c4L%dB_winOK.1 c4L%dB_winOK.2)" % (n, n, n)
    simp_s = "simp [σ23_inv_app, sec, verticalSection]" if sig == "σ23" else \
        "simp [SPerm.inv, SPerm.app, sg, sec, secN, vsec, vsecN, verticalSection]"
    w("/-- **Leg %d** as a `LegMap` of the Yu–Zeng field: divided-difference bounds, a uniform lower" % n)
    w("bound on the return time, and the arc in the run's boxes (original coordinates). -/")
    w("theorem c4_leg%d_G : ∃ L : LegMap yuZengSystem.toFun (%s) (%s) (Icc %s %s)" % (n, s_in, s_out, lo, hi))
    w("    (Icc c4L%dOlo c4L%dOhi) (verticalSection 0 '' yzWindow)," % (n, n))
    w("    DDOn L.P (((%d : ℤ) : ℝ) / ((%d : ℕ) : ℝ)) (((%d : ℤ) : ℝ) / ((%d : ℕ) : ℝ)) %s %s ∧"
      % (d["mn"], d["md"], d["Mn"], d["Md"], lo, hi))
    w("    (∀ y ∈ Icc %s %s, (chainTimeAff c4L%dB + c4L%dB_cross.t1 128) / %s ≤ L.τ y) ∧" % (lo, hi, n, n, kap))
    w("    (∀ y ∈ Icc %s %s, ∀ t ∈ Icc 0 (L.τ y)," % (lo, hi))
    w("      ∃ e ∈ (tubeBoxes c4L%dB c4L%dB_cross).map (SPerm.inv %s).appB, Mem2 128 e (L.orbit y t)) := by"
      % (n, n, sig))
    w("  have hc : checkChainAff 128 c4L%dQB (%s) c4L%dB = true := by" % (n, d["bcall"], n))
    w("    rw [c4L%dB_X0_eq]; exact c4L%dB_check" % (n, n))
    w("  have hx : ACrossL.check 128 c4L%dQB %s (chainLastAff (%s) c4L%dB) c4L%dB_cross = true := by"
      % (n, W2, d["bcall"], n, n))
    w("    rw [c4L%dB_X0_eq, c4L%dB_lastAll]; exact c4L%dB_crossL" % (n, n, n))
    if avoid == "final":
        w("  have hfin : ∀ u : ℝ × ℝ, ((%d : ℤ) : ℝ) < u.1 →" % d["w2"])
        w("      (SPerm.inv %s).app u ∉ verticalSection 0 '' yzWindow := by" % sig)
        w("    rintro u hu ⟨y, -, hy⟩")
        w("    have h1 := congrArg Prod.fst hy")
        w("    simp [SPerm.inv, SPerm.app, sg, verticalSection] at h1")
        w("    push_cast at hu; linarith")
    w("  have hsub : Icc %s %s ⊆ %s :=" % (lo, hi, seg))
    w("    Icc_subset_Icc (by %s; norm_num) (by %s; norm_num)" % (unf, unf))
    w("  exact legMap_%s (κ := %s) (by norm_num) c4L%dQB_encl (r := %d) (by norm_num) hc hx c4L%dB_above"
      % (kind, kap, n, d["r"], n))
    w("    %s (kk := %d) (by norm_num)" % (av, d["kk"]))
    w("    (by rw [c4L%dD0_Z0_eq]; exact c4L%dD0_check)" % (n, n))
    w("    (by rw [c4L%dD0_Z0_eq, c4L%dD0_lastAll]; exact c4L%dD0_crossStepChk.1)" % (n, n, n))
    w("    (o := %s)" % d["o"])
    w("    (by rw [c4L%dD0_Z0_eq, c4L%dD0_lastAll]; rfl)" % (n, n))
    w("    (D1 := %s) (D2 := %s) (X := %s)" % (d["D1"], d["D2"], d["X"]))
    w("    c4L%dD0_winData c4L%dD0_win c4L%dD0_time ⟨rfl, rfl⟩ hsub" % (n, n, n))
    w("    (by %s; norm_num)" % unf)
    w("    (fun _ _ _ hγ' h0 hτ' hw hab' => (c4L%d_loB hγ' h0 hτ' hw hab').1)" % n)
    w("    (fun _ _ _ hγ' h0 hτ' hw hab' => (c4L%d_hiB hγ' h0 hτ' hw hab').2)" % n)
    w("    (by norm_num) (fun s => by %s) (fun s => by %s)" % (simp_s, simp_s))
    w("\nend H16Num")
    os.makedirs(OUT, exist_ok=True)
    with open(os.path.join(OUT, "Leg%d.lean" % n), "w", encoding="utf8") as f:
        f.write("\n".join(out) + "\n")
    return d


if __name__ == "__main__":
    for n in range(1, 10):
        d = emit(n)
        print("leg %d: kind %s, w %d -> %d, r %d, slope [%d/%d, %d/%d]"
              % (n, LEGS[n][2], d["w1"], d["w2"], d["r"], d["mn"], d["md"], d["Mn"], d["Md"]))
