# Cycle 4 vertical slice: legs 2 and 3 (S1 → S2 → S3), plus leg 4 (to the top) for cost

Status: Tue Nov 24 2026, ~04:55 PST. Generator: `cert/gen_m6_c4.py emit LEG` (untrusted, stdlib only,
deterministic). Every Lean file below is **PROVISIONAL**: it lives in `lean/Hilbert16/Ode/C4Slice/`, is NOT
imported by `Hilbert16.lean`, and uses provisional names (table below). Nothing pushed.

## 0. Provisional names (rename here, in one place)

| provisional name (in emitted files / this note) | meaning | intended owner / final file |
|---|---|---|
| `c4L{n}QB : QF B` | κ⁻¹ • (Yu–Zeng field conjugated by the leg's signed permutation), as `B.ofRat 128 n d` | Mac: to be justified by `QF.Encl 128 c4L{n}QB ((yzQ.conj σₙ).scale κₙ)` |
| `QF.conj` / `QF.conj_field` / `IsIntegralCurveOn.conj` | signed-permutation conjugation of a QF + curve transfer | Mac, `Ode/QFConj.lean` |
| `QF.scale` / `IsIntegralCurveOn.unscale` / `yzQB_scale_encl` | constant time scaling κ | Mac, `Ode/TimeScale.lean` |
| `ACrossL.check p QB w X d` / `ACrossL.check_sound` | level crossing u1 = w (ACross with x ↦ u1 − w) | Mac, `Ode/CrossLevel.lean` |
| `segBoxL` / `mem_segBoxL` / `pairSegQL` | start segment on a level line of u1 (C0 and pair) | Mac, `Ode/SegLine.lean` |
| `avoidWinB` / `avoidWin_sound` | step box misses W = {0}×(0,1) in ORIGINAL coordinates | Mac, `Ode/AvoidWin.lean` |
| `winGenB` / `window_divDiff_gen` | general window lemma (F1 < 0, c4_measure.md §4.3) | Mac, `Ode/WindowGen.lean` |
| `yz_leg_divDiffQ` | pair-leg theorem → `DDOn (leg P) m M lo hi` | Mac, `Ode/Pair2Leg.lean` |
| `yz_leg_return` | C0 leg theorem → `LegMap` data | Mac, `Ode/AffLeg.lean` |
| `LegMap`, `LegMap.comp`, `DDOn.comp`, `DDOn.mapsTo_Icc`, `DDOn.mapsTo_Icc_anti` | composition | Mac, `Ode/LegMap.lean` |
| `sec Sk` | σ for section k (S1: s ↦ (s, 1); S2: (s, 10); S3: (s, 50); S4: (0, s)) | Mac, LegMap |
| module prefix `Hilbert16.Ode.C4Slice.C4L{n}*`, theorem prefixes `c4L{n}B_`, `c4L{n}EL_`, `c4L{n}EH_`, `c4L{n}D0_` | generated names | the generator (Linux machine), rename freely |

## 1. What was generated

Per leg n ∈ {2, 3, 4}: `cert/m6_c4_leg{n}.jsonl` (all data, exact integers) and Lean files:

| file | content | builds today? |
|---|---|---|
| `C4L{n}QB.lean` | `c4L{n}QB` (10 × `B.ofRat 128 n d`) | yes |
| `C4L{n}Box.lean` | whole-input C0 run, one step per theorem (`checkChainAff 128 c4L{n}QB …`), `_check`, `_lastAll`; crossing: leg 4 (w = 0) `c4L4B_crossChk` with the EXISTING `ACross.check`; legs 2, 3 (w = −10, −50) `c4L{n}B_crossLvl` = `ACross.check` written out with `x ↦ u1 − w` (exactly what `ACrossL.check` should unfold to) | yes |
| `C4L{n}EpLo/EpHi.lean` | point runs from the rational endpoints of I_{n−1} (same shape as Box) → I_n | yes |
| `C4L{n}Pair0Z.lean` | order-2 pair run data (`PStepDataQ`, one step per chunk), provisional start `c4L{n}D0_Z0` | yes |
| `C4L{n}Pair0K{g}.lean` | `checkChainQ 128 c4L{n}QB K Rho …` + `chainLastQ`, 10 steps per file | yes (leg 4: canaries only) |
| `C4L{n}Pair0.lean` | chain composition, pair crossing step check (`PStepQ.check` + `dxE` < 0), **`_winData`**: kernel-pinned D1, D2 (hulls of divided-difference forms of u1, u2 on Tb = [c−r, c+r]) and B (`posBQ` box), and `_slope` = (mn, Mn)/10²⁴ | yes |
| `C4L{n}Leg.lean` | the intended leg theorem statement (comment block) + proof sketch | imports only; real statement needs provisional lemmas |

Sizes: leg 2 11 files 257 KB (jsonl 135 KB); leg 3 14 files 452 KB (jsonl 236 KB); leg 4 24 files 1.15 MB (jsonl 595 KB).
JSONL record kinds: `header` (perm, κ, w, P, N, tol, HD, Qrat, QB, input interval + source), `box_start/step/cross`,
`ep_start/step/cross` (ep = 0, 1), `pair_step`, `pair_cross` (Z0, K, Rho, c, r, D1, D2, B, F1, F2, R, m, M, mn, Mn),
`image`, `summary`. Each step has N, hn, hd = 2¹⁶, A, E, X1/Z1, remainder radius, `avoid_u` (the existing
avoidB in u-coordinates) and `avoid_orig` (the AvoidWin clause in original coordinates). Balls are [sign, m, r] at 2⁻¹²⁸.

Determinism: two runs of `emit 2/3/4` give identical sha256 (jsonl: leg2 `1ba85e55…`, leg3 `c96292d9…`, leg4
`74bc89cb…`) and identical Lean files.

## 2. Results (untrusted until the provisional lemmas exist)

Conventions: legs 2–4 in u-coordinates; legs 2, 3: u = (−y, x), s1 = −1, s2 = +1, target u1 = w (−10, −50),
F1 = −ẏ/κ < 0 at the crossing, start section = a level of u1 (u1 = −1, −10). Leg 4: u = (−x, y), target u1 = 0.
Slopes are with respect to the original other coordinate (x on S1–S3, y on S4).

| leg | κ | steps box / ep lo / ep hi / pair (incl. crossing) | input I_{n−1} | image I_n | slope [m, M] | τ lower bound (F-time) |
|---|---|---|---|---|---|---|
| 2 | 256 | 38 / 38 / 38 / 38 | [−0.975838, −0.975772] | [−4.3794165, −4.3792216] | [2.90134, 2.99321] | 0.0507106 |
| 3 | 2048 | 67 / 67 / 67 / 67 | = I_2 (exact, checked) | [−12.4421817, −12.4415080] | [3.44832, 3.46734] | 0.0092383 |
| 4 | 8192 | 171 / 172 / 172 / 171 | = I_3 (exact, checked) | [170.372444, 170.393384] | −[31.0831, 31.0778] | 0.0036663 |

* Composition 2 → 3: I_2 from leg 2 is exactly leg 3's input (asserted); same for 3 → 4. **Slope of P₃∘P₂ ∈
  [10.0048, 10.3785]** (float table: 2.947 × 3.458 = 10.19). With leg 4: −[322.6, 310.9].
* No assertion failures. Every step passes the existing u-coordinate avoidB (so `checkChainAff` is true) and an
  AvoidWin clause in original coordinates (leg 2: E.y ≥ 1 or E.x < 0; legs 3, 4: E.y ≥ 1). On legs 2, 3,
  u2 = x < 0 on every E box.
* WindowGen R = F2/F1 on B: leg 2 [0.29487, 0.29617], leg 3 [0.14154, 0.14198]. F1 < 0 on B for all three legs.
* Max remainder radius: leg 2 8.3e-21, leg 3 3.0e-24, leg 4 8.1e-33.

## 3. Lean build timings (Linux machine, `lake env lean` per module, local lakefile with allowNonModules = true)

Built with existing checkers only, 3 in parallel. Max RSS includes ≈ 2.5 GB of Mathlib import. Log:
`cert/c4_slice_build.log`. Script: `cert/run_c4_slice.sh` (timer: `cert/timerss.py`).

| module | κ | content | wall | max RSS |
|---|---|---|---|---|
| C4L{2,3,4}QB | — | coefficients | 1.4–2.4 s | 2.5 GB |
| C4L2Box | 256 | 37 steps + level crossing | 21.1 s | 2.75 GB |
| C4L2EpLo / EpHi | 256 | 37 steps + crossing | 21.4 / 31.6 s | 2.7 GB |
| C4L3Box / EpLo / EpHi | 2048 | 66 steps + crossing | 48.9 / 50.7 / 46.9 s | 2.95 GB |
| C4L4Box | 8192 | 170 steps + ACross | 110.7 s | 3.4 GB |
| C4L2Pair0K0–K2 | 256 | 10 pair steps each | 95.7–95.8 s | 3.5 GB |
| C4L2Pair0K3 | 256 | 7 pair steps | 68.3 s | 3.5 GB |
| C4L3Pair0K0–K5 | 2048 | 10 pair steps each | 95.1–102.8 s | 3.65 GB |
| C4L3Pair0K6 | 2048 | 6 pair steps | 64.4 s | 3.6 GB |
| C4L4Pair0K16 (canary, last steps before the top) | 8192 | 10 pair steps | 105.1 s | 3.66 GB |
| C4L4Pair0K8 (canary, mid climb) | 8192 | 10 pair steps | 107.2 s (first try 380 s killed: host stall, see cycle-3 notes) | 3.65 GB |
| C4L{2,3}Pair0 | — | composition + crossing step + winData | 21.0 s | 3.45 GB |

Per step: **pair ≈ 9.5–10 s/step on the Linux machine** (cycle 3: ≈ 11–13 s), C0 ≈ 0.55–0.75 s/step. κ = 8192 costs
the same as κ = 256 within noise. Full cycle 4 at these rates (746 pair + ~2 100 C0 steps): ≈ 2.1 CPU-h of pair
checks + ≈ 0.4 CPU-h C0 on the Linux machine. On the Mac, scaling by 68/95: ≈ 1.8 CPU-h, ≈ 20–25 min at JOBS = 5.

## 4. Lean statements the slice theorem needs (provisional names)

```lean
-- QFConj.lean: signed permutation M (swap flag + two signs), exact on balls
def QF.conj (sw : Bool) (e₁ e₂ : ℤˣ) (Q : QF ℝ) : QF ℝ         -- coefficients of u ↦ M (Q.field (M⁻¹ u))
theorem QF.conj_field (Q) (u) : (Q.conj sw e₁ e₂).field u = SP sw e₁ e₂ (Q.field ((SP sw e₁ e₂).symm u))
theorem IsIntegralCurveOn.conj (h : IsIntegralCurveOn γ (aut Q.field) s) :
    IsIntegralCurveOn (SP sw e₁ e₂ ∘ γ) (aut (Q.conj sw e₁ e₂).field) s
-- legs 2, 3: SP (x, y) = (−y, x)  (u1 = −y, u2 = x);  leg 4: SP (x, y) = (−x, y)

-- TimeScale.lean (c4_design.md §2)
theorem IsIntegralCurveOn.unscale (hκ : 0 < κ) (h : IsIntegralCurveOn γ (aut (Q.scale κ).field) (Icc 0 T)) :
    IsIntegralCurveOn (γ ∘ (· * κ)) (aut Q.field) (Icc 0 (T / κ))
theorem c4L2QB_encl : QF.Encl 128 c4L2QB ((yzQ.conj true (-1) 1).scale 256)    -- one per leg; B.ofRat lemmas + norm_num

-- CrossLevel.lean: copy of ACross.check / check_sound with x ↦ x − w  (w a dyadic ball, exact)
def ACrossL.check (p : ℕ) (QB : QF B) (W : B) (X₀ : AF2) (d : ACross) : Bool   -- = the conjunction in c4L{n}B_crossLvl
theorem ACrossL.check_sound (hQ : QF.Encl p QB Q) (hW : B.Mem p W w) (hW0 : W.r = 0) … :
    ∃ t ∈ Icc (d.t1 p) (d.t2 p), (γ t).1 = w ∧ (γ t).2 ∈ Icc (Pln/Pld) (Phn/Phd) ∧ ∀ s ∈ Ico 0 t, w < (γ s).1

-- SegLine.lean
def segBoxL (v : B) (m r : ℕ) (neg : Bool) : AF2      -- u1 = v constant, u2 = ±(m + r δ)/2^p
lemma mem_segBoxL …;  def pairSegQL …                   -- c4L{n}B_X0 / c4L{n}D0_Z0 are literal instances

-- AvoidWin.lean (original coordinates; for legs in u-coordinates map E back by SP⁻¹, exact)
def avoidWinB (E : B × B) (F : B) (X₀ X₁ : B × B) : Bool  -- existing avoidB clauses ∨ nonneg (E.2 − 1)
theorem avoidWin_sound : avoidWinB … = true → ∀ t ∈ Ioc 0 h, γ t ∉ ({0} ×ˢ Ioo 0 1)

-- WindowGen.lean (c4_measure.md §4.3; one version, F1 < 0)
theorem window_divDiff_gen {Q : QF ℝ} {w t₁ t₂ sa sb τa τb : ℝ} {γa γb : ℝ → ℝ × ℝ} {Bx : Set (ℝ × ℝ)}
    (hab : sa < sb) (ha : IsIntegralCurveOn γa (aut Q.field) (Icc 0 t₂)) (hb : … γb …)
    (hτa : τa ∈ Icc t₁ t₂) (hτb : τb ∈ Icc t₁ t₂) (hha : (γa τa).1 = w) (hhb : (γb τb).1 = w)
    (hB : ∀ t ∈ Icc t₁ t₂, γa t ∈ Bx)                          -- only γa is needed on [τa, τb]
    (hF1 : ∀ q ∈ Bx, (Q.field q).1 < 0)
    (hR : ∀ q ∈ Bx, ∀ q' ∈ Bx, (Q.field q).2 / (Q.field q').1 ∈ Icc Rl Rh)
    (hD1 : ((γb τb).1 - (γa τb).1) / (sb - sa) ∈ Icc d1l d1h)
    (hD2 : ((γb τb).2 - (γa τb).2) / (sb - sa) ∈ Icc d2l d2h) :
    ((γb τb).2 - (γa τa).2) / (sb - sa) ∈ Icc (d2l - max (max (Rl*d1l) (Rl*d1h)) (max (Rh*d1l) (Rh*d1h)))
                                               (d2h - min (min (Rl*d1l) (Rl*d1h)) (min (Rh*d1l) (Rh*d1h)))
-- proof: MVT on u1, u2 along γa between τa and τb (two ξ's, hence R over pairs q, q').
-- winGenB: Bool that recomputes F1, F2 by `jets` on B = c4L{n}D0_winData.2.2 and the interval arithmetic above.

-- Pair2Leg.lean: copy of yz_seg_divDiffQ with SegLine start, CrossLevel, WindowGen
theorem yz_leg_divDiffQ … : DDOn Pleg (mn / 10^24) (Mn / 10^24) lo hi

-- AffLeg.lean / LegMap.lean (c4_design.md §3.2)
theorem yz_leg_return … : LegMap yuZengSystem.toFun (sec S1) (sec S2) (Icc lo₁ hi₁) (Icc lo₂ hi₂) W
theorem DDOn.comp (hQ : DDOn Q m₁ M₁ a b) (hm₁ : 0 < m₁) (hmaps : MapsTo Q (Icc a b) (Icc c d))
    (hP : DDOn P m₂ M₂ c d) (hm₂ : 0 < m₂) : DDOn (P ∘ Q) (m₂ * m₁) (M₂ * M₁) a b
theorem DDOn.mapsTo_Icc (h : DDOn P m M lo hi) (hm : 0 < m) (hlo : c ≤ P lo) (hhi : P hi ≤ d) :
    MapsTo P (Icc lo hi) (Icc c d)
theorem DDOn.mapsTo_Icc_anti (h : DDOn P m M lo hi) (hM : M < 0) (hlo : P lo ≤ d) (hhi : c ≤ P hi) :
    MapsTo P (Icc lo hi) (Icc c d)                      -- leg 4 (before the S4 orientation flip)
```

Slice theorem target (legs 2, 3):
`∃ L : LegMap yuZengSystem.toFun (sec S1) (sec S3) I₁ I₃ W, DDOn L.P (m₃ m₂) (M₃ M₂) lo₁ hi₁`, with
m₃m₂ = 2.90134 × 3.44832, M₃M₂ = 2.99321 × 3.46734 (exact values: `c4L2D0_slope`, `c4L3D0_slope`).

## 5. Open questions for the Mac

1. **Box avoidance.** The existing `checkChainAff` bundles the u-coordinate `avoidB`. It is true on every slice
   step, but proves avoidance of {u1 = 0, u2 > 0}, which is not W. Should AffLeg use `checkChainAff` plus a
   separate per-step `avoidWinB` theorem (the generator emits one `decide` per step, cheap), or a new
   `checkChainAffW` that replaces avoidB? Either way, the step checks already built stay valid.
2. **WindowGen hypotheses.** Is hR over pairs (q, q') ∈ B² fine (two mean-value points)? This is what the
   generator computes (hull(F2)/hull(F1)). Should hD1/hD2 come from `PStepQ.outAt` at time τb ∈ Tb (as pinned
   by `_winData`)?
3. **Encoding of W in `ACrossL`.** Currently W = ⟨true, 10·2¹²⁸, 0⟩ literal (exact). OK, or pass w as (ℤ, level)?
4. **Start forms.** `c4L{n}B_X0` and `c4L{n}D0_Z0` are literals. Please fix the `segBoxL` / `pairSegQL` signature,
   and I will emit those calls instead.
5. Leg 4 crossing uses the existing `ACross.check` (w = 0 after conjugation). Does Pair2Leg for leg 4 still
   want WindowGen (b₂ ≠ 0 after the swap), or `window_divDiff` in conjugated coordinates?
6. Leg 4's I_4 width (2.1e-2) is the widest input of the chain (leg 5). Leg 5 already measured 1 segment.

## 6. Reproduce

```
cd cert && python3 gen_m6_c4.py emit 2 && python3 gen_m6_c4.py emit 3 && python3 gen_m6_c4.py emit 4
./run_c4_slice.sh C4L2QB C4L2Box C4L2EpLo C4L2EpHi C4L2Pair0Z C4L2Pair0K0 … C4L2Pair0   # same for 3
```
`emit` needs `cert/m6_c4_c0.json` (from `gen_m6_c4.py c0`) for the leg-2 input; leg n+1 checks its input
against the `image` record of `m6_c4_leg{n}.jsonl`.
