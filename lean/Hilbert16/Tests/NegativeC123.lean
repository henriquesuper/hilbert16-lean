/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.YuZengC1Tube
import Hilbert16.Ode.YuZengC2Tube
import Hilbert16.Ode.YuZengC3Tube
import Hilbert16.Ode.AffLeg
import Hilbert16.Ode.C4Slice23

/-!
# Negative tests: deliberately wrong certificates are rejected (cycles 1–3, generic checkers)

Each test breaks, on purpose, exactly the property its checker certifies, and shows that the
checker returns `false` (checked by the kernel, `decide +kernel`) or that the soundness hypothesis
is refutable. Each one comes with its positive control, the unmodified certificate, which passes.
Cycles 1–3 do not use `legWinOK` or `aboveLevelB` (they use `OffW` and the crossing step), so the
controls for 8–9 are the existing cycle-4 slice checks (legs 2–3), only referenced here. Not
imported by the root; built by the M8 reference build (`SET=all`) and by `lake build
Hilbert16.Tests.NegativeC123`. Negative tests for cycle 4 follow its closure.

| # | what is broken | checker | expected |
|---|---|---|---|
| 1 | a-priori box `E` of the first chain step, radius ÷ 1024 | `checkChainAff` | false |
| 2 | output box `X₁` of the first chain step, radius ÷ 1024 | `checkChainAff` | false |
| 3 | coefficient ball misses the real `a₄` (4.8, not 4.9) | `QF.Encl`, `checkChainAff` | false |
| 4 | crossing step with zero time step (`hn = 0`, resp. `hd = 0`) | `ACross.check` | false |
| 5 | crossing value bounds that exclude the true value | `ACross.check` | false |
| 6 | rotation sign flipped (cycles 1, 2, 3) | `tubeOK` | false |
| 7 | wrong rotation centre (`(0, 1)` for cycle 1, both senses) | `tubeOK` | false |
| 8 | boxes that touch the window `{0} × (0, 1)` | `legWinOK` | false |
| 9 | chain boxes that cross the level | `aboveLevelB` | false |
| 10 | overlapping brackets (distinctness argument) | order hypothesis `b₁ < a₂` | refutable |
-/

open Set

namespace H16Num

namespace NegTest

/-- The cycle-1 start segment. -/
def seg1 : AF2 :=
  segBox 1175165154161460983570764206765611518 340282366920938463463374607431771

/-- Shrink the radius of the first ball of the a-priori box `E`. -/
def shrinkE (s : AStepData) : AStepData :=
  { s with E := (⟨s.E.1.s, s.E.1.m, s.E.1.r / 1024⟩, s.E.2) }

/-- Shrink the radius of the centre ball of the first output form `X₁`. -/
def shrinkX1 (s : AStepData) : AStepData :=
  { s with X₁ := ((⟨s.X₁.1.1.s, s.X₁.1.1.m, s.X₁.1.1.r / 1024⟩, s.X₁.1.2), s.X₁.2) }

/-- `yzQB` with `a₄ = 4.8` instead of `4.9`. -/
def badQB : QF B := { yzQB 128 with a₄ := B.ofRat 128 48 10 }

/-! #### 1–3: affine chain steps -/

theorem pos_chain_step : checkChainAff 128 (yzQB 128) seg1 (yuZengC1B0_c0.take 1) = true := by
  decide +kernel

theorem neg_chain_small_E :
    checkChainAff 128 (yzQB 128) seg1 ((yuZengC1B0_c0.take 1).map shrinkE) = false := by
  decide +kernel

theorem neg_chain_small_X1 :
    checkChainAff 128 (yzQB 128) seg1 ((yuZengC1B0_c0.take 1).map shrinkX1) = false := by
  decide +kernel

theorem pos_coeff_box : QF.Encl 128 (yzQB 128) yzQ := yzQB_encl 128

theorem neg_coeff_box : ¬ QF.Encl 128 badQB yzQ := by
  rintro ⟨-, -, -, h4, -⟩
  have e : B.ofRat 128 48 10 = ⟨false, 1633355361220504624624198115672487414988, 1⟩ := by
    decide +kernel
  simp only [badQB, e, yzQ, B.Mem, val, zval] at h4
  rw [abs_le] at h4
  norm_num at h4

theorem neg_chain_wrong_coeff : checkChainAff 128 badQB seg1 (yuZengC1B0_c0.take 1) = false := by
  decide +kernel

/-! #### 4–5: the crossing step -/

theorem pos_cross : yuZengC1B0_cross.check 128 (yzQB 128) yuZengC1B0_X5 = true :=
  yuZengC1B0_crossChk

theorem neg_cross_zero_hn :
    ({ yuZengC1B0_cross with step := { yuZengC1B0_cross.step with hn := 0 } } : ACross).check 128
      (yzQB 128) yuZengC1B0_X5 = false := by
  decide +kernel

theorem neg_cross_zero_hd :
    ({ yuZengC1B0_cross with step := { yuZengC1B0_cross.step with hd := 0 } } : ACross).check 128
      (yzQB 128) yuZengC1B0_X5 = false := by
  decide +kernel

theorem neg_cross_bounds :
    ({ yuZengC1B0_cross with Pln := yuZengC1B0_cross.Phn, Pld := yuZengC1B0_cross.Phd } :
      ACross).check 128 (yzQB 128) yuZengC1B0_X5 = false := by
  decide +kernel

/-! #### 6–7: the tube (angular sign) -/

theorem pos_tube_c1 :
    tubeOK 128 (yzQB 128) 0 0 true 2 (tubeBoxes yuZengC1B0 yuZengC1B0_cross) = true :=
  yuZengC1B0_tubeOK

theorem neg_tube_sign_c1 :
    tubeOK 128 (yzQB 128) 0 0 false 2 (tubeBoxes yuZengC1B0 yuZengC1B0_cross) = false := by
  decide +kernel

theorem neg_tube_sign_c2 :
    tubeOK 128 (yzQB 128) 0 0 false 2 (tubeBoxes yuZengC2B0 yuZengC2B0_cross) = false := by
  decide +kernel

theorem neg_tube_sign_c3 :
    tubeOK 128 (yzQB 128) 0 0 false 2 (tubeBoxes yuZengC3B0 yuZengC3B0_cross) = false := by
  decide +kernel

theorem neg_tube_centre_ccw :
    tubeOK 128 (yzQB 128) 0 1 true 2 (tubeBoxes yuZengC1B0 yuZengC1B0_cross) = false := by
  decide +kernel

theorem neg_tube_centre_cw :
    tubeOK 128 (yzQB 128) 0 1 false 2 (tubeBoxes yuZengC1B0 yuZengC1B0_cross) = false := by
  decide +kernel

/-! #### 8–9: window avoidance and the first-hit check -/

/-- Positive controls for 8–9 (cycle-4 slice, leg 2). -/
theorem pos_window_leg2 : legWinOK 128 σ23 (tubeBoxes c4L2B c4L2B_cross) = true := c4L2B_winOK

theorem pos_above_leg2 : aboveLevelB 128 (-10) c4L2B = true := c4L2B_above

/-- The cycle-1 run starts on the window and crosses it again at the end: box-wise avoidance must
fail (in cycles 1–3 that is handled by `OffW` and the crossing step instead). -/
theorem neg_window_boxes :
    legWinOK 128 ⟨false, false, false⟩ (tubeBoxes yuZengC1B0 yuZengC1B0_cross) = false := by
  decide +kernel

theorem neg_window_chain :
    legWinOK 128 ⟨false, false, false⟩ (yuZengC1B0.map AStepData.E) = false := by
  decide +kernel

/-- The cycle-1 chain goes around the origin, so its boxes are not all to the right of `x = 0`. -/
theorem neg_above_level : aboveLevelB 128 0 yuZengC1B0 = false := by
  decide +kernel

/-! #### 10: overlapping brackets -/

/-- Positive control: the four brackets of `YuZengCertificate'` are strictly ordered. -/
theorem pos_brackets_ordered :
    (34545 / 10000000 : ℝ) < 58762 / 10000000 ∧ (58782 / 10000000 : ℝ) < 30561 / 1000000 ∧
      (30581 / 1000000 : ℝ) < 444261 / 10000000 := by
  norm_num

/-- Two overlapping brackets: the order hypothesis `b₁ < a₂` of the reduction is false. -/
theorem neg_brackets_overlap : ¬ ((34545 / 10000000 : ℝ) < 34535 / 10000000) := by norm_num

/-- With overlapping brackets the crossing points need not differ: a common point exists, so the
distinctness argument (`y₁ ≠ y₂`) cannot be made. -/
theorem neg_brackets_common_point :
    ∃ y ∈ Ioo (34525 / 10000000 : ℝ) (34545 / 10000000), y ∈ Ioo (34535 / 10000000 : ℝ)
      (34555 / 10000000) :=
  ⟨34540 / 10000000, by norm_num, by norm_num⟩

end NegTest

end H16Num
