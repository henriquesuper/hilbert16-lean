/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.C4Glue.Leg9
import Hilbert16.Ode.C4Close

/-!
# Cycle 4: a complete bracket certificate (milestone M6)

The nine legs `c4_leg{n}_G` (`Ode/C4Glue/Leg{n}.lean`), from the window `{0} × [a, b]`,
`[a, b] = [444261, 444281] / 10⁷`, through the sections `y = 1, 10, 50`, `x = 0` (below the
origin), `y = 50, 10` (on the left), `x = 4, 1`, back to the window, are put together by
`c4_bracketCert_of_legs`:

* the return lands in `(a, b)` (the image of leg 9);
* the product of the slope bounds is `< 1` and every lower slope bound is `> 0`;
* the return time is bounded below by the time of the first leg;
* the tube: every box of the nine runs, taken back to original coordinates, passes `tubeOK`
  for the centre `(0, 1)` (fuel 3), so the orbit stays in `U₁`.
-/

open Set

namespace H16Num

/-- `tubeOK` is a conjunction over the boxes. -/
theorem tubeOK_append {p : ℕ} {QB : QF B} {cx cy : ℤ} {pos : Bool} {fuel : ℕ}
    (l₁ l₂ : List (B × B)) :
    tubeOK p QB cx cy pos fuel (l₁ ++ l₂) =
      (tubeOK p QB cx cy pos fuel l₁ && tubeOK p QB cx cy pos fuel l₂) := by
  simp [tubeOK, List.all_append]

/-- The first leg takes positive time. -/
theorem c4L1B_time_pos : 0 < chainTimeAff c4L1B := by
  have h2 : sameDen 65536 (c4L1B.map AStepData.toSD) = true := by decide +kernel
  have h3 : 0 < sumHn (c4L1B.map AStepData.toSD) := by decide +kernel
  unfold chainTimeAff
  rw [chainTime_sameDen h2]
  exact div_pos (by exact_mod_cast h3) (by norm_num)

/-- **Cycle 4: a complete bracket certificate.** -/
theorem yzC4_bracketCert :
    ∃ Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (444261 / 10000000) (444281 / 10000000), BracketCert Φ := by
  obtain ⟨L₁, d₁, τ₁, a₁⟩ := c4_leg1_G
  obtain ⟨L₂, d₂, -, a₂⟩ := c4_leg2_G
  obtain ⟨L₃, d₃, -, a₃⟩ := c4_leg3_G
  obtain ⟨L₄, d₄, -, a₄⟩ := c4_leg4_G
  obtain ⟨L₅, d₅, -, a₅⟩ := c4_leg5_G
  obtain ⟨L₆, d₆, -, a₆⟩ := c4_leg6_G
  obtain ⟨L₇, d₇, -, a₇⟩ := c4_leg7_G
  obtain ⟨L₈, d₈, -, a₈⟩ := c4_leg8_G
  obtain ⟨L₉, d₉, -, a₉⟩ := c4_leg9_G
  have t₁ : tubeOK 128 (yzQB 128) 0 1 false 3
      ((tubeBoxes c4L1B c4L1B_cross).map (SPerm.inv σ23).appB) = true := c4L1B_tubeOK
  have t₄ : tubeOK 128 (yzQB 128) 0 1 false 3
      ((tubeBoxes c4L4B c4L4B_cross).map (SPerm.inv ⟨false, true, true⟩).appB) = true :=
    c4L4B_tubeOK
  have hok : tubeOK 128 (yzQB 128) 0 1 false 3
      ((tubeBoxes c4L1B c4L1B_cross).map (SPerm.inv σ23).appB ++
        (tubeBoxes c4L2B c4L2B_cross).map (SPerm.inv σ23).appB ++
        (tubeBoxes c4L3B c4L3B_cross).map (SPerm.inv σ23).appB ++
        (tubeBoxes c4L4B c4L4B_cross).map (SPerm.inv ⟨false, true, true⟩).appB ++
        (tubeBoxes c4L5B c4L5B_cross).map (SPerm.inv ⟨true, false, true⟩).appB ++
        (tubeBoxes c4L6B c4L6B_cross).map (SPerm.inv ⟨true, false, true⟩).appB ++
        (tubeBoxes c4L7B c4L7B_cross).map (SPerm.inv ⟨false, false, false⟩).appB ++
        (tubeBoxes c4L8B c4L8B_cross).map (SPerm.inv ⟨false, false, false⟩).appB ++
        (tubeBoxes c4L9B c4L9B_cross).map (SPerm.inv ⟨false, false, false⟩).appB) = true := by
    simp only [tubeOK_append, t₁, c4L2B_tubeOK, c4L3B_tubeOK, t₄, c4L5B_tubeOK, c4L6B_tubeOK,
      c4L7B_tubeOK, c4L8B_tubeOK, c4L9B_tubeOK, Bool.and_self]
  exact c4_bracketCert_of_legs (by norm_num) (by norm_num) (by norm_num)
    L₁ L₂ L₃ L₄ L₅ L₆ L₇ L₈ L₉
    (by simp only [c4L4Ohi, c4L4EH_cross]; norm_num)
    (by simp only [c4L9Olo, c4L9EL_cross]; norm_num)
    (by simp only [c4L9Ohi, c4L9EH_cross]; norm_num)
    d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (div_pos (add_pos_of_pos_of_nonneg c4L1B_time_pos (by unfold ACross.t1; positivity))
      (by norm_num))
    τ₁ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ hok

end H16Num
