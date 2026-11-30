/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.YuZengC1Left
import Hilbert16.Ode.YuZengC1Right
import Hilbert16.Ode.YuZengC2Left
import Hilbert16.Ode.YuZengC2Right

/-!
# Cycles 1 and 2: both bracket endpoints certified (milestone M4)

For **every** local Poincaré map Φ on the cycle-1 bracket `[0.0034525, 0.0034545]` and on the
cycle-2 bracket `[0.0058762, 0.0058782]`, the `sign` field of `BracketCert` holds.
-/

open Set

namespace H16Num

theorem yzC1_sign
    (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (34525 / 10000000) (34545 / 10000000)) :
    (Φ.P (34525 / 10000000) - 34525 / 10000000) * (Φ.P (34545 / 10000000) - 34545 / 10000000) < 0 := by
  obtain ⟨-, hL⟩ := yzC1L_endpoint Φ ⟨le_rfl, by norm_num⟩
  obtain ⟨-, hR⟩ := yzC1R_endpoint Φ ⟨by norm_num, le_rfl⟩
  apply mul_neg_of_neg_of_pos
  · linarith [hL.2]
  · linarith [hR.1]

theorem yzC2_sign
    (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (58762 / 10000000) (58782 / 10000000)) :
    (Φ.P (58762 / 10000000) - 58762 / 10000000) * (Φ.P (58782 / 10000000) - 58782 / 10000000) < 0 := by
  obtain ⟨-, hL⟩ := yzC2L_endpoint Φ ⟨le_rfl, by norm_num⟩
  obtain ⟨-, hR⟩ := yzC2R_endpoint Φ ⟨by norm_num, le_rfl⟩
  apply mul_neg_of_pos_of_neg
  · linarith [hL.1]
  · linarith [hR.2]

/-- Endpoint displacements with explicit margins. -/
theorem yzC12_displacements
    (Φ₁ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (34525 / 10000000) (34545 / 10000000))
    (Φ₂ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (58762 / 10000000) (58782 / 10000000)) :
    Φ₁.P (34525 / 10000000) - 34525 / 10000000 < -(96 / 10 ^ 15) ∧
    (73 / 10 ^ 15 : ℝ) < Φ₁.P (34545 / 10000000) - 34545 / 10000000 ∧
    (265 / 10 ^ 15 : ℝ) < Φ₂.P (58762 / 10000000) - 58762 / 10000000 ∧
    Φ₂.P (58782 / 10000000) - 58782 / 10000000 < -(265 / 10 ^ 15) := by
  obtain ⟨-, h1⟩ := yzC1L_endpoint Φ₁ ⟨le_rfl, by norm_num⟩
  obtain ⟨-, h2⟩ := yzC1R_endpoint Φ₁ ⟨by norm_num, le_rfl⟩
  obtain ⟨-, h3⟩ := yzC2L_endpoint Φ₂ ⟨le_rfl, by norm_num⟩
  obtain ⟨-, h4⟩ := yzC2R_endpoint Φ₂ ⟨by norm_num, le_rfl⟩
  exact ⟨by linarith [h1.2], by linarith [h2.1], by linarith [h3.1], by linarith [h4.2]⟩

end H16Num
