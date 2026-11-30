/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.YuZengC1Bracket
import Hilbert16.Ode.YuZengC2Bracket
import Hilbert16.Ode.YuZengCycle12

/-!
# Cycles 1 and 2: local Poincaré maps on the whole brackets (milestone M5)

Whole-bracket affine certificates (`cert/gen_m4_bracket.py`, one segment each, 25 steps)
give, for cycle 1 on `[0.0034525, 0.0034545]` and cycle 2 on `[0.0058762, 0.0058782]`:

* `yzC1_localPoincareMap`, `yzC2_localPoincareMap`: a `LocalPoincareMap` exists, `τ ≥ 6.2`;
* `yzC1_τ_lb`, `yzC2_τ_lb`: **every** such map satisfies the `τ_lb` field of `BracketCert`;
* `yzC1_partialBracketCert`, `yzC2_partialBracketCert`: the `lt`, `sign`, `τ_lb` fields.

Still missing for a full `BracketCert`: `divDiff` and `tube`.
-/

open Set

namespace H16Num

theorem yzC1_returns' : ∀ y ∈ Icc (34525 / 10000000 : ℝ) (34545 / 10000000), ∃ γ : ℝ → ℝ × ℝ,
    ∃ τ P : ℝ, ReturnAt yuZengSystem.toFun (verticalSection 0) yzWindow y γ τ P ∧ (31 / 5 : ℝ) ≤ τ :=
  fun y hy => yuZengC1_returns y ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem yzC2_returns' : ∀ y ∈ Icc (58762 / 10000000 : ℝ) (58782 / 10000000), ∃ γ : ℝ → ℝ × ℝ,
    ∃ τ P : ℝ, ReturnAt yuZengSystem.toFun (verticalSection 0) yzWindow y γ τ P ∧ (31 / 5 : ℝ) ≤ τ :=
  fun y hy => yuZengC2_returns y ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem yzC1_localPoincareMap :
    ∃ Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (34525 / 10000000) (34545 / 10000000), ∀ y ∈ Icc (34525 / 10000000 : ℝ) (34545 / 10000000),
        (31 / 5 : ℝ) ≤ Φ.τ y :=
  exists_localPoincareMap_of_returns
    (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) yzC1_returns'

theorem yzC2_localPoincareMap :
    ∃ Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (58762 / 10000000) (58782 / 10000000), ∀ y ∈ Icc (58762 / 10000000 : ℝ) (58782 / 10000000),
        (31 / 5 : ℝ) ≤ Φ.τ y :=
  exists_localPoincareMap_of_returns
    (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) yzC2_returns'

theorem yzC1_τ_lb (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (34525 / 10000000) (34545 / 10000000)) :
    ∃ c > (0 : ℝ), ∀ y ∈ Icc (34525 / 10000000 : ℝ) (34545 / 10000000), c ≤ Φ.τ y :=
  ⟨31 / 5, by norm_num, τ_lb_of_returns yuZengSystem_locallyLipschitz
    (injOn_verticalSection 0 yzWindow) Φ yzC1_returns'⟩

theorem yzC2_τ_lb (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (58762 / 10000000) (58782 / 10000000)) :
    ∃ c > (0 : ℝ), ∀ y ∈ Icc (58762 / 10000000 : ℝ) (58782 / 10000000), c ≤ Φ.τ y :=
  ⟨31 / 5, by norm_num, τ_lb_of_returns yuZengSystem_locallyLipschitz
    (injOn_verticalSection 0 yzWindow) Φ yzC2_returns'⟩

/-- **Cycle 1: the `lt`, `sign`, `τ_lb` fields of `BracketCert` for a genuine local Poincaré map.** -/
theorem yzC1_partialBracketCert :
    ∃ Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (34525 / 10000000) (34545 / 10000000),
      (34525 / 10000000 : ℝ) < 34545 / 10000000 ∧
      (Φ.P (34525 / 10000000) - 34525 / 10000000) * (Φ.P (34545 / 10000000) - 34545 / 10000000) < 0 ∧
      ∃ c > (0 : ℝ), ∀ y ∈ Icc (34525 / 10000000 : ℝ) (34545 / 10000000), c ≤ Φ.τ y := by
  obtain ⟨Φ, -⟩ := yzC1_localPoincareMap
  exact ⟨Φ, by norm_num, yzC1_sign Φ, yzC1_τ_lb Φ⟩

/-- **Cycle 2: the `lt`, `sign`, `τ_lb` fields of `BracketCert` for a genuine local Poincaré map.** -/
theorem yzC2_partialBracketCert :
    ∃ Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (58762 / 10000000) (58782 / 10000000),
      (58762 / 10000000 : ℝ) < 58782 / 10000000 ∧
      (Φ.P (58762 / 10000000) - 58762 / 10000000) * (Φ.P (58782 / 10000000) - 58782 / 10000000) < 0 ∧
      ∃ c > (0 : ℝ), ∀ y ∈ Icc (58762 / 10000000 : ℝ) (58782 / 10000000), c ≤ Φ.τ y := by
  obtain ⟨Φ, -⟩ := yzC2_localPoincareMap
  exact ⟨Φ, by norm_num, yzC2_sign Φ, yzC2_τ_lb Φ⟩

end H16Num
