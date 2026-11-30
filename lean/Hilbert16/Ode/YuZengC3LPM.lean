/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.YuZengC3Bracket
import Hilbert16.Ode.YuZengCycle3

/-!
# Cycle 3: a local Poincaré map on the whole bracket (milestone M4)

* `yzC3_localPoincareMap`: there **is** a `LocalPoincareMap` of the Yu–Zeng field to the window
  `{0} × (0, 1)` on `[0.030561, 0.030581]`, with `τ ≥ 5.9` everywhere.
* `yzC3_τ_lb`: **every** such map satisfies the `τ_lb` field of `BracketCert`.
* `yzC3_partialBracketCert`: a map Φ with the `lt`, `sign` and `τ_lb` fields of `BracketCert`.
  Missing for a full `BracketCert`: `divDiff` (Phase 5) and `tube` (Phase 7).
-/

open Set

namespace H16Num

theorem yzC3_localPoincareMap :
    ∃ Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (30561 / 1000000) (30581 / 1000000), ∀ y ∈ Icc (30561 / 1000000 : ℝ) (30581 / 1000000),
        (59 / 10 : ℝ) ≤ Φ.τ y :=
  exists_localPoincareMap_of_returns
    (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) yuZengC3_returns

theorem yzC3_τ_lb (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (30561 / 1000000) (30581 / 1000000)) :
    ∃ c > (0 : ℝ), ∀ y ∈ Icc (30561 / 1000000 : ℝ) (30581 / 1000000), c ≤ Φ.τ y :=
  ⟨59 / 10, by norm_num, τ_lb_of_returns yuZengSystem_locallyLipschitz
    (injOn_verticalSection 0 yzWindow) Φ yuZengC3_returns⟩

/-- **Cycle 3, three of the five `BracketCert` fields, for a genuine local Poincaré map.** -/
theorem yzC3_partialBracketCert :
    ∃ Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (30561 / 1000000) (30581 / 1000000),
      (30561 / 1000000 : ℝ) < 30581 / 1000000 ∧
      (Φ.P (30561 / 1000000) - 30561 / 1000000) * (Φ.P (30581 / 1000000) - 30581 / 1000000) < 0 ∧
      ∃ c > (0 : ℝ), ∀ y ∈ Icc (30561 / 1000000 : ℝ) (30581 / 1000000), c ≤ Φ.τ y := by
  obtain ⟨Φ, -⟩ := yzC3_localPoincareMap
  exact ⟨Φ, by norm_num, yzC3_sign Φ, yzC3_τ_lb Φ⟩

end H16Num
