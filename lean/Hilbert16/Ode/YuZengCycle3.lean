/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.YuZengC3Left
import Hilbert16.Ode.YuZengC3Right

/-!
# Cycle 3: both bracket endpoints certified (milestone M3)

The cycle-3 bracket is `[a, b] = [0.030561, 0.030581]`.

* `yzC3L_return`, `yzC3R_return` (generated files): kernel-checked first returns at `a` and `b`.
* `yzC3_sign`: for **every** local Poincaré map `Φ` on this bracket,
  `(Φ.P a − a) · (Φ.P b − b) < 0` — the `sign` field of `BracketCert`.
* `yzC3_τ_endpoints`: `Φ.τ a, Φ.τ b > 6` at both endpoints (the endpoint part of `τ_lb`).
-/

open Set

namespace H16Num

/-- **The `sign` field for cycle 3.** -/
theorem yzC3_sign
    (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (30561 / 1000000) (30581 / 1000000)) :
    (Φ.P (30561 / 1000000) - 30561 / 1000000) * (Φ.P (30581 / 1000000) - 30581 / 1000000) < 0 := by
  obtain ⟨-, hL⟩ := yzC3L_endpoint Φ ⟨le_rfl, by norm_num⟩
  obtain ⟨-, hR⟩ := yzC3R_endpoint Φ ⟨by norm_num, le_rfl⟩
  apply mul_neg_of_neg_of_pos
  · linarith [hL.2]
  · linarith [hR.1]

/-- `P(a) − a < 0 < P(b) − b`, with explicit margins. -/
theorem yzC3_displacements
    (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (30561 / 1000000) (30581 / 1000000)) :
    Φ.P (30561 / 1000000) - 30561 / 1000000 < -(42 / 1000000000) ∧
    (40 / 1000000000 : ℝ) < Φ.P (30581 / 1000000) - 30581 / 1000000 := by
  obtain ⟨-, hL⟩ := yzC3L_endpoint Φ ⟨le_rfl, by norm_num⟩
  obtain ⟨-, hR⟩ := yzC3R_endpoint Φ ⟨by norm_num, le_rfl⟩
  constructor
  · linarith [hL.2]
  · linarith [hR.1]

/-- Return times at the endpoints exceed `6`. -/
theorem yzC3_τ_endpoints
    (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (30561 / 1000000) (30581 / 1000000)) :
    6 < Φ.τ (30561 / 1000000) ∧ 6 < Φ.τ (30581 / 1000000) := by
  obtain ⟨hL, -⟩ := yzC3L_endpoint Φ ⟨le_rfl, by norm_num⟩
  obtain ⟨hR, -⟩ := yzC3R_endpoint Φ ⟨by norm_num, le_rfl⟩
  exact ⟨by linarith [hL.1], by linarith [hR.1]⟩

end H16Num
