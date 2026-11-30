/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.AngularTube
import Hilbert16.Ode.YuZengC1Tube
import Hilbert16.Ode.YuZengC2Tube
import Hilbert16.Ode.YuZengC3Tube

/-!
# The `tube` field of `BracketCert` for cycles 1–3 (milestone M7)

This file joins the two halves of the angular route:

* `Hilbert16.Ode.AngularTube` (`Angular.tube_of_arc_subset_U₀`): if the arc of a fixed point lies
  in `U₀ = {0 < W₀} \ K₀`, the whole conclusion of `BracketCert.tube` holds at that point;
* `Hilbert16.Ode.YuZengC{1,2,3}Tube` (`yzC{k}_arcW`): along the arc `wc yzQ 0 0 > 0`, and the arc
  meets `x = 0` only outside `Icc 0 a ∪ Ici b` (kernel-checked on the step boxes).

The bridge is `W₀ yuZengSystem.toFun = wc yzQ 0 0` (`W₀_yuZeng_eq_wc`, via `yzQ_field`).

## Main results (no `sorry`)

* `W₀_yuZeng_eq_wc`, `arc_subset_U₀_of_arcW`.
* `yzC1_tube`, `yzC2_tube`, `yzC3_tube`: the `tube` field, for **every** local Poincaré map of the
  Yu–Zeng field on the bracket of cycle 1, 2, 3.
-/

open Set

namespace H16Num

/-- The angular cross product of `AngularTube` is the one checked on the boxes. -/
theorem W₀_yuZeng_eq_wc (q : ℝ × ℝ) : Angular.W₀ yuZengSystem.toFun q = wc yzQ 0 0 q := by
  simp [Angular.W₀, wc, yzQ_field]

/-- The conclusion of `yzC{k}_arcW` says exactly that the arc lies in `U₀`. -/
theorem arc_subset_U₀_of_arcW {a b : ℝ}
    {Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow a b} {y : ℝ}
    (h : ∀ t ∈ Icc 0 (Φ.τ y), 0 < wc yzQ 0 0 (Φ.orbit y t) ∧
      ((Φ.orbit y t).1 = 0 → (Φ.orbit y t).2 ∉ Icc 0 a ∪ Ici b)) :
    Φ.orbit y '' Icc 0 (Φ.τ y) ⊆ Angular.U₀ yuZengSystem.toFun a b := by
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨hw, hx⟩ := h t ht
  refine ⟨?_, fun hK => ?_⟩
  · change 0 < Angular.W₀ yuZengSystem.toFun (Φ.orbit y t)
    rw [W₀_yuZeng_eq_wc]
    exact hw
  · simp only [Angular.K₀, mem_prod, mem_singleton_iff] at hK
    exact hx hK.1 hK.2

/-- **`tube` for cycle 1**, for every local Poincaré map on the bracket. -/
theorem yzC1_tube (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (34525 / 10000000) (34545 / 10000000)) :
    ∀ y ∈ Ioo (34525 / 10000000 : ℝ) (34545 / 10000000 : ℝ), Φ.P y = y →
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Φ.orbit y '' Icc 0 (Φ.τ y) ⊆ U ∧
        (∀ w ∈ yzWindow, verticalSection 0 w ∈ U →
          w ∈ Ioo (34525 / 10000000 : ℝ) (34545 / 10000000 : ℝ)) ∧
        ∀ γ' : ℝ → ℝ × ℝ, IsIntegralCurve γ' (aut yuZengSystem.toFun) → ∀ T' : ℝ, 0 < T' →
          γ' T' = γ' 0 → range γ' ⊆ U → ∃ s : ℝ, ∃ w ∈ yzWindow, γ' s = verticalSection 0 w :=
  fun y hy hfix => Angular.tube_of_arc_subset_U₀ _ _ (by norm_num)
    (arc_subset_U₀_of_arcW (yzC1_arcW Φ y hy hfix))

/-- **`tube` for cycle 2**, for every local Poincaré map on the bracket. -/
theorem yzC2_tube (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (58762 / 10000000) (58782 / 10000000)) :
    ∀ y ∈ Ioo (58762 / 10000000 : ℝ) (58782 / 10000000 : ℝ), Φ.P y = y →
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Φ.orbit y '' Icc 0 (Φ.τ y) ⊆ U ∧
        (∀ w ∈ yzWindow, verticalSection 0 w ∈ U →
          w ∈ Ioo (58762 / 10000000 : ℝ) (58782 / 10000000 : ℝ)) ∧
        ∀ γ' : ℝ → ℝ × ℝ, IsIntegralCurve γ' (aut yuZengSystem.toFun) → ∀ T' : ℝ, 0 < T' →
          γ' T' = γ' 0 → range γ' ⊆ U → ∃ s : ℝ, ∃ w ∈ yzWindow, γ' s = verticalSection 0 w :=
  fun y hy hfix => Angular.tube_of_arc_subset_U₀ _ _ (by norm_num)
    (arc_subset_U₀_of_arcW (yzC2_arcW Φ y hy hfix))

/-- **`tube` for cycle 3**, for every local Poincaré map on the bracket. -/
theorem yzC3_tube (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (30561 / 1000000) (30581 / 1000000)) :
    ∀ y ∈ Ioo (30561 / 1000000 : ℝ) (30581 / 1000000 : ℝ), Φ.P y = y →
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Φ.orbit y '' Icc 0 (Φ.τ y) ⊆ U ∧
        (∀ w ∈ yzWindow, verticalSection 0 w ∈ U →
          w ∈ Ioo (30561 / 1000000 : ℝ) (30581 / 1000000 : ℝ)) ∧
        ∀ γ' : ℝ → ℝ × ℝ, IsIntegralCurve γ' (aut yuZengSystem.toFun) → ∀ T' : ℝ, 0 < T' →
          γ' T' = γ' 0 → range γ' ⊆ U → ∃ s : ℝ, ∃ w ∈ yzWindow, γ' s = verticalSection 0 w :=
  fun y hy hfix => Angular.tube_of_arc_subset_U₀ _ _ (by norm_num)
    (arc_subset_U₀_of_arcW (yzC3_arcW Φ y hy hfix))

end H16Num
