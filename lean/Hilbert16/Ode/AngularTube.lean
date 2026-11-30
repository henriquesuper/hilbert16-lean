/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.Angular
import Hilbert16.YuZengTarget

/-!
# The angular tube sets `U₀`, `U₁` and the `hhit` clause of `BracketCert.tube` (M7)

The exact tube sets of `notes/m7_angular_eval.md` (Round 2, Point 1, on a private branch),
for a planar field `f = (F, G)`, the section `σ = verticalSection 0` (`σ w = (0, w)`), the
window `J = (0, 1)` and a bracket `[a, b]`:

* cycles 1–3: centre `(0,0)`, ray direction `(0,1)`, counter-clockwise (`sgn = 1`),
  `W₀ (x, y) = x * G − y * F`, `K₀ = {0} ×ˢ (Icc 0 a ∪ Ici b)`, `U₀ = {0 < W₀} \ K₀`;
* cycle 4: centre `(0,1)`, ray direction `(0,−1)`, clockwise (`sgn = -1`),
  `W₁ (x, y) = x * G − (y − 1) * F`, `K₁ = {0} ×ˢ (Iic a ∪ Icc b 1)`, `U₁ = {W₁ < 0} \ K₁`.

`K₀` (resp. `K₁`) is the whole closed ray from the centre outside the open piece `(a, b)` of
the window, centre included. So the only ray points left in `U` are `σ w` with
`w ∈ (a, b)`.

## Main results (no `sorry`)

* `pos_cross_iff_W₀`, `pos_cross_iff_W₁`: `sgn * cross (p − c) (f p) > 0` is `0 < W₀ p`
  (resp. `W₁ p < 0`).
* `isClosed_K₀`, `isClosed_K₁`, `isOpen_U₀`, `isOpen_U₁` (for continuous `f`).
* `mem_Ioo_of_section_mem_U₀`, `mem_Ioo_of_section_mem_U₁`: the window clause of `tube`.
* `hhit_U₀` (`b ≤ 1`), `hhit_U₁` (`0 ≤ a`): the `hhit` clause, via
  `Angular.hhit_of_angular`.
* `tube_of_arc_subset_U₀`, `tube_of_arc_subset_U₁`: for a `LocalPoincareMap` of the
  Yu–Zeng field on the window `yzWindow`, the whole conclusion of `BracketCert.tube` at a
  point `y` follows from `arc ⊆ U`. The inclusion `arc ⊆ U` is the remaining
  certificate-side obligation (sign of `W` on the step boxes plus the window checks).
-/

open Set Function

namespace Angular

variable (f : ℝ × ℝ → ℝ × ℝ) (a b : ℝ)

/-! ### Angular cross products about the two centres -/

/-- `W₀ (x, y) = x * G(x, y) − y * F(x, y)`: angular cross product about `(0, 0)`. -/
def W₀ (p : ℝ × ℝ) : ℝ := p.1 * (f p).2 - p.2 * (f p).1

/-- `W₁ (x, y) = x * G(x, y) − (y − 1) * F(x, y)`: angular cross product about `(0, 1)`. -/
def W₁ (p : ℝ × ℝ) : ℝ := p.1 * (f p).2 - (p.2 - 1) * (f p).1

theorem cross_sub_zero_eq_W₀ (p : ℝ × ℝ) : cross (p - (0, 0)) (f p) = W₀ f p := by
  simp [cross, W₀]

theorem cross_sub_zero_one_eq_W₁ (p : ℝ × ℝ) : cross (p - (0, 1)) (f p) = W₁ f p := by
  simp [cross, W₁]

/-- Cycles 1–3 (`sgn = 1`, centre `(0,0)`): the angular condition is `0 < W₀`. -/
theorem pos_cross_iff_W₀ (p : ℝ × ℝ) : 0 < 1 * cross (p - (0, 0)) (f p) ↔ 0 < W₀ f p := by
  rw [one_mul, cross_sub_zero_eq_W₀]

/-- Cycle 4 (`sgn = -1`, centre `(0,1)`): the angular condition is `W₁ < 0`. -/
theorem pos_cross_iff_W₁ (p : ℝ × ℝ) : 0 < -1 * cross (p - (0, 1)) (f p) ↔ W₁ f p < 0 := by
  rw [cross_sub_zero_one_eq_W₁, neg_one_mul, neg_pos]

theorem continuous_W₀ (hf : Continuous f) : Continuous (W₀ f) := by
  unfold W₀; fun_prop

theorem continuous_W₁ (hf : Continuous f) : Continuous (W₁ f) := by
  unfold W₁; fun_prop

/-! ### The removed rays and the tube sets -/

/-- Cycles 1–3: the closed upward ray from `(0,0)` outside the window piece `(a, b)`. -/
def K₀ : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ (Icc 0 a ∪ Ici b)

/-- Cycle 4: the closed downward ray from `(0,1)` outside the window piece `(a, b)`. -/
def K₁ : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ (Iic a ∪ Icc b 1)

/-- Tube set for cycles 1–3. -/
def U₀ : Set (ℝ × ℝ) := {p | 0 < W₀ f p} \ K₀ a b

/-- Tube set for cycle 4. -/
def U₁ : Set (ℝ × ℝ) := {p | W₁ f p < 0} \ K₁ a b

theorem isClosed_K₀ : IsClosed (K₀ a b) :=
  isClosed_singleton.prod (isClosed_Icc.union isClosed_Ici)

theorem isClosed_K₁ : IsClosed (K₁ a b) :=
  isClosed_singleton.prod (isClosed_Iic.union isClosed_Icc)

theorem isOpen_U₀ (hf : Continuous f) : IsOpen (U₀ f a b) :=
  (isOpen_lt continuous_const (continuous_W₀ f hf)).sdiff (isClosed_K₀ a b)

theorem isOpen_U₁ (hf : Continuous f) : IsOpen (U₁ f a b) :=
  (isOpen_lt (continuous_W₁ f hf) continuous_const).sdiff (isClosed_K₁ a b)

theorem mem_K₀_iff (x y : ℝ) : (x, y) ∈ K₀ a b ↔ x = 0 ∧ (y ∈ Icc 0 a ∨ b ≤ y) := by
  simp only [K₀, mem_prod, mem_singleton_iff, mem_union, mem_Ici]

theorem mem_K₁_iff (x y : ℝ) : (x, y) ∈ K₁ a b ↔ x = 0 ∧ (y ≤ a ∨ y ∈ Icc b 1) := by
  simp only [K₁, mem_prod, mem_singleton_iff, mem_union, mem_Iic]

/-! ### The window clause of `tube` -/

/-- Cycles 1–3: `U₀` meets the window `{0} × (0, 1)` only in `{0} × (a, b)`. -/
theorem mem_Ioo_of_section_mem_U₀ :
    ∀ w ∈ Ioo (0 : ℝ) 1, verticalSection 0 w ∈ U₀ f a b → w ∈ Ioo a b := by
  intro w hw hU
  have hK : ¬ (0 = (0 : ℝ) ∧ (w ∈ Icc 0 a ∨ b ≤ w)) := (mem_K₀_iff a b 0 w).not.mp hU.2
  simp only [true_and, mem_Icc, not_or, not_and, not_le] at hK
  exact ⟨hK.1 hw.1.le, hK.2⟩

/-- Cycle 4: `U₁` meets the window `{0} × (0, 1)` only in `{0} × (a, b)`. -/
theorem mem_Ioo_of_section_mem_U₁ :
    ∀ w ∈ Ioo (0 : ℝ) 1, verticalSection 0 w ∈ U₁ f a b → w ∈ Ioo a b := by
  intro w hw hU
  have hK : ¬ (0 = (0 : ℝ) ∧ (w ≤ a ∨ w ∈ Icc b 1)) := (mem_K₁_iff a b 0 w).not.mp hU.2
  simp only [true_and, mem_Icc, not_or, not_and, not_le] at hK
  exact ⟨hK.1, by by_contra h; exact absurd hw.2.le (not_le.mpr (hK.2 (not_lt.mp h)))⟩

/-! ### The `hhit` clause of `tube` -/

/-- Cycles 1–3: every periodic integral curve lying in `U₀` meets the window. -/
theorem hhit_U₀ (hb : b ≤ 1) :
    ∀ γ' : ℝ → ℝ × ℝ, IsIntegralCurve γ' (aut f) → ∀ T' : ℝ, 0 < T' → γ' T' = γ' 0 →
      range γ' ⊆ U₀ f a b → ∃ s : ℝ, ∃ w ∈ Ioo (0 : ℝ) 1, γ' s = verticalSection 0 w := by
  refine hhit_of_angular (0, 0) (0, 1) (by simp) 1
    (fun p hp => (pos_cross_iff_W₀ f p).2 hp.1) ?_
  intro ρ hρ hU
  have hpt : ((0, 0) : ℝ × ℝ) + ρ • ((0, 1) : ℝ × ℝ) = (0, ρ) := by simp
  rw [hpt] at hU ⊢
  have hK : ¬ (0 = (0 : ℝ) ∧ (ρ ∈ Icc 0 a ∨ b ≤ ρ)) := (mem_K₀_iff a b 0 ρ).not.mp hU.2
  simp only [true_and, mem_Icc, not_or, not_and, not_le] at hK
  exact ⟨ρ, ⟨hρ, lt_of_lt_of_le hK.2 hb⟩, rfl⟩

/-- Cycle 4: every periodic integral curve lying in `U₁` meets the window. -/
theorem hhit_U₁ (ha : 0 ≤ a) :
    ∀ γ' : ℝ → ℝ × ℝ, IsIntegralCurve γ' (aut f) → ∀ T' : ℝ, 0 < T' → γ' T' = γ' 0 →
      range γ' ⊆ U₁ f a b → ∃ s : ℝ, ∃ w ∈ Ioo (0 : ℝ) 1, γ' s = verticalSection 0 w := by
  refine hhit_of_angular (0, 1) (0, -1) (by simp) (-1)
    (fun p hp => (pos_cross_iff_W₁ f p).2 hp.1) ?_
  intro ρ hρ hU
  have hpt : ((0, 1) : ℝ × ℝ) + ρ • ((0, -1) : ℝ × ℝ) = (0, 1 - ρ) := by
    simp [sub_eq_add_neg]
  rw [hpt] at hU ⊢
  have hK : ¬ (0 = (0 : ℝ) ∧ (1 - ρ ≤ a ∨ 1 - ρ ∈ Icc b 1)) :=
    (mem_K₁_iff a b 0 (1 - ρ)).not.mp hU.2
  simp only [true_and, mem_Icc, not_or, not_le] at hK
  exact ⟨1 - ρ, ⟨lt_of_le_of_lt ha hK.1, by linarith⟩, rfl⟩

/-! ### The whole `tube` conclusion from `arc ⊆ U` (Yu–Zeng, window `yzWindow`) -/

/-- Cycles 1–3: if the arc of `y` lies in `U₀`, the conclusion of `BracketCert.tube` holds
at `y`. -/
theorem tube_of_arc_subset_U₀ {Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0)
      yzWindow a b} (hb : b ≤ 1) {y : ℝ}
    (harc : Φ.orbit y '' Icc 0 (Φ.τ y) ⊆ U₀ yuZengSystem.toFun a b) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Φ.orbit y '' Icc 0 (Φ.τ y) ⊆ U ∧
      (∀ w ∈ yzWindow, verticalSection 0 w ∈ U → w ∈ Ioo a b) ∧
      ∀ γ' : ℝ → ℝ × ℝ, IsIntegralCurve γ' (aut yuZengSystem.toFun) → ∀ T' : ℝ, 0 < T' →
        γ' T' = γ' 0 → range γ' ⊆ U → ∃ s : ℝ, ∃ w ∈ yzWindow, γ' s = verticalSection 0 w :=
  ⟨U₀ yuZengSystem.toFun a b, isOpen_U₀ _ a b yuZengSystem_locallyLipschitz.continuous, harc,
    mem_Ioo_of_section_mem_U₀ _ a b, hhit_U₀ _ a b hb⟩

/-- Cycle 4: if the arc of `y` lies in `U₁`, the conclusion of `BracketCert.tube` holds
at `y`. -/
theorem tube_of_arc_subset_U₁ {Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0)
      yzWindow a b} (ha : 0 ≤ a) {y : ℝ}
    (harc : Φ.orbit y '' Icc 0 (Φ.τ y) ⊆ U₁ yuZengSystem.toFun a b) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Φ.orbit y '' Icc 0 (Φ.τ y) ⊆ U ∧
      (∀ w ∈ yzWindow, verticalSection 0 w ∈ U → w ∈ Ioo a b) ∧
      ∀ γ' : ℝ → ℝ × ℝ, IsIntegralCurve γ' (aut yuZengSystem.toFun) → ∀ T' : ℝ, 0 < T' →
        γ' T' = γ' 0 → range γ' ⊆ U → ∃ s : ℝ, ∃ w ∈ yzWindow, γ' s = verticalSection 0 w :=
  ⟨U₁ yuZengSystem.toFun a b, isOpen_U₁ _ a b yuZengSystem_locallyLipschitz.continuous, harc,
    mem_Ioo_of_section_mem_U₁ _ a b, hhit_U₁ _ a b ha⟩

end Angular
