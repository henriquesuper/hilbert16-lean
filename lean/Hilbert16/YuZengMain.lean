/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.YuZengTarget

/-!
# The final statements, in three levels (milestone M8)

From the corrected certificate `YuZengCertificate'` (four `BracketCert`s on ordered brackets of the
window `{0} × (0, 1)` of the Yu–Zeng field):

1. `yuZeng_four_distinct_limitCycles_of_cert`: the Yu–Zeng field has four limit cycles with
   pairwise distinct images;
2. `yuZeng_numLimitCycles_ge_four_of_cert`: `4 ≤ yuZengSystem.numLimitCycles`;
3. `four_le_hilbertNumber_two_of_cert`: `4 ≤ HilbertNumber 2`.

The unconditional versions (`yuZeng_four_distinct_limitCycles`, `yuZeng_numLimitCycles_ge_four`,
`four_le_hilbertNumber_two`) are these, applied to the proved certificate once cycle 4 is closed.
(The old name `hilbertNumber_two_ge_four` belongs to an earlier route through Shi's system, not in
this release.)
-/

open Set

/-- **Level 1.** Four limit cycles of the Yu–Zeng field with pairwise distinct images. Each one
meets the window in exactly one point, inside its own bracket; the brackets are disjoint. -/
theorem yuZeng_four_distinct_limitCycles_of_cert (h : YuZengCertificate') :
    ∃ γ : Fin 4 → ℝ → ℝ × ℝ, ∃ T : Fin 4 → ℝ,
      (∀ i, yuZengSystem.IsLimitCycle (γ i) (T i)) ∧
      Pairwise (fun i j => range (γ i) ≠ range (γ j)) := by
  obtain ⟨⟨Φ₁, D₁⟩, ⟨Φ₂, D₂⟩, ⟨Φ₃, D₃⟩, ⟨Φ₄, D₄⟩⟩ := h
  have hf := yuZengSystem_locallyLipschitz
  have hinj := injOn_verticalSection 0 yzWindow
  obtain ⟨y₁, hy₁, Γ₁, T₁, hc₁, hi₁⟩ := D₁.exists_limitCycle hf hinj
  obtain ⟨y₂, hy₂, Γ₂, T₂, hc₂, hi₂⟩ := D₂.exists_limitCycle hf hinj
  obtain ⟨y₃, hy₃, Γ₃, T₃, hc₃, hi₃⟩ := D₃.exists_limitCycle hf hinj
  obtain ⟨y₄, hy₄, Γ₄, T₄, hc₄, hi₄⟩ := D₄.exists_limitCycle hf hinj
  have j₁ : y₁ ∈ yzWindow := Φ₁.subset (Ioo_subset_Icc_self hy₁)
  have j₂ : y₂ ∈ yzWindow := Φ₂.subset (Ioo_subset_Icc_self hy₂)
  have j₃ : y₃ ∈ yzWindow := Φ₃.subset (Ioo_subset_Icc_self hy₃)
  have j₄ : y₄ ∈ yzWindow := Φ₄.subset (Ioo_subset_Icc_self hy₄)
  have dist : ∀ {Γ Γ' : ℝ → ℝ × ℝ} {y y' : ℝ}, y ∈ yzWindow → y' ∈ yzWindow → y ≠ y' →
      range Γ ∩ verticalSection 0 '' yzWindow = {verticalSection 0 y} →
      range Γ' ∩ verticalSection 0 '' yzWindow = {verticalSection 0 y'} →
      range Γ ≠ range Γ' := by
    intro Γ Γ' y y' hy hy' hne hi hi' hEq
    rw [hEq, hi'] at hi
    exact hne (hinj hy hy' (Set.singleton_eq_singleton_iff.mp hi).symm)
  have d12 := dist j₁ j₂ (by intro e; linarith [hy₁.2, hy₂.1]) hi₁ hi₂
  have d13 := dist j₁ j₃ (by intro e; linarith [hy₁.2, hy₃.1]) hi₁ hi₃
  have d14 := dist j₁ j₄ (by intro e; linarith [hy₁.2, hy₄.1]) hi₁ hi₄
  have d23 := dist j₂ j₃ (by intro e; linarith [hy₂.2, hy₃.1]) hi₂ hi₃
  have d24 := dist j₂ j₄ (by intro e; linarith [hy₂.2, hy₄.1]) hi₂ hi₄
  have d34 := dist j₃ j₄ (by intro e; linarith [hy₃.2, hy₄.1]) hi₃ hi₄
  refine ⟨![Γ₁, Γ₂, Γ₃, Γ₄], ![T₁, T₂, T₃, T₄], ?_, ?_⟩
  · intro i
    fin_cases i
    exacts [hc₁, hc₂, hc₃, hc₄]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | simpa using d12 | simpa using d13 | simpa using d14 | simpa using d23
        | simpa using d24 | simpa using d34 | simpa using d12.symm | simpa using d13.symm
        | simpa using d14.symm | simpa using d23.symm | simpa using d24.symm | simpa using d34.symm

/-- **Level 2.** At least four limit cycles of the Yu–Zeng field. -/
theorem yuZeng_numLimitCycles_ge_four_of_cert (h : YuZengCertificate') :
    4 ≤ yuZengSystem.numLimitCycles := by
  obtain ⟨γ, T, hlim, hdist⟩ := yuZeng_four_distinct_limitCycles_of_cert h
  exact_mod_cast PlanarPolyVectorField.k_le_numLimitCycles γ T hlim hdist

/-- **Level 3.** `4 ≤ H(2)`. -/
theorem four_le_hilbertNumber_two_of_cert (h : YuZengCertificate') : 4 ≤ HilbertNumber 2 :=
  le_trans (yuZeng_numLimitCycles_ge_four_of_cert h)
    (PlanarPolyVectorField.le_HilbertNumber yuZengSystem_degree_le_two)
