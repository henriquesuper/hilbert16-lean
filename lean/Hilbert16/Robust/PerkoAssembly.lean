import Hilbert16.Robust.PerkoLimitCycles

/-! # Assembly and counting of the four Perko witnesses -/

namespace PerkoAssembly

open Set PerkoLimitCycles

/-- The orbit, section hit and witness hypotheses for one certified bracket. -/
def BracketWitness (i : Fin 4) (W : (ℝ → ℝ × ℝ) → Prop) : Prop :=
  ∃ (y : ℝ) (γ : ℝ → ℝ × ℝ) (T : ℝ),
    y ∈ Ioo (yzBracketLo i) (yzBracketHi i) ∧
    yuZengSystem.IsLimitCycle γ T ∧
    range γ ∩ (verticalSection 0 '' yzWindow) = {verticalSection 0 y} ∧
    W γ

private theorem brackets_disjoint (i j : Fin 4) (hij : i ≠ j) {y : ℝ}
    (hi : y ∈ Ioo (yzBracketLo i) (yzBracketHi i))
    (hj : y ∈ Ioo (yzBracketLo j) (yzBracketHi j)) : False := by
  fin_cases i <;> fin_cases j <;>
    simp [yzBracketLo, yzBracketHi] at hij hi hj <;>
    linarith [hi.1, hi.2, hj.1, hj.2]

/-- Assemble the certified isolated orbits and alternating backward/forward witnesses. -/
theorem yuZengFourPerkoCycles_of_brackets
    (h₀ : BracketWitness 0 (HasAlphaWitness yuZengSystem))
    (h₁ : BracketWitness 1 (HasOmegaWitness yuZengSystem))
    (h₂ : BracketWitness 2 (HasAlphaWitness yuZengSystem))
    (h₃ : BracketWitness 3 (HasOmegaWitness yuZengSystem)) :
    YuZengFourPerkoCycles := by
  obtain ⟨y₀, γ₀, T₀, hy₀, hc₀, hs₀, hw₀⟩ := h₀
  obtain ⟨y₁, γ₁, T₁, hy₁, hc₁, hs₁, hw₁⟩ := h₁
  obtain ⟨y₂, γ₂, T₂, hy₂, hc₂, hs₂, hw₂⟩ := h₂
  obtain ⟨y₃, γ₃, T₃, hy₃, hc₃, hs₃, hw₃⟩ := h₃
  let γ : Fin 4 → ℝ → ℝ × ℝ := ![γ₀, γ₁, γ₂, γ₃]
  let T : Fin 4 → ℝ := ![T₀, T₁, T₂, T₃]
  let y : Fin 4 → ℝ := ![y₀, y₁, y₂, y₃]
  have hcycle (i : Fin 4) : yuZengSystem.IsLimitCycle (γ i) (T i) := by
    fin_cases i
    · exact hc₀
    · exact hc₁
    · exact hc₂
    · exact hc₃
  have hsection (i : Fin 4) : y i ∈ Ioo (yzBracketLo i) (yzBracketHi i) ∧
      range (γ i) ∩ (verticalSection 0 '' yzWindow) = {verticalSection 0 (y i)} := by
    fin_cases i
    · exact ⟨hy₀, hs₀⟩
    · exact ⟨hy₁, hs₁⟩
    · exact ⟨hy₂, hs₂⟩
    · exact ⟨hy₃, hs₃⟩
  have hdist : Pairwise (fun i j => range (γ i) ≠ range (γ j)) := by
    intro i j hij heq
    have hs : ({verticalSection 0 (y i)} : Set (ℝ × ℝ)) = {verticalSection 0 (y j)} := by
      rw [← (hsection i).2, ← (hsection j).2, heq]
    have hy : y i = y j := congrArg Prod.snd (Set.singleton_injective hs)
    exact brackets_disjoint i j hij (hsection i).1 (hy ▸ (hsection j).1)
  exact ⟨γ, T, y, hcycle, hdist, hsection, hw₀, hw₁, hw₂, hw₃⟩

/-- The four geometrically distinct orbit images give a lower bound in Perko's sense. -/
theorem four_le_numPerkoLimitCycles_of_yuZengFourPerkoCycles
    (h : YuZengFourPerkoCycles) : 4 ≤ yuZengSystem.numPerkoLimitCycles := by
  obtain ⟨γ, T, _, hcycle, hdist, _, hw₀, hw₁, hw₂, hw₃⟩ := h
  have hw (i : Fin 4) :
      HasAlphaWitness yuZengSystem (γ i) ∨ HasOmegaWitness yuZengSystem (γ i) := by
    fin_cases i
    · exact Or.inl hw₀
    · exact Or.inr hw₁
    · exact Or.inl hw₂
    · exact Or.inr hw₃
  let C : Fin 4 → Set (ℝ × ℝ) := fun i => range (γ i)
  have hinj : Function.Injective C := fun _ _ heq => by
    by_contra hne
    exact hdist hne heq
  have hsub : range C ⊆ yuZengSystem.perkoLimitCycleSet := by
    rintro _ ⟨i, rfl⟩
    exact ⟨γ i, T i, ⟨(hcycle i).1, hw i⟩, rfl⟩
  have hcard : (range C).encard = 4 := by
    simpa [ENat.card_eq_coe_fintype_card, Fintype.card_fin] using hinj.encard_range
  exact hcard ▸ Set.encard_mono hsub

end PerkoAssembly
