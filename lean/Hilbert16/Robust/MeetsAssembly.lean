import Hilbert16.Robust.MeetsCertified

/-! # Assembly and counting for the four certified meeting-isolated cycles -/

open Set MeetsImpliesContains

namespace MeetsAssembly

private theorem section_fst_ne_zero {y : ℝ} (hy : y ∈ yzWindow) :
    (yuZengSystem.toFun (0, y)).1 ≠ 0 := by
  change y ∈ Ioo (0 : ℝ) 1 at hy
  change ((shiFamily yzδ yzε yzLam).toFun (0, y)).1 ≠ 0
  rw [shiFamily_on_section]
  exact mul_ne_zero hy.1.ne' (sub_ne_zero.mpr hy.2.ne)

private theorem brackets_disjoint (i j : Fin 4) (hij : i ≠ j) {y : ℝ}
    (hi : y ∈ Ioo (yzBracketLo i) (yzBracketHi i))
    (hj : y ∈ Ioo (yzBracketLo j) (yzBracketHi j)) : False := by
  fin_cases i <;> fin_cases j <;>
    simp [yzBracketLo, yzBracketHi] at hij hi hj <;>
    linarith [hi.1, hi.2, hj.1, hj.2]

/-- The existing bracket certificates give the four meeting-isolated cycles. -/
theorem yuZengFourMeetsCycles_of_cert (h : YuZengCertificate') : YuZengFourMeetsCycles := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h
  have hbr (i : Fin 4) :
      ∃ Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
        (yzBracketLo i) (yzBracketHi i), BracketCert Φ := by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  have hcycles (i : Fin 4) :
      ∃ y ∈ Ioo (yzBracketLo i) (yzBracketHi i), ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ),
        IsLimitCycleMeets yuZengSystem γ T ∧
        range γ ∩ (verticalSection 0 '' yzWindow) = {verticalSection 0 y} := by
    obtain ⟨Φ, D⟩ := hbr i
    exact D.exists_meets_cycle yuZengSystem_locallyLipschitz
      (fun _ hp ↦ section_fst_ne_zero (Φ.subset hp))
  choose y hy γ T hγ hsec using hcycles
  refine ⟨γ, T, y, hγ, ?_, fun i ↦ ⟨hy i, hsec i⟩⟩
  intro i j hij heq
  have hs : ({verticalSection 0 (y i)} : Set (ℝ × ℝ)) = {verticalSection 0 (y j)} := by
    rw [← hsec i, ← hsec j, heq]
  have hy' : y i = y j := congrArg Prod.snd (Set.singleton_injective hs)
  exact brackets_disjoint i j hij (hy i) (hy' ▸ hy j)

/-- Four distinct meeting-isolated orbit images give a lower bound on the count. -/
theorem four_le_numMeetsLimitCycles_of_target (h : YuZengFourMeetsCycles) :
    4 ≤ yuZengSystem.numMeetsLimitCycles := by
  obtain ⟨γ, T, _, hcycle, hdist, _⟩ := h
  let C : Fin 4 → Set (ℝ × ℝ) := fun i ↦ range (γ i)
  have hinj : Function.Injective C := fun _ _ heq ↦ by
    by_contra hne
    exact hdist hne heq
  have hsub : range C ⊆ yuZengSystem.meetsLimitCycleSet := by
    rintro _ ⟨i, rfl⟩
    exact ⟨γ i, T i, hcycle i, rfl⟩
  have hcard : (range C).encard = 4 := by
    simpa [ENat.card_eq_coe_fintype_card, Fintype.card_fin] using hinj.encard_range
  exact hcard ▸ Set.encard_mono hsub

end MeetsAssembly

#print axioms MeetsAssembly.yuZengFourMeetsCycles_of_cert
#print axioms MeetsAssembly.four_le_numMeetsLimitCycles_of_target
