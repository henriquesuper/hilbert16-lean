import Hilbert16.Basic

/-!
# Meeting a neighbourhood implies containment isolation

The stronger neighbourhood condition implies the one in `Hilbert16.Basic`.
-/

namespace MeetsImpliesContains

open Set

def IsLimitCycleMeets (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  F.IsPeriodicOrbit γ T ∧
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
      ∀ (γ' : ℝ → ℝ × ℝ) (T' : ℝ), F.IsPeriodicOrbit γ' T' →
        (range γ' ∩ U).Nonempty → range γ' = range γ

theorem isLimitCycle_of_meets {F : PlanarPolyVectorField} {γ : ℝ → ℝ × ℝ}
    {T : ℝ} (h : IsLimitCycleMeets F γ T) : F.IsLimitCycle γ T := by
  rcases h with ⟨hγ, U, hU, hsub, hisol⟩
  refine ⟨hγ, U, hU, hsub, ?_⟩
  intro γ' T' hγ' hsub'
  have hmem : γ' 0 ∈ range γ' := mem_range_self 0
  exact hisol γ' T' hγ' ⟨γ' 0, hmem, hsub' hmem⟩

#print axioms isLimitCycle_of_meets

end MeetsImpliesContains
