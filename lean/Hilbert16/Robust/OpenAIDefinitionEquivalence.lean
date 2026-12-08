import Hilbert16.Robust.PrimitivePeriodEquivalence

/-!
# Equivalence of limit-cycle definitions

The primitive-return and OpenAI definitions select the same geometric
limit cycles, and thus give the same count for every planar polynomial field.
-/

namespace OpenAIDefinitionEquivalence

abbrev Plane := ℝ × ℝ

/- Source: openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
   lean/ComparatorChallenges/QuinticLienard.lean.
   The definitions below use the general planar polynomial vector field. -/

def IsSolutionOAI (F : PlanarPolyVectorField) (z : ℝ → Plane) : Prop :=
  ∀ t : ℝ, HasDerivAt z (F.vectorField t (z t)) t

def IsPeriodicOrbitOAI (F : PlanarPolyVectorField) (C : Set Plane) : Prop :=
  ∃ (z : ℝ → Plane) (T : ℝ),
    IsSolutionOAI F z ∧ 0 < T ∧ Function.Periodic z T ∧
    (∃ s t : ℝ, z s ≠ z t) ∧ C = Set.range z

def IsLimitCycleOAI (F : PlanarPolyVectorField) (C : Set Plane) : Prop :=
  IsPeriodicOrbitOAI F C ∧
    ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧
      ∀ C' : Set Plane, IsPeriodicOrbitOAI F C' → C' ⊆ U → C' = C

theorem isSolutionOAI_iff (F : PlanarPolyVectorField) (z : ℝ → Plane) :
    IsSolutionOAI F z ↔ IsIntegralCurve z F.vectorField :=
  Iff.rfl

theorem isPeriodicOrbitOAI_iff (F : PlanarPolyVectorField) (C : Set Plane) :
    IsPeriodicOrbitOAI F C ↔ ∃ γ T, F.IsPeriodicOrbit γ T ∧ C = Set.range γ := by
  simpa only [IsPeriodicOrbitOAI, isSolutionOAI_iff] using
    (PrimitivePeriodEquivalence.image_iff_periodic_nonconstant F C).symm

theorem limitCycleSet_eq (F : PlanarPolyVectorField) :
    F.limitCycleSet = {C | IsLimitCycleOAI F C} := by
  ext C
  constructor
  · rintro ⟨γ, T, ⟨hγ, U, hU, hsub, hisol⟩, rfl⟩
    refine ⟨(isPeriodicOrbitOAI_iff F _).mpr ⟨γ, T, hγ, rfl⟩, U, hU, hsub, ?_⟩
    intro C' hC' hsub'
    obtain ⟨γ', T', hγ', rfl⟩ := (isPeriodicOrbitOAI_iff F C').mp hC'
    exact hisol γ' T' hγ' hsub'
  · rintro ⟨hC, U, hU, hsub, hisol⟩
    obtain ⟨γ, T, hγ, rfl⟩ := (isPeriodicOrbitOAI_iff F C).mp hC
    refine ⟨γ, T, ⟨hγ, U, hU, hsub, ?_⟩, rfl⟩
    intro γ' T' hγ' hsub'
    exact hisol _ ((isPeriodicOrbitOAI_iff F _).mpr ⟨γ', T', hγ', rfl⟩) hsub'

theorem numLimitCycles_eq (F : PlanarPolyVectorField) :
    F.numLimitCycles = {C | IsLimitCycleOAI F C}.encard := by
  rw [PlanarPolyVectorField.numLimitCycles, limitCycleSet_eq]

#print axioms isPeriodicOrbitOAI_iff
#print axioms limitCycleSet_eq
#print axioms numLimitCycles_eq

end OpenAIDefinitionEquivalence
