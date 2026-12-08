import Hilbert16.Sanity.Definitions

/-! # Mutation controls for isolation of limit cycles -/

open Set

namespace Mutant

namespace L1

variable (F : PlanarPolyVectorField)

/-- L1 drops the entire isolation clause: every periodic orbit counts as a limit cycle. -/
def IsLimitCycle (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  F.IsPeriodicOrbit γ T

/-- The set of geometric images of limit cycles of the field. -/
def limitCycleSet : Set (Set (ℝ × ℝ)) :=
  {C | ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsLimitCycle F γ T ∧ C = range γ}

/-- The number of distinct limit cycles, as an extended natural number. -/
noncomputable def numLimitCycles : ℕ∞ := (limitCycleSet F).encard

/-- The linear center's unit circle is counted without the isolation requirement. -/
theorem l1_kills_linearCenter_numLimitCycles : numLimitCycles linearCenter ≠ 0 := by
  intro hzero
  have hempty : limitCycleSet linearCenter = ∅ := encard_eq_zero.mp hzero
  have hmem : range (fun t ↦ (Real.cos t, Real.sin t)) ∈ limitCycleSet linearCenter :=
    ⟨_, _, linearCenter_isPeriodicOrbit_unitCircle, rfl⟩
  exact (notMem_empty _ : _ ∉ (∅ : Set (Set (ℝ × ℝ)))) (hempty ▸ hmem)

end L1

namespace L2

variable (F : PlanarPolyVectorField)

/-- L2 drops only the requirement that the isolating set be open. -/
def IsLimitCycle (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  F.IsPeriodicOrbit γ T ∧
  ∃ U : Set (ℝ × ℝ), range γ ⊆ U ∧
    ∀ (γ' : ℝ → ℝ × ℝ) (T' : ℝ),
      F.IsPeriodicOrbit γ' T' → range γ' ⊆ U → range γ' = range γ

/-- The set of geometric images of limit cycles of the field. -/
def limitCycleSet : Set (Set (ℝ × ℝ)) :=
  {C | ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsLimitCycle F γ T ∧ C = range γ}

/-- The number of distinct limit cycles, as an extended natural number. -/
noncomputable def numLimitCycles : ℕ∞ := (limitCycleSet F).encard

/-- Taking the isolating set to be the unit circle itself makes the center's count nonzero. -/
theorem l2_kills_linearCenter_numLimitCycles : numLimitCycles linearCenter ≠ 0 := by
  intro hzero
  let γ (t : ℝ) := (Real.cos t, Real.sin t)
  have hγ : linearCenter.IsPeriodicOrbit γ (2 * Real.pi) :=
    linearCenter_isPeriodicOrbit_unitCircle
  have hlim : IsLimitCycle linearCenter γ (2 * Real.pi) := by
    refine ⟨hγ, range γ, Subset.rfl, ?_⟩
    intro ψ T hψ hsub
    exact hγ.range_eq_of_inter_nonempty hψ ⟨ψ 0, hsub (mem_range_self 0), mem_range_self 0⟩
  have hempty : limitCycleSet linearCenter = ∅ := encard_eq_zero.mp hzero
  have hmem : range γ ∈ limitCycleSet linearCenter := ⟨γ, 2 * Real.pi, hlim, rfl⟩
  exact (notMem_empty _ : _ ∉ (∅ : Set (Set (ℝ × ℝ)))) (hempty ▸ hmem)

end L2

namespace L3

variable (F : PlanarPolyVectorField)

/-- L3 drops only the requirement that the isolating open set contain the orbit. -/
def IsLimitCycle (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  F.IsPeriodicOrbit γ T ∧
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧
    ∀ (γ' : ℝ → ℝ × ℝ) (T' : ℝ),
      F.IsPeriodicOrbit γ' T' → range γ' ⊆ U → range γ' = range γ

/-- The set of geometric images of limit cycles of the field. -/
def limitCycleSet : Set (Set (ℝ × ℝ)) :=
  {C | ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsLimitCycle F γ T ∧ C = range γ}

/-- The number of distinct limit cycles, as an extended natural number. -/
noncomputable def numLimitCycles : ℕ∞ := (limitCycleSet F).encard

/-- The empty open set vacuously isolates the center's unit circle. -/
theorem l3_kills_linearCenter_numLimitCycles : numLimitCycles linearCenter ≠ 0 := by
  intro hzero
  let γ (t : ℝ) := (Real.cos t, Real.sin t)
  have hlim : IsLimitCycle linearCenter γ (2 * Real.pi) := by
    refine ⟨linearCenter_isPeriodicOrbit_unitCircle, ∅, isOpen_empty, ?_⟩
    intro ψ _ _ hsub
    exact (notMem_empty (ψ 0) (hsub (mem_range_self 0))).elim
  have hempty : limitCycleSet linearCenter = ∅ := encard_eq_zero.mp hzero
  have hmem : range γ ∈ limitCycleSet linearCenter := ⟨γ, 2 * Real.pi, hlim, rfl⟩
  exact (notMem_empty _ : _ ∉ (∅ : Set (Set (ℝ × ℝ)))) (hempty ▸ hmem)

end L3

end Mutant

#print axioms Mutant.L1.l1_kills_linearCenter_numLimitCycles
#print axioms Mutant.L2.l2_kills_linearCenter_numLimitCycles
#print axioms Mutant.L3.l3_kills_linearCenter_numLimitCycles
