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
theorem l1_kills_linearCenter_numLimitCycles : numLimitCycles linearCenter ≠ 0 := sorry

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
theorem l2_kills_linearCenter_numLimitCycles : numLimitCycles linearCenter ≠ 0 := sorry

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
theorem l3_kills_linearCenter_numLimitCycles : numLimitCycles linearCenter ≠ 0 := sorry

end L3

end Mutant

#print axioms Mutant.L1.l1_kills_linearCenter_numLimitCycles
#print axioms Mutant.L2.l2_kills_linearCenter_numLimitCycles
#print axioms Mutant.L3.l3_kills_linearCenter_numLimitCycles
