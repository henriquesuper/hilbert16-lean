import Hilbert16.Sanity.Definitions

/-! # Mutation controls for the periodic-orbit definition -/

open Set

namespace Mutant

namespace P1

/-- Drop the requirement that the period be positive. -/
def IsPeriodicOrbit (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  IsIntegralCurve γ F.vectorField ∧
  γ T = γ 0 ∧
  (∀ t, 0 < t → t < T → γ t ≠ γ 0)

variable (F : PlanarPolyVectorField)

/-- The original isolation definition, evaluated with the mutant periodic orbit. -/
def IsLimitCycle (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  IsPeriodicOrbit F γ T ∧
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
    ∀ (γ' : ℝ → ℝ × ℝ) (T' : ℝ),
      IsPeriodicOrbit F γ' T' → range γ' ⊆ U → range γ' = range γ

/-- Geometric images of limit cycles under this mutant. -/
def limitCycleSet : Set (Set (ℝ × ℝ)) :=
  {C | ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsLimitCycle F γ T ∧ C = range γ}

/-- The count by image, as in the original definition. -/
noncomputable def numLimitCycles : ℕ∞ := (limitCycleSet F).encard

/-- Without positivity, the equilibrium with period zero refutes G4. -/
theorem p1_kills_G4 :
    ¬ (∀ (F : PlanarPolyVectorField) (p : ℝ × ℝ) (T : ℝ),
      ¬ IsPeriodicOrbit F (fun _ => p) T) := sorry

end P1

namespace P2

/-- Drop the requirement that there be no earlier positive return. -/
def IsPeriodicOrbit (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  0 < T ∧
  IsIntegralCurve γ F.vectorField ∧
  γ T = γ 0

variable (F : PlanarPolyVectorField)

/-- The original isolation definition, evaluated with the mutant periodic orbit. -/
def IsLimitCycle (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  IsPeriodicOrbit F γ T ∧
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
    ∀ (γ' : ℝ → ℝ × ℝ) (T' : ℝ),
      IsPeriodicOrbit F γ' T' → range γ' ⊆ U → range γ' = range γ

/-- Geometric images of limit cycles under this mutant. -/
def limitCycleSet : Set (Set (ℝ × ℝ)) :=
  {C | ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsLimitCycle F γ T ∧ C = range γ}

/-- The count by image, as in the original definition. -/
noncomputable def numLimitCycles : ℕ∞ := (limitCycleSet F).encard

/-- Without primitivity, the equilibrium with period one refutes G4. -/
theorem p2_kills_G4 :
    ¬ (∀ (F : PlanarPolyVectorField) (p : ℝ × ℝ) (T : ℝ),
      ¬ IsPeriodicOrbit F (fun _ => p) T) := sorry

/-- Without primitivity, the unit circle with period `4π` refutes G2. -/
theorem p2_kills_G2 :
    ¬ (∀ (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) (T : ℝ),
      IsPeriodicOrbit F γ T → InjOn γ (Ico 0 T)) := sorry

end P2

namespace P3

/-- Drop the requirement that the curve return at time T. -/
def IsPeriodicOrbit (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  0 < T ∧
  IsIntegralCurve γ F.vectorField ∧
  (∀ t, 0 < t → t < T → γ t ≠ γ 0)

variable (F : PlanarPolyVectorField)

/-- The original isolation definition, evaluated with the mutant periodic orbit. -/
def IsLimitCycle (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  IsPeriodicOrbit F γ T ∧
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
    ∀ (γ' : ℝ → ℝ × ℝ) (T' : ℝ),
      IsPeriodicOrbit F γ' T' → range γ' ⊆ U → range γ' = range γ

/-- Geometric images of limit cycles under this mutant. -/
def limitCycleSet : Set (Set (ℝ × ℝ)) :=
  {C | ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsLimitCycle F γ T ∧ C = range γ}

/-- The count by image, as in the original definition. -/
noncomputable def numLimitCycles : ℕ∞ := (limitCycleSet F).encard

/-- Without the return clause, the horizontal translation refutes G1. -/
theorem p3_kills_G1 :
    ¬ (∀ (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) (T : ℝ),
      IsPeriodicOrbit F γ T → ∀ t : ℝ, γ (t + T) = γ t) := sorry

end P3

namespace P4

/-- Require an integral curve only on `Icc 0 T`, not on all of ℝ. -/
def IsPeriodicOrbit (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  0 < T ∧
  IsIntegralCurveOn γ F.vectorField (Icc 0 T) ∧
  γ T = γ 0 ∧
  (∀ t, 0 < t → t < T → γ t ≠ γ 0)

variable (F : PlanarPolyVectorField)

/-- The original isolation definition, evaluated with the mutant periodic orbit. -/
def IsLimitCycle (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  IsPeriodicOrbit F γ T ∧
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
    ∀ (γ' : ℝ → ℝ × ℝ) (T' : ℝ),
      IsPeriodicOrbit F γ' T' → range γ' ⊆ U → range γ' = range γ

/-- Geometric images of limit cycles under this mutant. -/
def limitCycleSet : Set (Set (ℝ × ℝ)) :=
  {C | ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsLimitCycle F γ T ∧ C = range γ}

/-- The count by image, as in the original definition. -/
noncomputable def numLimitCycles : ℕ∞ := (limitCycleSet F).encard

/-- With only a one-lap integral curve, an altered continuation refutes G1. -/
theorem p4_kills_G1 :
    ¬ (∀ (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) (T : ℝ),
      IsPeriodicOrbit F γ T → ∀ t : ℝ, γ (t + T) = γ t) := sorry

end P4

end Mutant

#print axioms Mutant.P1.p1_kills_G4
#print axioms Mutant.P2.p2_kills_G4
#print axioms Mutant.P2.p2_kills_G2
#print axioms Mutant.P3.p3_kills_G1
#print axioms Mutant.P4.p4_kills_G1
