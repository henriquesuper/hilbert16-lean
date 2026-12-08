import Hilbert16.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Controls for primitive return and counting orbit images

This file imports the unchanged Hilbert16.Basic at commit 2c5e8cf.
-/

namespace Hilbert16MutationControls.Drain

open Set MvPolynomial

noncomputable section

/-- The linear sink x' = -x, y' = -y. -/
def sink : PlanarPolyVectorField :=
  ⟨-X 0, -X 1⟩

/-- The period mutant deletes only the no-earlier-return conjunct. -/
def IsPeriodicOrbitNoPrimitive (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ)
    (T : ℝ) : Prop :=
  0 < T ∧ IsIntegralCurve γ F.vectorField ∧ γ T = γ 0

/-- The original isolation clause, using the mutant orbit predicate throughout. -/
def IsLimitCycleNoPrimitive (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ)
    (T : ℝ) : Prop :=
  IsPeriodicOrbitNoPrimitive F γ T ∧
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
      ∀ (γ' : ℝ → ℝ × ℝ) (T' : ℝ),
        IsPeriodicOrbitNoPrimitive F γ' T' → range γ' ⊆ U → range γ' = range γ

def limitCycleSetNoPrimitive (F : PlanarPolyVectorField) : Set (Set (ℝ × ℝ)) :=
  {C | ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsLimitCycleNoPrimitive F γ T ∧ C = range γ}

private def stationary (_ : ℝ) : ℝ × ℝ := 0

theorem sink_numLimitCycles_eq_zero : sink.numLimitCycles = 0 := sorry

theorem sink_mutant_limitCycleSet_eq_singleton :
    limitCycleSetNoPrimitive sink = {({0} : Set (ℝ × ℝ))} := sorry

theorem sink_mutant_numLimitCycles_eq_one : (limitCycleSetNoPrimitive sink).encard = 1 := sorry

#print axioms sink_numLimitCycles_eq_zero
#print axioms sink_mutant_limitCycleSet_eq_singleton
#print axioms sink_mutant_numLimitCycles_eq_one

end

end Hilbert16MutationControls.Drain

namespace AttractingCircleControl
open Set MvPolynomial
noncomputable section

def field : PlanarPolyVectorField :=
  let x : MvPolynomial (Fin 2) ℝ := X 0
  let y : MvPolynomial (Fin 2) ℝ := X 1
  let a := 1 - (x^2 + y^2)
  ⟨a * x - y, a * y + x⟩

def orbit (a t : ℝ) : ℝ × ℝ := (Real.cos (t + a), Real.sin (t + a))

private def q (p : ℝ × ℝ) : ℝ := p.1^2 + p.2^2
private def J (p : ℝ × ℝ) : ℝ × ℝ := (-p.2, p.1)
private def circle : Set (ℝ × ℝ) := {p | q p = 1}

-- On the punctured plane the radial equation is q' = 2q(1-q).
-- The integrating factor makes (1/q-1) exp(2t) constant.
theorem attracting_orbit_is_limit_cycle (a : ℝ) : field.IsLimitCycle (orbit a) (2 * Real.pi) := sorry

/-- The two distinct maps (time shift of π) give one geometric element of limitCycleSet. -/
theorem time_shifted_orbits_count_once :
    let γ := orbit 0
    let z := fun t => γ (t + Real.pi)
    γ ≠ z ∧ field.IsLimitCycle γ (2 * Real.pi) ∧ field.IsLimitCycle z (2 * Real.pi) ∧
    range γ = range z ∧
    ({range γ, range z} : Set (Set (ℝ × ℝ))) ⊆ field.limitCycleSet ∧
    ({range γ, range z} : Set (Set (ℝ × ℝ))).encard = 1 := sorry

#print axioms attracting_orbit_is_limit_cycle
#print axioms time_shifted_orbits_count_once

end
end AttractingCircleControl
