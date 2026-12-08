import Hilbert16.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A negative control for the same-period mutation of `IsLimitCycle`

Target: hilbert16-lean at 2c5e8cf. The original predicates are imported
without changes. The mutant adds only the hypothesis `T' = T` to the
comparison with neighbouring orbits.
-/

namespace SamePeriodMutation

open Set MvPolynomial

noncomputable section

def field : PlanarPolyVectorField :=
  let x : MvPolynomial (Fin 2) ℝ := X 0
  let y : MvPolynomial (Fin 2) ℝ := X 1
  ⟨-(1 + x ^ 2 + y ^ 2) * y, (1 + x ^ 2 + y ^ 2) * x⟩

private def sqNorm (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2
private def speed (r : ℝ) : ℝ := 1 + r ^ 2
private def rotation (w : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-w * p.2, w * p.1)

def orbit (r a t : ℝ) : ℝ × ℝ :=
  (r * Real.cos (speed r * t + a), r * Real.sin (speed r * t + a))

def period (r : ℝ) : ℝ := (2 * Real.pi) / speed r

private def circle (r : ℝ) : Set (ℝ × ℝ) := {p | sqNorm p = r ^ 2}

-- Each geometrical point on the circle has an angle.
-- An arbitrary orbit is a phase shift of one of the explicit circular solutions.
theorem no_limit_cycle {γ : ℝ → ℝ × ℝ} {T : ℝ} : ¬ field.IsLimitCycle γ T := sorry

theorem unit_not_limit_cycle : ¬ field.IsLimitCycle (orbit 1 0) (period 1) := sorry

/-- The only change is to compare against orbits of the same primitive period. -/
def IsLimitCycleSamePeriod (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  F.IsPeriodicOrbit γ T ∧
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
      ∀ (γ' : ℝ → ℝ × ℝ) (T' : ℝ),
        F.IsPeriodicOrbit γ' T' → T' = T → range γ' ⊆ U → range γ' = range γ

theorem unit_mutant_limit_cycle : IsLimitCycleSamePeriod field (orbit 1 0) (period 1) := sorry

theorem numLimitCycles_eq_zero : field.numLimitCycles = 0 := sorry

#print axioms unit_not_limit_cycle
#print axioms unit_mutant_limit_cycle
#print axioms numLimitCycles_eq_zero

end

end SamePeriodMutation
