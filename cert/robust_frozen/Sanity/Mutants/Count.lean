import Hilbert16.Sanity.Definitions
import Hilbert16.Sanity.OneCycle

/-! # Mutation control for counting parametrized cycles -/

open Set

namespace Mutant.C1

/-- C1: count pairs consisting of a parametrization and a period, not orbit images. -/
def limitCycleSet (F : PlanarPolyVectorField) : Set ((ℝ → ℝ × ℝ) × ℝ) :=
  {c | F.IsLimitCycle c.1 c.2}

/-- Count cycles according to the mutant set. -/
noncomputable def numLimitCycles (F : PlanarPolyVectorField) : ℕ∞ :=
  (limitCycleSet F).encard

/-- Two time shifts of the same unit circle give different entries in the mutant count. -/
theorem c1_kills_cubicOneCycle_numLimitCycles : numLimitCycles cubicOneCycle ≠ 1 := sorry

end Mutant.C1

#print axioms Mutant.C1.c1_kills_cubicOneCycle_numLimitCycles
