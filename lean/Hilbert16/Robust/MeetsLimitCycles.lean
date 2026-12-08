import Hilbert16.Robust.MeetsImpliesContains
import Hilbert16.Robust.PerkoLimitCycles

/-!
# Isolation by meeting a neighbourhood for the Yu–Zeng cycles

This file defines the count by orbit image and states the four-cycle target.
-/

namespace PlanarPolyVectorField

/-- The orbit images isolated among periodic orbits that meet a neighbourhood. -/
def meetsLimitCycleSet (F : PlanarPolyVectorField) : Set (Set (ℝ × ℝ)) :=
  {C | ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ),
    MeetsImpliesContains.IsLimitCycleMeets F γ T ∧ C = Set.range γ}

/-- The number of distinct orbit images satisfying the meeting condition. -/
noncomputable def numMeetsLimitCycles (F : PlanarPolyVectorField) : ℕ∞ :=
  F.meetsLimitCycleSet.encard

end PlanarPolyVectorField

/-- The four certified Yu–Zeng cycles satisfy isolation by meeting a neighbourhood. -/
def YuZengFourMeetsCycles : Prop :=
  ∃ (γ : Fin 4 → ℝ → ℝ × ℝ) (T : Fin 4 → ℝ) (y : Fin 4 → ℝ),
    (∀ i, MeetsImpliesContains.IsLimitCycleMeets yuZengSystem (γ i) (T i)) ∧
    Pairwise (fun i j => Set.range (γ i) ≠ Set.range (γ j)) ∧
    (∀ i, y i ∈ Set.Ioo (yzBracketLo i) (yzBracketHi i) ∧
      Set.range (γ i) ∩ (verticalSection 0 '' yzWindow) =
        {verticalSection 0 (y i)})
