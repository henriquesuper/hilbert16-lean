import Hilbert16.YuZengTarget
import Mathlib.Topology.ClusterPt

/-!
# Perko-style limit cycles for the Yu–Zeng system

This file states the target for the four certified brackets. It does not prove it.
-/

namespace PerkoLimitCycles

/-- Forward accumulation set, used in Perko, 3rd ed., §3.3, Definition 2, p. 204. -/
def omegaLimit (z : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | MapClusterPt p Filter.atTop z}

/-- Backward accumulation set, used in Perko, 3rd ed., §3.3, Definition 2, p. 204. -/
def alphaLimit (z : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | MapClusterPt p Filter.atBot z}

/-- The forward witness in Perko, 3rd ed., §3.3, Definition 2, p. 204. -/
def HasOmegaWitness (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∃ z : ℝ → ℝ × ℝ,
    IsIntegralCurveOn z F.vectorField (Set.Ici 0) ∧
    z 0 ∉ Set.range γ ∧ omegaLimit z = Set.range γ

/-- The backward witness in Perko, 3rd ed., §3.3, Definition 2, p. 204. -/
def HasAlphaWitness (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∃ z : ℝ → ℝ × ℝ,
    IsIntegralCurveOn z F.vectorField (Set.Iic 0) ∧
    z 0 ∉ Set.range γ ∧ alphaLimit z = Set.range γ

end PerkoLimitCycles

open PerkoLimitCycles

/-- A limit cycle in the sense of Perko, 3rd ed., §3.3, Definition 2, p. 204. -/
def IsPerkoLimitCycle (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  F.IsPeriodicOrbit γ T ∧ (HasAlphaWitness F γ ∨ HasOmegaWitness F γ)

namespace PlanarPolyVectorField

/-- Orbit images satisfying Perko, 3rd ed., §3.3, Definition 2, p. 204. -/
def perkoLimitCycleSet (F : PlanarPolyVectorField) : Set (Set (ℝ × ℝ)) :=
  {C | ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsPerkoLimitCycle F γ T ∧ C = Set.range γ}

/-- Count of cycles in Perko's sense (3rd ed., §3.3, Definition 2, p. 204), by image. -/
noncomputable def numPerkoLimitCycles (F : PlanarPolyVectorField) : ℕ∞ :=
  F.perkoLimitCycleSet.encard

end PlanarPolyVectorField

/-- Lower endpoints of the four brackets, in order, from `YuZengTarget.lean`. -/
noncomputable def yzBracketLo : Fin 4 → ℝ :=
  ![34525 / 10000000, 58762 / 10000000, 30561 / 1000000, 444261 / 10000000]

/-- Upper endpoints of the four brackets, in order, from `YuZengTarget.lean`. -/
noncomputable def yzBracketHi : Fin 4 → ℝ :=
  ![34545 / 10000000, 58782 / 10000000, 30581 / 1000000, 444281 / 10000000]

/-- The four certified cycles satisfy Perko, 3rd ed., §3.3, Definition 2, p. 204. -/
def YuZengFourPerkoCycles : Prop :=
  ∃ (γ : Fin 4 → ℝ → ℝ × ℝ) (T : Fin 4 → ℝ) (y : Fin 4 → ℝ),
    (∀ i, yuZengSystem.IsLimitCycle (γ i) (T i)) ∧
    Pairwise (fun i j => Set.range (γ i) ≠ Set.range (γ j)) ∧
    (∀ i, y i ∈ Set.Ioo (yzBracketLo i) (yzBracketHi i) ∧
      Set.range (γ i) ∩ (verticalSection 0 '' yzWindow) =
        {verticalSection 0 (y i)}) ∧
    HasAlphaWitness yuZengSystem (γ 0) ∧
    HasOmegaWitness yuZengSystem (γ 1) ∧
    HasAlphaWitness yuZengSystem (γ 2) ∧
    HasOmegaWitness yuZengSystem (γ 3)
