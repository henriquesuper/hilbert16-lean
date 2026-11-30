/-
Copyright (c) 2026 Hilbert16 project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hilbert16 project
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Topology.Defs.Basic

/-!
# Comparator challenge for the final theorems (M8), version 3: Mathlib only

Challenge module for `lake comparator`. It states, with `sorry`, the three final
theorems of the project, without looking at any proof (the statements and the system
are exactly those of version 2). Unlike version 2, this file imports ONLY Mathlib
(exactly the Mathlib modules imported by `Hilbert16/Basic.lean`) and does not import
`Hilbert16.Basic`. Instead it carries a verbatim copy of the definitions of
`Hilbert16/Basic.lean` on which the statements depend: `PlanarPolyVectorField`
(with `toFun` and `vectorField`, which `IsPeriodicOrbit` uses), `degree`,
`IsPeriodicOrbit`, `IsLimitCycle`, `limitCycleSet`, `numLimitCycles` and
`HilbertNumber`. Comparator then compares them term by term with the project's
(same names, same namespaces) instead of trusting them: any difference in type or
value is rejected ("Const does not match between challenge and target").
Only Mathlib and core are trusted.

It is NOT part of the `Hilbert16` library and is not imported by `Hilbert16.lean`.
-/

open scoped Topology
open MvPolynomial Set

/-- A planar polynomial vector field `(P, Q)`, viewed as the autonomous ODE
`ẋ = P(x,y)`, `ẏ = Q(x,y)`. -/
structure PlanarPolyVectorField where
  P : MvPolynomial (Fin 2) ℝ
  Q : MvPolynomial (Fin 2) ℝ

namespace PlanarPolyVectorField

variable (F : PlanarPolyVectorField)

/-- The degree of a planar polynomial vector field is
`max (deg P) (deg Q)`. -/
def degree : ℕ := max F.P.totalDegree F.Q.totalDegree

/-- Evaluation of the vector field at a point of the plane. -/
noncomputable def toFun (p : ℝ × ℝ) : ℝ × ℝ :=
  (eval (![p.1, p.2]) F.P, eval (![p.1, p.2]) F.Q)

/-- The time-dependent presentation expected by Mathlib's ODE API
(the field does not depend on time). -/
noncomputable def vectorField : ℝ → ℝ × ℝ → ℝ × ℝ :=
  fun _ => F.toFun

/-- A **periodic orbit** of `F` with primitive period `T > 0` is a global
integral curve which returns to its initial point at time `T` and at no
earlier positive time. -/
def IsPeriodicOrbit (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  0 < T ∧
  IsIntegralCurve γ F.vectorField ∧
  γ T = γ 0 ∧
  (∀ t, 0 < t → t < T → γ t ≠ γ 0)

/-- A **limit cycle** is an isolated periodic orbit: there exists an open
neighbourhood of the image that contains no other periodic orbit of `F`. -/
def IsLimitCycle (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  F.IsPeriodicOrbit γ T ∧
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
    ∀ (γ' : ℝ → ℝ × ℝ) (T' : ℝ),
      F.IsPeriodicOrbit γ' T' → range γ' ⊆ U → range γ' = range γ

/-- The set of geometric images of limit cycles of `F`. Two parametrizations
of the same trajectory count as one cycle. -/
def limitCycleSet : Set (Set (ℝ × ℝ)) :=
  {C | ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), F.IsLimitCycle γ T ∧ C = range γ}

/-- The number of distinct limit cycles of `F`, as an extended natural number. -/
noncomputable def numLimitCycles : ℕ∞ := F.limitCycleSet.encard

end PlanarPolyVectorField

/-- The **Hilbert number** `H(n)`: the least upper bound on the number of
limit cycles of a planar polynomial vector field of degree at most `n`.
The value is an element of `ℕ∞` because finiteness of `H(n)` is open for
every `n ≥ 2`. -/
noncomputable def HilbertNumber (n : ℕ) : ℕ∞ :=
  ⨆ (F : PlanarPolyVectorField), ⨆ (_ : F.degree ≤ n), F.numLimitCycles

open MvPolynomial Set

noncomputable section

/-- Horizontal component of the Shi family:
`λ x - y - 10 x² + (5 + δ) x y + y²` (`X 0 = x`, `X 1 = y`). -/
def shiFamP (δ l : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C l * X 0 - X 1 - C 10 * X 0 ^ 2 + C (5 + δ) * X 0 * X 1 + X 1 ^ 2

/-- Vertical component of the Shi family: `x + x² + (-25 + 8 ε - 9 δ) x y`. -/
def shiFamQ (δ ε : ℝ) : MvPolynomial (Fin 2) ℝ :=
  X 0 + X 0 ^ 2 + C (-25 + 8 * ε - 9 * δ) * X 0 * X 1

/-- The Shi family of quadratic vector fields. -/
def shiFamily (δ ε l : ℝ) : PlanarPolyVectorField := ⟨shiFamP δ l, shiFamQ δ ε⟩

/-- `δ = -1/10`. -/
def yzδ : ℚ := -1 / 10
/-- `ε = -1/1000`. -/
def yzε : ℚ := -1 / 1000
/-- `λ = -1/50000000 = -2·10⁻⁸`. -/
def yzLam : ℚ := -1 / 50000000

/-- The Yu–Zeng system. -/
def yuZengSystem : PlanarPolyVectorField := shiFamily yzδ yzε yzLam

end

/-- The Yu–Zeng system has four limit cycles with pairwise distinct images
(form of the public specification, section 8.1 of the manuscript). -/
theorem yuZeng_four_distinct_limitCycles :
    ∃ (γ : Fin 4 → ℝ → ℝ × ℝ) (T : Fin 4 → ℝ),
      (∀ i, yuZengSystem.IsLimitCycle (γ i) (T i)) ∧
      Pairwise (fun i j => Set.range (γ i) ≠ Set.range (γ j)) := sorry

/-- The Yu–Zeng system has at least four limit cycles. -/
theorem yuZeng_numLimitCycles_ge_four : 4 ≤ yuZengSystem.numLimitCycles := sorry

/-- `H(2) ≥ 4`. -/
theorem four_le_hilbertNumber_two : 4 ≤ HilbertNumber 2 := sorry
