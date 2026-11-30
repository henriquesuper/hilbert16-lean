/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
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
# Polynomial vector fields, periodic orbits, limit cycles, and the Hilbert number

This file formalizes the language of the second part of Hilbert's 16th problem
in the plane, on top of Mathlib's integral-curve API
(`IsIntegralCurve`, Picard–Lindelöf, local flows).

* A planar polynomial vector field is a pair of bivariate real polynomials.
* Its degree is the maximum of the two total degrees.
* A periodic orbit is a non-constant global integral curve with a primitive period.
* A limit cycle is an isolated periodic orbit (isolated in the C⁰ topology of
  trajectories: some open neighbourhood of the orbit contains no other periodic
  orbit).
* The Hilbert number `H(n)` is the supremum, over all planar polynomial vector
  fields of degree at most `n`, of the number of distinct limit cycles
  (identified by their images). The value may be infinite, so we land in `ℕ∞`.

None of the definitions in this file uses `sorry`.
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

namespace PlanarPolyVectorField

/-- A field of degree `≤ n` that has (at least) `k` distinct limit cycles
witnesses `k ≤ H(n)`. -/
theorem le_HilbertNumber {F : PlanarPolyVectorField} {n : ℕ}
    (hdeg : F.degree ≤ n) : F.numLimitCycles ≤ HilbertNumber n := by
  refine le_trans ?_ (le_iSup (fun G : PlanarPolyVectorField =>
    ⨆ (_ : G.degree ≤ n), G.numLimitCycles) F)
  exact le_iSup (fun _ : F.degree ≤ n => F.numLimitCycles) hdeg

/-- If `F` has `k` pairwise geometrically distinct limit cycles, then
`k ≤ numLimitCycles F`. -/
theorem k_le_numLimitCycles {F : PlanarPolyVectorField} {k : ℕ}
    (γ : Fin k → ℝ → ℝ × ℝ) (T : Fin k → ℝ)
    (hlim : ∀ i, F.IsLimitCycle (γ i) (T i))
    (hdist : Pairwise fun i j => range (γ i) ≠ range (γ j)) :
    k ≤ F.numLimitCycles := by
  let s : Finset (Set (ℝ × ℝ)) :=
    Finset.univ.image fun i : Fin k => range (γ i)
  have hcard : s.card = k := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      by_contra hne
      exact hdist hne hij
  have hsub : (s : Set (Set (ℝ × ℝ))) ⊆ F.limitCycleSet := by
    intro C hC
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hC) with ⟨i, _, rfl⟩
    exact ⟨γ i, T i, hlim i, rfl⟩
  have hencard : (s : Set (Set (ℝ × ℝ))).encard = k := by
    rw [Set.encard_coe_eq_coe_finsetCard, hcard]
  have : (s : Set (Set (ℝ × ℝ))).encard ≤ F.limitCycleSet.encard :=
    Set.encard_mono hsub
  exact le_trans (le_of_eq hencard.symm) this

/-- Specialization to four distinct limit cycles. -/
theorem four_le_numLimitCycles {F : PlanarPolyVectorField}
    {γ₁ γ₂ γ₃ γ₄ : ℝ → ℝ × ℝ} {T₁ T₂ T₃ T₄ : ℝ}
    (h₁ : F.IsLimitCycle γ₁ T₁) (h₂ : F.IsLimitCycle γ₂ T₂)
    (h₃ : F.IsLimitCycle γ₃ T₃) (h₄ : F.IsLimitCycle γ₄ T₄)
    (d12 : range γ₁ ≠ range γ₂) (d13 : range γ₁ ≠ range γ₃)
    (d14 : range γ₁ ≠ range γ₄) (d23 : range γ₂ ≠ range γ₃)
    (d24 : range γ₂ ≠ range γ₄) (d34 : range γ₃ ≠ range γ₄) :
    4 ≤ F.numLimitCycles := by
  let s : Finset (Set (ℝ × ℝ)) := {range γ₁, range γ₂, range γ₃, range γ₄}
  have hcard : s.card = 4 := by
    simp [s, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      d12, d13, d14, d23, d24, d34]
  have hsub : (s : Set (Set (ℝ × ℝ))) ⊆ F.limitCycleSet := by
    intro C hC
    simp only [s, Finset.coe_insert, Finset.coe_singleton] at hC
    rcases hC with (rfl | rfl | rfl | rfl)
    · exact ⟨γ₁, T₁, h₁, rfl⟩
    · exact ⟨γ₂, T₂, h₂, rfl⟩
    · exact ⟨γ₃, T₃, h₃, rfl⟩
    · exact ⟨γ₄, T₄, h₄, rfl⟩
  have hencard : (s : Set (Set (ℝ × ℝ))).encard = (4 : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard, hcard]
    norm_cast
  have : (s : Set (Set (ℝ × ℝ))).encard ≤ F.limitCycleSet.encard :=
    Set.encard_mono hsub
  exact le_trans (le_of_eq hencard.symm) this

end PlanarPolyVectorField
