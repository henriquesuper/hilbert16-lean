/-
Copyright (c) 2026 Hilbert16 project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hilbert16 project
-/
import Hilbert16.Basic

/-!
# Comparator challenge for the final theorems (M8)

Challenge module for `lake comparator`. It states, with `sorry`, the three final
theorems of the project, without looking at any proof: the first in the form of
the public specification (section 8.1 of the manuscript), the other two as
specified by the project owner. Only `Hilbert16/Basic.lean` is imported.

It is NOT part of the `Hilbert16` library and is not imported by `Hilbert16.lean`.

How comparator reads this file (Lake `Lake/Check/Compare.lean`, toolchain
v4.37.0-rc1):
* each name in `theorem_names` must exist in the solution as a theorem whose
  statement (type) is identical to the one here;
* every constant those statements mention that is not a theorem target or a
  definition hole must be IDENTICAL (type and value) in challenge and solution,
  recursively. Hence the definitions below are checked by value, coefficients
  included: a different coefficient in the solution is rejected.
* Everything imported here (`Hilbert16.Basic`, Mathlib, core) is trusted.

The definitions below must be identical, as kernel terms, to the project's
(`Hilbert16/ShiFamily.lean`), so they keep the project's form: the Shi family
with the parameters as rationals cast to `ℝ`. A direct `MvPolynomial` literal
for `yuZengSystem` is rejected by comparator ("Const does not match").

The Yu–Zeng system (δ = -1/10, ε = -1/1000, λ = -1/50000000):
  ẋ = λ x - y - 10 x² + (5 + δ) x y + y²
  ẏ = x + x² + (-25 + 8 ε - 9 δ) x y
-/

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
