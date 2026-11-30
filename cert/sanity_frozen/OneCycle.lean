/-
Copyright (c) 2026 Hilbert16 project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hilbert16 project
-/
import Hilbert16.Basic

/-!
# Definition sanity theorems: a cubic field with exactly one limit cycle

`cubicOneCycle` (`ṙ = r(1 − r²)`, `θ̇ = 1` in polar coordinates); K0: its polynomials are the
intended field; K1: its set of limit cycles is exactly the unit circle; K2: it has exactly one.

The statements are copied verbatim from `publication/reviews/fable-sanity-statements.md`
(SHA-256 `a465ae78…6e37`), as approved; only the proofs may change. This module is outside
the closure of `four_le_hilbertNumber_two`: nothing under `Hilbert16.YuZengFinal` imports it.
-/

open MvPolynomial Set

noncomputable section

/-- `ẋ = −y + x(1 − x² − y²)`, `ẏ = x + y(1 − x² − y²)`. -/
def cubicOneCycle : PlanarPolyVectorField :=
  ⟨-X 1 + X 0 * (1 - X 0 ^ 2 - X 1 ^ 2), X 0 + X 1 * (1 - X 0 ^ 2 - X 1 ^ 2)⟩

/-- K0 (needed for K1). -/
theorem cubicOneCycle_toFun (p : ℝ × ℝ) :
    cubicOneCycle.toFun p =
      (-p.2 + p.1 * (1 - p.1 ^ 2 - p.2 ^ 2), p.1 + p.2 * (1 - p.1 ^ 2 - p.2 ^ 2)) := sorry

/-- K1 (optional, recommended). The set of limit cycles is exactly `{unit circle}`. -/
theorem cubicOneCycle_limitCycleSet :
    cubicOneCycle.limitCycleSet = {{p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1}} := sorry

/-- K2 (optional, recommended). Exactly one limit cycle. -/
theorem cubicOneCycle_numLimitCycles : cubicOneCycle.numLimitCycles = 1 := sorry

end
