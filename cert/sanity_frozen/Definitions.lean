/-
Copyright (c) 2026 Hilbert16 project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hilbert16 project
-/
import Hilbert16.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definition sanity theorems: general facts, the linear center, the Hilbert number

Tests of the definitions of `Hilbert16/Basic.lean` (`IsPeriodicOrbit`, `IsLimitCycle`,
`numLimitCycles`, `HilbertNumber`) against known facts and a known field: groups G (G1, G2, G3,
G4, G5, G7, G9), C (C0, C1, C1′, C2, C3) and H (H1, H2).

The statements are copied verbatim from `publication/reviews/fable-sanity-statements.md`
(SHA-256 `a465ae78…6e37`), as approved; only the proofs may change. This module is outside
the closure of `four_le_hilbertNumber_two`: nothing under `Hilbert16.YuZengFinal` imports it.
-/

open MvPolynomial Set

noncomputable section

namespace PlanarPolyVectorField

variable {F : PlanarPolyVectorField} {γ γ' : ℝ → ℝ × ℝ} {T T' : ℝ}

/-- G1 (required). A periodic orbit repeats with period `T` at every time. -/
theorem IsPeriodicOrbit.apply_add_period (h : F.IsPeriodicOrbit γ T) :
    ∀ t : ℝ, γ (t + T) = γ t := sorry

/-- G2 (recommended). A periodic orbit does not self-intersect within one period. -/
theorem IsPeriodicOrbit.injOn_Ico (h : F.IsPeriodicOrbit γ T) :
    InjOn γ (Ico 0 T) := sorry

/-- G3 (recommended). A periodic orbit contains no equilibrium of the field. -/
theorem IsPeriodicOrbit.toFun_ne_zero (h : F.IsPeriodicOrbit γ T) :
    ∀ t : ℝ, F.toFun (γ t) ≠ 0 := sorry

/-- G4 (recommended). A constant curve is never a periodic orbit. -/
theorem not_isPeriodicOrbit_const (F : PlanarPolyVectorField) (p : ℝ × ℝ) (T : ℝ) :
    ¬ F.IsPeriodicOrbit (fun _ => p) T := sorry

/-- G5 (recommended). The base point is irrelevant: every time shift is again a periodic
orbit, with the same period and the same image. -/
theorem IsPeriodicOrbit.comp_add (h : F.IsPeriodicOrbit γ T) (s : ℝ) :
    F.IsPeriodicOrbit (fun t => γ (t + s)) T ∧ range (fun t => γ (t + s)) = range γ := sorry

/-- G7 (recommended). Two periodic orbits whose images meet have the same image. -/
theorem IsPeriodicOrbit.range_eq_of_inter_nonempty
    (h : F.IsPeriodicOrbit γ T) (h' : F.IsPeriodicOrbit γ' T')
    (hne : (range γ ∩ range γ').Nonempty) : range γ' = range γ := sorry

/-- G9 (recommended). Being a limit cycle is a property of the image, not of the
parametrization. -/
theorem IsLimitCycle.of_range_eq
    (h : F.IsLimitCycle γ T) (h' : F.IsPeriodicOrbit γ' T')
    (hr : range γ' = range γ) : F.IsLimitCycle γ' T' := sorry

end PlanarPolyVectorField

/-- The linear center, in the conventions of `Basic.lean` / `ShiFamily.lean`
(`X 0` is `x`, `X 1` is `y`). -/
def linearCenter : PlanarPolyVectorField := ⟨-X 1, X 0⟩

/-- C0 (required). The polynomial pair really is the field `(x, y) ↦ (−y, x)`. -/
theorem linearCenter_toFun (p : ℝ × ℝ) : linearCenter.toFun p = (-p.2, p.1) := sorry

/-- C1 (required, non-vacuity). The unit circle, traversed counterclockwise, is a periodic
orbit of primitive period `2π`. -/
theorem linearCenter_isPeriodicOrbit_unitCircle :
    linearCenter.IsPeriodicOrbit (fun t => (Real.cos t, Real.sin t)) (2 * Real.pi) := sorry

/-- C1′ (recommended). Every circle about the origin is a periodic orbit of period `2π`. -/
theorem linearCenter_isPeriodicOrbit_circle (r : ℝ) (hr : 0 < r) :
    linearCenter.IsPeriodicOrbit (fun t => (r * Real.cos t, r * Real.sin t)) (2 * Real.pi) := sorry

/-- C2 (required). No periodic orbit of the center is a limit cycle. -/
theorem linearCenter_not_isLimitCycle (γ : ℝ → ℝ × ℝ) (T : ℝ) :
    ¬ linearCenter.IsLimitCycle γ T := sorry

/-- C3 (required). The center has zero limit cycles. -/
theorem linearCenter_numLimitCycles : linearCenter.numLimitCycles = 0 := sorry

/-- H1 (recommended). `H` is monotone in the degree bound. -/
theorem hilbertNumber_mono {m n : ℕ} (h : m ≤ n) : HilbertNumber m ≤ HilbertNumber n := sorry

/-- H2 (optional). Constant fields have no limit cycles. -/
theorem hilbertNumber_zero : HilbertNumber 0 = 0 := sorry

end
