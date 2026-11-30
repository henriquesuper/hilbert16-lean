/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Basic
import Hilbert16.Poincare
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Auxiliary lemmas for the definition sanity theorems

Not part of the frozen statement set; used by the proofs in `Hilbert16/Sanity/*.lean`. Nothing
under `Hilbert16.YuZengFinal` imports this module.

* `PlanarPolyVectorField.contDiff_toFun`, `locallyLipschitz_toFun`: every planar polynomial field
  is smooth, hence locally Lipschitz (the repository proved this only for the Shi family).
* `PlanarPolyVectorField.eq_of_isIntegralCurve`: two global integral curves of `F` that agree at
  one time are equal (`IsIntegralCurve.eq_of_locallyLipschitz`, `Hilbert16/Poincare.lean`).
* `PlanarPolyVectorField.apply_add_eq_of_apply_add_eq`: if an integral curve satisfies
  `γ (a + d) = γ a` at one time `a`, then `γ (u + d) = γ u` for every `u`.
* `hasDerivAt_fst'`, `hasDerivAt_snd'`: derivatives of the components of a curve in `ℝ × ℝ`.
* `exists_cos_sin_eq_of_sq_add_sq_eq_one`: every point of the unit circle is `(cos θ, sin θ)`.
-/

open MvPolynomial Set

namespace PlanarPolyVectorField

/-- Evaluation of a bivariate real polynomial at `(x, y)`, as an analytic function on `ℝ × ℝ`. -/
theorem analyticOnNhd_eval (p : MvPolynomial (Fin 2) ℝ) :
    AnalyticOnNhd ℝ (fun q : ℝ × ℝ => eval ![q.1, q.2] p) univ := by
  have h := AnalyticOnNhd.eval_continuousLinearMap'
    (![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ]) p
  have he : (fun q : ℝ × ℝ => eval
      (fun i => (![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ] i) q) p) =
      fun q : ℝ × ℝ => eval ![q.1, q.2] p := by
    funext q
    have hv : (fun i => (![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ] i) q) =
        ![q.1, q.2] := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
  rwa [he] at h

/-- Every planar polynomial vector field is `C^∞` as a map `ℝ × ℝ → ℝ × ℝ`. -/
theorem contDiff_toFun (F : PlanarPolyVectorField) {n : WithTop ℕ∞} : ContDiff ℝ n F.toFun :=
  ((analyticOnNhd_eval F.P).contDiff).prodMk (analyticOnNhd_eval F.Q).contDiff

/-- Every planar polynomial vector field is locally Lipschitz. -/
theorem locallyLipschitz_toFun (F : PlanarPolyVectorField) : LocallyLipschitz F.toFun :=
  (F.contDiff_toFun (n := 1)).locallyLipschitz

/-- Uniqueness: two global integral curves of `F` that agree at one time are equal. -/
theorem eq_of_isIntegralCurve {F : PlanarPolyVectorField} {γ γ' : ℝ → ℝ × ℝ}
    (hγ : IsIntegralCurve γ F.vectorField) (hγ' : IsIntegralCurve γ' F.vectorField)
    {t₀ : ℝ} (heq : γ t₀ = γ' t₀) : γ = γ' :=
  IsIntegralCurve.eq_of_locallyLipschitz F.locallyLipschitz_toFun hγ hγ' heq

/-- A time shift of an integral curve of an autonomous field is an integral curve. -/
theorem isIntegralCurve_comp_add {F : PlanarPolyVectorField} {γ : ℝ → ℝ × ℝ}
    (hγ : IsIntegralCurve γ F.vectorField) (d : ℝ) :
    IsIntegralCurve (fun u => γ (u + d)) F.vectorField := fun u =>
  (hγ (u + d)).comp_add_const u d

/-- If an integral curve of `F` satisfies `γ (a + d) = γ a` at one time `a`, then
`γ (u + d) = γ u` for every `u`. -/
theorem apply_add_eq_of_apply_add_eq {F : PlanarPolyVectorField} {γ : ℝ → ℝ × ℝ}
    (hγ : IsIntegralCurve γ F.vectorField) {a d : ℝ} (h : γ (a + d) = γ a) (u : ℝ) :
    γ (u + d) = γ u :=
  congrFun (eq_of_isIntegralCurve (isIntegralCurve_comp_add hγ d) hγ (t₀ := a) h) u

end PlanarPolyVectorField

/-- The first component of a curve in `ℝ × ℝ` has the first component of the derivative. -/
theorem hasDerivAt_fst' {γ : ℝ → ℝ × ℝ} {γ' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ γ' t) :
    HasDerivAt (fun s => (γ s).1) γ'.1 t :=
  by simpa [Function.comp_def] using hasFDerivAt_fst.comp_hasDerivAt t h

/-- The second component of a curve in `ℝ × ℝ` has the second component of the derivative. -/
theorem hasDerivAt_snd' {γ : ℝ → ℝ × ℝ} {γ' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ γ' t) :
    HasDerivAt (fun s => (γ s).2) γ'.2 t :=
  by simpa [Function.comp_def] using hasFDerivAt_snd.comp_hasDerivAt t h

/-- Every point of the unit circle `x² + y² = 1` is `(cos θ, sin θ)` for some `θ`. -/
theorem exists_cos_sin_eq_of_sq_add_sq_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  let z : ℂ := ⟨x, y⟩
  have h2 : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    linear_combination h
  have hz : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    exact zero_ne_one hz
  exact ⟨Complex.arg z, by rw [Complex.cos_arg hz0, hz, div_one],
    by rw [Complex.sin_arg, hz, div_one]⟩
