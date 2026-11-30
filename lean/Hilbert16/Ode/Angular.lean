/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Hilbert16.Poincare

/-!
# Angular hitting lemma: a periodic orbit that keeps turning crosses every ray (M7)

Let `c ∈ ℝ²` be a centre and `e ≠ 0` a direction. If a closed `C¹` curve never passes
through `c` and its angular velocity about `c`, `cross (γ t - c) (γ' t)`, has a strict
sign `sgn` all along one period, then the curve meets the open ray `{c + ρ • e | ρ > 0}`.

This is the analytic core of the `tube` field of `BracketCert` (milestone M7, angular
route; see `notes/m7_angular_eval.md` on a private branch). The same lemma serves
cycles 1–3 (centre `(0,0)`, ray up, counter-clockwise) and cycle 4 (centre `(0,1)`, ray
down, clockwise).

## Main results (no `sorry`)

* `Angular.cross`: the planar cross product `p.1 * q.2 - p.2 * q.1`.
* `Angular.exists_mem_ray_of_periodic_of_cross`: the curve-level core, for any `γ` with
  derivative `γ'` everywhere.
* `Angular.exists_mem_ray_of_isIntegralCurve_of_cross`: the same for a periodic integral
  curve of `aut f` lying in a set `U` on which `sgn * cross (p - c) (f p) > 0`.
* `Angular.hhit_of_angular`: the corollary in exactly the shape of the last clause of
  `BracketCert.tube` (`hhit`), for any section `σ` and window `J`.

## Differences from the statement sketch in `notes/m7_angular_eval.md` (Point 3)

* No hypothesis `hs : sgn = 1 ∨ sgn = -1`: the proof works for every real `sgn`.
  The instances pass `sgn = 1` (cycles 1–3) or `sgn = -1` (cycle 4) directly.
* The ray parameter is typed explicitly, `∃ ρ : ℝ, 0 < ρ ∧ …` (and `∀ ρ : ℝ, 0 < ρ → …`
  in `hray`). Written as `∃ ρ > 0, … ρ • e`, Lean elaborates `ρ : ℕ`, which would only
  speak about integer multiples of `e`.
* The integral-curve step is a separate theorem,
  `exists_mem_ray_of_isIntegralCurve_of_cross`; the centre `c ∉ U` follows from the sign
  condition and is not a hypothesis.

## Proof

Identify `ℝ × ℝ` with `ℂ` and put `w t = -(γ t - c) / e`. Then `w t` is a non-positive
real number exactly when `γ t = c` or `γ t` lies on the ray. If the ray is never hit,
`w t` stays in `Complex.slitPlane` on `[0, T]`, so `θ t = Im (log (w t))` (an argument of
`γ t - c`, measured from the direction `-e`) is differentiable there, with derivative
`Im ((γ t - c)' / (γ t - c)) = cross (γ t - c) (γ' t) / ‖γ t - c‖²`. Periodicity gives
`θ T = θ 0`, so by the mean value theorem `θ'` vanishes somewhere in `(0, T)`,
contradicting the strict sign of `sgn * θ'`.

## References

The idea (a strictly monotone angle that would also be periodic) is from
Qin and Sun, *Hierarchical Melnikov Realization*, arXiv:2610.12218 (their file
`Hilbert16/Dynamics/AngularSection.lean`, which uses an `arctan` half-angle formula).
The proof here is independent: it uses `Complex.log` on the slit plane, and no code
from that repository was used.
-/

open Set Function Complex

namespace Angular

/-- The planar cross product `p × q = p.1 * q.2 - p.2 * q.1`. For `p = γ t - c` and
`q = γ' t` it is `‖γ t - c‖²` times the angular velocity of `γ` about `c`. -/
def cross (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

@[simp] theorem cross_zero_left (q : ℝ × ℝ) : cross 0 q = 0 := by simp [cross]

/-- The identification `(ℝ × ℝ) ≃L[ℝ] ℂ`, `(x, y) ↦ x + y i`. -/
noncomputable def toC : (ℝ × ℝ) ≃L[ℝ] ℂ := equivRealProdCLM.symm

theorem toC_apply (p : ℝ × ℝ) : toC p = p.1 + p.2 * I := equivRealProdCLM_symm_apply p

theorem toC_ne_zero {p : ℝ × ℝ} (hp : p ≠ 0) : toC p ≠ 0 := fun h =>
  hp (toC.injective (h.trans (map_zero toC).symm))

/-- The imaginary part of `q / p`, read in `ℂ`, is `cross p q / |p|²`. -/
theorem im_toC_div_toC (p q : ℝ × ℝ) :
    (toC q / toC p).im = cross p q / normSq (toC p) := by
  rw [div_im]
  simp only [toC_apply, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add, cross]
  ring

/-- If `-p / e` (read in `ℂ`) is a non-positive real and `p ≠ 0`, then `p` is a positive
multiple of `e`. -/
theorem exists_pos_smul_of_not_mem_slitPlane {p e : ℝ × ℝ} (he : e ≠ 0) (hp : p ≠ 0)
    (h : -toC p / toC e ∉ slitPlane) : ∃ ρ : ℝ, 0 < ρ ∧ p = ρ • e := by
  have hLe := toC_ne_zero he
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h
  set w := -toC p / toC e with hw
  have hwr : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h.2])
  have hLp : toC p = toC ((-w.re) • e) := by
    rw [map_smul, Complex.real_smul, ofReal_neg, ← hwr, hw]
    field_simp
  have hpe : p = (-w.re) • e := toC.injective hLp
  refine ⟨-w.re, lt_of_le_of_ne (by linarith [h.1]) ?_, hpe⟩
  intro h0
  exact hp (by rw [hpe, ← h0, zero_smul])

/-- **Angular hitting lemma, curve level.** A `T`-periodic curve with derivative `γ'`,
avoiding `c` on `[0, T]` and turning strictly in the sense `sgn` about `c` there, meets the
open ray from `c` in direction `e`. -/
theorem exists_mem_ray_of_periodic_of_cross
    {γ γ' : ℝ → ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hper : γ T = γ 0)
    (c e : ℝ × ℝ) (he : e ≠ 0) (sgn : ℝ)
    (hne : ∀ t ∈ Icc 0 T, γ t ≠ c)
    (hcross : ∀ t ∈ Icc 0 T, 0 < sgn * cross (γ t - c) (γ' t)) :
    ∃ t ∈ Icc 0 T, ∃ ρ : ℝ, 0 < ρ ∧ γ t = c + ρ • e := by
  by_contra hno
  have hLe := toC_ne_zero he
  have hz : ∀ t ∈ Icc 0 T, γ t - c ≠ 0 := fun t ht => sub_ne_zero.mpr (hne t ht)
  let w : ℝ → ℂ := fun t => -toC (γ t - c) / toC e
  have hw : ∀ t, HasDerivAt w (-toC (γ' t) / toC e) t := fun t =>
    ((toC.hasFDerivAt.comp_hasDerivAt t ((hγ t).sub_const c)).neg).div_const (toC e)
  have hslit : ∀ t ∈ Icc 0 T, w t ∈ slitPlane := by
    intro t ht
    by_contra hns
    obtain ⟨ρ, hρ, hρe⟩ := exists_pos_smul_of_not_mem_slitPlane he (hz t ht) hns
    exact hno ⟨t, ht, ρ, hρ, by rw [← hρe, add_sub_cancel]⟩
  let θ : ℝ → ℝ := fun t => (log (w t)).im
  let θ' : ℝ → ℝ := fun t => (toC (γ' t) / toC (γ t - c)).im
  have hθ : ∀ t ∈ Icc 0 T, HasDerivAt θ (θ' t) t := by
    intro t ht
    have h1 := (hw t).clog_real (hslit t ht)
    have h2 : HasDerivAt θ (imCLM ((-toC (γ' t) / toC e) / w t)) t :=
      imCLM.hasFDerivAt.comp_hasDerivAt t h1
    have heq : (-toC (γ' t) / toC e) / w t = toC (γ' t) / toC (γ t - c) := by
      simp only [w, neg_div, div_neg, neg_neg, div_div_div_cancel_right₀ hLe]
    rw [heq, imCLM_apply] at h2
    exact h2
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope θ θ' hT
    (fun t ht => (hθ t ht).continuousAt.continuousWithinAt)
    (fun t ht => hθ t (Ioo_subset_Icc_self ht))
  have hθT : θ T = θ 0 := by simp only [θ, w, hper]
  rw [hθT, sub_self, zero_div] at hslope
  have hξI : ξ ∈ Icc 0 T := Ioo_subset_Icc_self hξ
  have hpos : 0 < normSq (toC (γ ξ - c)) := normSq_pos.mpr (toC_ne_zero (hz ξ hξI))
  have h2 : 0 < sgn * θ' ξ := by
    simp only [θ', im_toC_div_toC, ← mul_div_assoc]
    exact div_pos (hcross ξ hξI) hpos
  rw [hslope, mul_zero] at h2
  exact lt_irrefl _ h2

/-- **Angular hitting lemma for integral curves.** A periodic integral curve of `aut f`
lying in a set `U` on which `f` turns strictly in the sense `sgn` about `c` meets the open
ray from `c` in direction `e`. (The centre is automatically outside `U`.) -/
theorem exists_mem_ray_of_isIntegralCurve_of_cross {f : ℝ × ℝ → ℝ × ℝ}
    (c e : ℝ × ℝ) (he : e ≠ 0) (sgn : ℝ) {U : Set (ℝ × ℝ)}
    (hU : ∀ p ∈ U, 0 < sgn * cross (p - c) (f p))
    {γ : ℝ → ℝ × ℝ} (hγ : IsIntegralCurve γ (aut f)) {T : ℝ} (hT : 0 < T)
    (hper : γ T = γ 0) (hrange : range γ ⊆ U) :
    ∃ t ∈ Icc 0 T, ∃ ρ : ℝ, 0 < ρ ∧ γ t = c + ρ • e := by
  have hmem : ∀ t, γ t ∈ U := fun t => hrange ⟨t, rfl⟩
  refine exists_mem_ray_of_periodic_of_cross hT hγ hper c e he sgn ?_
    (fun t _ => hU _ (hmem t))
  intro t _ hc
  have := hU _ (hmem t)
  rw [hc, sub_self, cross_zero_left, mul_zero] at this
  exact lt_irrefl _ this

/-- **`hhit` from the angular condition.** If `f` turns strictly in the sense `sgn` about
`c` on `U`, and every point of the open ray from `c` in direction `e` that lies in `U` is
on the section window `σ '' J`, then every periodic integral curve lying in `U` meets the
window. This is the last clause of `BracketCert.tube`. -/
theorem hhit_of_angular {f : ℝ × ℝ → ℝ × ℝ} {σ : ℝ → ℝ × ℝ} {J : Set ℝ} {U : Set (ℝ × ℝ)}
    (c e : ℝ × ℝ) (he : e ≠ 0) (sgn : ℝ)
    (hU : ∀ p ∈ U, 0 < sgn * cross (p - c) (f p))
    (hray : ∀ ρ : ℝ, 0 < ρ → c + ρ • e ∈ U → ∃ w ∈ J, c + ρ • e = σ w) :
    ∀ γ' : ℝ → ℝ × ℝ, IsIntegralCurve γ' (aut f) → ∀ T' : ℝ, 0 < T' → γ' T' = γ' 0 →
      range γ' ⊆ U → ∃ s : ℝ, ∃ w ∈ J, γ' s = σ w := by
  intro γ' hγ' T' hT' hper hrange
  obtain ⟨t, -, ρ, hρ, ht⟩ :=
    exists_mem_ray_of_isIntegralCurve_of_cross c e he sgn hU hγ' hT' hper hrange
  obtain ⟨w, hw, hσ⟩ := hray ρ hρ (ht ▸ hrange ⟨t, rfl⟩)
  exact ⟨t, w, hw, ht.trans hσ⟩

end Angular
