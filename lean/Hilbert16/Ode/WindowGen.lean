/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Poincare
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# General window lemma for divided differences (milestone M6, cycle 4)

`window_divDiff` (`Hilbert16.Ode.PairBasic`) needs `b₂ = b₅ = 0`: on the section `x = 0` the
field's second component vanishes, so the crossing-time difference only enters at second order.
On a level section `u₁ = w` of a general (conjugated) quadratic field this fails. This file proves
the exact first-order replacement (spec: `notes/c4_measure.md` §4.3, on a private branch).

Two solutions `Γ₁, Γ₂` cross the level `u₁ = w` at times `s₁, s₂` in a time interval
`T = [t₁, t₂]`. On `T` the first solution stays in a set `B` where `F₁ < 0`. With
`D(t) = (Γ₂ t − Γ₁ t)/ε`, the divided difference of the crossing values is

  `[P] = ((Γ₂ s₂).2 − (Γ₁ s₁).2)/ε = D₂(s₂) − ρ · D₁(s₂)`,  `ρ = F₂(Γ₁ ξ')/F₁(Γ₁ ξ)`,

with `ξ, ξ' ∈ T`, by the mean value theorem on the two coordinates of `Γ₁`. There is no `O(ε)`
term. So `[P] ∈ I₂ − R · I₁` for any enclosures `I₁, I₂` of `D` on `T` and `R` of `F₂/F₁` on `B`.

## Main results (no `sorry`)

* `exists_eq_mul_sub_of_hasDerivWithinAt`: mean value theorem on `Icc` for derivatives within the
  interval, for any order of the two points.
* `windowGen`: the window lemma above.
* `windowGen_example`: a small exact instance (`f(x, y) = (−1, x)`), where the lemma gives
  `[P] ∈ [19/10, 21/10]` and the true value is `41/20`.
-/

open Set

namespace H16Num

/-- **Mean value theorem on `Icc`** with derivatives within the interval, for any order of the
two points `u, v`. -/
theorem exists_eq_mul_sub_of_hasDerivWithinAt {g g' : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hg : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt g (g' t) (Icc t₁ t₂) t)
    {u v : ℝ} (hu : u ∈ Icc t₁ t₂) (hv : v ∈ Icc t₁ t₂) :
    ∃ ξ ∈ Icc t₁ t₂, g v - g u = g' ξ * (v - u) := by
  have key : ∀ {a b : ℝ}, a ∈ Icc t₁ t₂ → b ∈ Icc t₁ t₂ → a < b →
      ∃ ξ ∈ Icc t₁ t₂, g b - g a = g' ξ * (b - a) := by
    intro a b ha hb hab
    have hsub : Icc a b ⊆ Icc t₁ t₂ := Icc_subset_Icc ha.1 hb.2
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope g g' hab
      (fun t ht => ((hg t (hsub ht)).continuousWithinAt).mono hsub)
      (fun t ht => (hg t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt ha.1 ht.1) (lt_of_lt_of_le ht.2 hb.2)))
    refine ⟨ξ, hsub (Ioo_subset_Icc_self hξ), ?_⟩
    rw [e, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  rcases lt_trichotomy u v with h | rfl | h
  · exact key hu hv h
  · exact ⟨u, hu, by ring⟩
  · obtain ⟨ξ, hξ, e⟩ := key hv hu h
    exact ⟨ξ, hξ, by linarith⟩

/-- **General window lemma** (first-order exact, by the mean value theorem). Two solutions cross
the level `u₁ = w` at `s₁, s₂ ∈ [t₁, t₂]`; on `[t₁, t₂]` the first one stays in `B`, where
`F₁ < 0`. Then the divided difference of the crossing values is `d₂ − ρ · d₁`, with `(d₁, d₂)` a
value of `(Γ₂ − Γ₁)/ε` on `[t₁, t₂]` and `ρ` a value of `F₂/F₁` on `B`. -/
theorem windowGen {f : ℝ × ℝ → ℝ × ℝ} {Γ₁ Γ₂ : ℝ → ℝ × ℝ} {t₁ t₂ w ε : ℝ} (hε : ε ≠ 0)
    (h₁ : IsIntegralCurveOn Γ₁ (aut f) (Icc t₁ t₂))
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc t₁ t₂) (hs₂ : s₂ ∈ Icc t₁ t₂)
    (hx₁ : (Γ₁ s₁).1 = w) (hx₂ : (Γ₂ s₂).1 = w)
    {B : Set (ℝ × ℝ)} (hB : ∀ t ∈ Icc t₁ t₂, Γ₁ t ∈ B) (hF₁ : ∀ q ∈ B, (f q).1 < 0)
    {I₁ I₂ R : Set ℝ}
    (hD : ∀ t ∈ Icc t₁ t₂, ((Γ₂ t).1 - (Γ₁ t).1) / ε ∈ I₁ ∧ ((Γ₂ t).2 - (Γ₁ t).2) / ε ∈ I₂)
    (hR : ∀ q ∈ B, ∀ q' ∈ B, (f q').2 / (f q).1 ∈ R) :
    ∃ d₁ ∈ I₁, ∃ d₂ ∈ I₂, ∃ ρ ∈ R, ((Γ₂ s₂).2 - (Γ₁ s₁).2) / ε = d₂ - ρ * d₁ := by
  have hx : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt (fun t => (Γ₁ t).1) (f (Γ₁ t)).1 (Icc t₁ t₂) t :=
    fun t ht => by
      have := (hasFDerivAt_fst (𝕜 := ℝ) (p := Γ₁ t)).comp_hasDerivWithinAt t (h₁ t ht)
      simpa [Function.comp_def, aut] using this
  have hy : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt (fun t => (Γ₁ t).2) (f (Γ₁ t)).2 (Icc t₁ t₂) t :=
    fun t ht => by
      have := (hasFDerivAt_snd (𝕜 := ℝ) (p := Γ₁ t)).comp_hasDerivWithinAt t (h₁ t ht)
      simpa [Function.comp_def, aut] using this
  obtain ⟨ξ, hξ, e₁⟩ := exists_eq_mul_sub_of_hasDerivWithinAt hx hs₁ hs₂
  obtain ⟨ξ', hξ', e₂⟩ := exists_eq_mul_sub_of_hasDerivWithinAt hy hs₁ hs₂
  have hF : (f (Γ₁ ξ)).1 ≠ 0 := (hF₁ _ (hB ξ hξ)).ne
  obtain ⟨hD₁, hD₂⟩ := hD s₂ hs₂
  refine ⟨_, hD₁, _, hD₂, _, hR _ (hB ξ hξ) _ (hB ξ' hξ'), ?_⟩
  -- the crossing-time difference, from the first coordinate
  have hs : s₂ - s₁ = -((Γ₂ s₂).1 - (Γ₁ s₂).1) / (f (Γ₁ ξ)).1 := by
    field_simp
    linarith [e₁, hx₁, hx₂]
  have split : (Γ₂ s₂).2 - (Γ₁ s₁).2 = ((Γ₂ s₂).2 - (Γ₁ s₂).2) + ((Γ₁ s₂).2 - (Γ₁ s₁).2) := by
    ring
  rw [split, e₂, hs]
  field_simp
  ring

/-! ### A small exact instance -/

/-- The example field `f(x, y) = (−1, x)`. -/
def wgF (q : ℝ × ℝ) : ℝ × ℝ := (-1, q.1)

/-- Solution from `(1, 0)`. -/
noncomputable def wgΓ₁ (t : ℝ) : ℝ × ℝ := (1 - t, t - t ^ 2 / 2)

/-- Solution from `(11/10, 1/10)`. -/
noncomputable def wgΓ₂ (t : ℝ) : ℝ × ℝ := (11 / 10 - t, 1 / 10 + 11 / 10 * t - t ^ 2 / 2)

theorem wgΓ₁_isIntegralCurve : IsIntegralCurveOn wgΓ₁ (aut wgF) (Icc 1 (11 / 10)) := by
  intro t _
  have h : HasDerivAt wgΓ₁ ((-1 : ℝ), 1 - t) t := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h2 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - t) t := by
      have := (hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)
      convert this using 1
      norm_num
    exact h1.prodMk h2
  simpa [aut, wgF, wgΓ₁] using h.hasDerivWithinAt

/-- **Sanity instance of `windowGen`.** Crossings of `x = 0` at `s₁ = 1`, `s₂ = 11/10`
(`ε = 1/10`); the true divided difference is `((Γ₂ s₂).2 − (Γ₁ s₁).2)/ε = 41/20`. The lemma,
with `D = (1, 1 + t)` on `[1, 11/10]` and `ρ = −x ∈ [0, 1/10]` on `B = {x ∈ [−1/10, 0]}`, gives
`[19/10, 21/10]`. -/
theorem windowGen_example :
    19 / 10 ≤ ((wgΓ₂ (11 / 10)).2 - (wgΓ₁ 1).2) / (1 / 10) ∧
      ((wgΓ₂ (11 / 10)).2 - (wgΓ₁ 1).2) / (1 / 10) ≤ 21 / 10 := by
  obtain ⟨d₁, hd₁, d₂, hd₂, ρ, hρ, e⟩ :=
    windowGen (f := wgF) (Γ₁ := wgΓ₁) (Γ₂ := wgΓ₂) (ε := 1 / 10) (w := 0)
      (B := {q | q.1 ∈ Icc (-1 / 10) 0})
      (I₁ := {1}) (I₂ := Icc 2 (21 / 10)) (R := Icc 0 (1 / 10))
      (by norm_num) wgΓ₁_isIntegralCurve
      (s₁ := 1) (s₂ := 11 / 10) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
      (by simp [wgΓ₁]) (by simp [wgΓ₂])
      (fun t ht => ⟨by simp [wgΓ₁]; linarith [ht.2], by simp [wgΓ₁]; linarith [ht.1]⟩)
      (fun q _ => by simp [wgF])
      (fun t ht => ⟨by simp [wgΓ₁, wgΓ₂]; ring,
        ⟨by simp only [wgΓ₁, wgΓ₂]; ring_nf; linarith [ht.1],
         by simp only [wgΓ₁, wgΓ₂]; ring_nf; linarith [ht.2]⟩⟩)
      (fun q hq q' hq' => ⟨by simp [wgF]; linarith [hq'.2], by simp [wgF]; linarith [hq'.1]⟩)
  rw [e]
  rw [mem_singleton_iff] at hd₁
  subst hd₁
  constructor <;> nlinarith [hd₂.1, hd₂.2, hρ.1, hρ.2]

/-- The exact value, for comparison with `windowGen_example`. -/
theorem windowGen_example_exact :
    ((wgΓ₂ (11 / 10)).2 - (wgΓ₁ 1).2) / (1 / 10) = 41 / 20 := by
  simp only [wgΓ₁, wgΓ₂]; norm_num

end H16Num
