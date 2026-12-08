import Hilbert16.LocalPoincare
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence of return coordinates on a certified bracket

A contracting return map preserves the bracket. An expanding return map
covers it, and the inverse preserves the bracket and contracts.
-/

namespace BracketCert

open Set Function Filter
open scoped Topology

private theorem inward_of_contracts {g : ℝ → ℝ} {a b p k : ℝ}
    (hp : p ∈ Icc a b) (hfix : g p = p) (hmono : StrictMonoOn g (Icc a b))
    (hk : k < 1) (hstep : ∀ x ∈ Icc a b, dist (g x) p ≤ k * dist x p) :
    (∀ x ∈ Icc a b, x < p → g x ∈ Ioo x p) ∧
      (∀ x ∈ Icc a b, p < x → g x ∈ Ioo p x) ∧ MapsTo g (Icc a b) (Icc a b) := by
  have left_side (x : ℝ) (hx : x ∈ Icc a b) (hxp : x < p) : g x ∈ Ioo x p := by
    have hg : g x < p := by simpa only [hfix] using hmono hx hp hxp
    have h := hstep x hx
    simp only [Real.dist_eq, abs_of_neg (sub_neg.mpr hg),
      abs_of_neg (sub_neg.mpr hxp), neg_sub] at h
    have hlt : k * (p - x) < p - x := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hk (sub_pos.mpr hxp)
    exact ⟨by linarith, hg⟩
  have right_side (x : ℝ) (hx : x ∈ Icc a b) (hpx : p < x) : g x ∈ Ioo p x := by
    have hg : p < g x := by simpa only [hfix] using hmono hp hx hpx
    have h := hstep x hx
    simp only [Real.dist_eq, abs_of_pos (sub_pos.mpr hg),
      abs_of_pos (sub_pos.mpr hpx)] at h
    have hlt : k * (x - p) < x - p := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hk (sub_pos.mpr hpx)
    exact ⟨hg, by linarith⟩
  refine ⟨left_side, right_side, ?_⟩
  intro x hx
  rcases lt_trichotomy x p with hxp | rfl | hpx
  · have hg := left_side x hx hxp
    exact ⟨hx.1.trans hg.1.le, hg.2.le.trans hp.2⟩
  · rw [hfix]
    exact hp
  · have hg := right_side x hx hpx
    exact ⟨hp.1.trans hg.1.le, hg.2.le.trans hx.2⟩

private theorem iterate_tendsto_of_contracts {g : ℝ → ℝ} {a b p k : ℝ}
    (hmap : MapsTo g (Icc a b) (Icc a b)) (hk₀ : 0 ≤ k) (hk₁ : k < 1)
    (hstep : ∀ x ∈ Icc a b, dist (g x) p ≤ k * dist x p)
    {x : ℝ} (hx : x ∈ Icc a b) :
    (∀ n : ℕ, g^[n] x ∈ Icc a b) ∧ Tendsto (fun n : ℕ ↦ g^[n] x) atTop (𝓝 p) := by
  have hmem (n : ℕ) : g^[n] x ∈ Icc a b := (hmap.iterate n) hx
  refine ⟨hmem, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hbound (n : ℕ) : dist (g^[n] x) p ≤ k ^ n * dist x p := by
    apply le_geom hk₀ n
    intro j _
    rw [iterate_succ_apply']
    exact hstep _ (hmem j)
  apply squeeze_zero (fun _ ↦ dist_nonneg) hbound
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hk₀ hk₁).mul_const (dist x p)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → E} {σ : ℝ → E} {J : Set ℝ} {a b : ℝ}
variable {Φ : LocalPoincareMap f σ J a b}

/-- With an upper slope bound below one, the iterates stay in the bracket and converge. -/
theorem return_iterates_tendsto (D : BracketCert Φ) {p M : ℝ}
    (hp : p ∈ Ioo a b) (hfix : Φ.P p = p) (hM₁ : M < 1)
    (hupper : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → Φ.P y - Φ.P x ≤ M * (y - x)) :
    MapsTo Φ.P (Icc a b) (Icc a b) ∧
      (∀ x ∈ Icc a b, x < p → Φ.P x ∈ Ioo x p) ∧
      (∀ x ∈ Icc a b, p < x → Φ.P x ∈ Ioo p x) ∧
      ∀ x ∈ Icc a b,
        (∀ n : ℕ, Φ.P^[n] x ∈ Icc a b) ∧ Tendsto (fun n : ℕ ↦ Φ.P^[n] x) atTop (𝓝 p) := by
  have hp' := Ioo_subset_Icc_self hp
  have ha := left_mem_Icc.mpr D.lt.le
  have hb := right_mem_Icc.mpr D.lt.le
  have hM₀ : 0 ≤ M := by
    have hpos := sub_pos.mpr (D.strictMonoOn ha hb D.lt)
    have hmul := hpos.trans_le (hupper a ha b hb D.lt)
    exact (pos_of_mul_pos_left hmul (sub_nonneg.mpr D.lt.le)).le
  have hstep (x : ℝ) (hx : x ∈ Icc a b) : dist (Φ.P x) p ≤ M * dist x p := by
    rcases lt_trichotomy x p with hxp | rfl | hpx
    · have hg : Φ.P x < p := by simpa only [hfix] using D.strictMonoOn hx hp' hxp
      simpa only [Real.dist_eq, abs_of_neg (sub_neg.mpr hg),
        abs_of_neg (sub_neg.mpr hxp), neg_sub, hfix] using hupper x hx p hp' hxp
    · simp [hfix]
    · have hg : p < Φ.P x := by simpa only [hfix] using D.strictMonoOn hp' hx hpx
      simpa only [Real.dist_eq, abs_of_pos (sub_pos.mpr hg),
        abs_of_pos (sub_pos.mpr hpx), hfix] using hupper p hp' x hx hpx
  obtain ⟨hl, hr, hmap⟩ := inward_of_contracts hp' hfix D.strictMonoOn hM₁ hstep
  exact ⟨hmap, hl, hr, fun _ hx ↦ iterate_tendsto_of_contracts hmap hM₀ hM₁ hstep hx⟩

/-- In the expanding case the inverse is defined on the image and contracts on the bracket. -/
theorem exists_inverse_iterates_tendsto (D : BracketCert Φ) {p m : ℝ}
    (hp : p ∈ Ioo a b) (hfix : Φ.P p = p) (hm : 1 < m)
    (hlower : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → m * (y - x) ≤ Φ.P y - Φ.P x) :
    ∃ Q : ℝ → ℝ,
      LeftInvOn Q Φ.P (Icc a b) ∧ RightInvOn Q Φ.P (Φ.P '' Icc a b) ∧
      MapsTo Q (Icc a b) (Icc a b) ∧ Q p = p ∧
      (∀ x ∈ Icc a b, x < p → Q x ∈ Ioo x p) ∧
      (∀ x ∈ Icc a b, p < x → Q x ∈ Ioo p x) ∧
      ∀ x ∈ Icc a b,
        (∀ n : ℕ, Q^[n] x ∈ Icc a b) ∧ Tendsto (fun n : ℕ ↦ Q^[n] x) atTop (𝓝 p) := by
  have hp' := Ioo_subset_Icc_self hp
  have hm₀ : 0 < m := zero_lt_one.trans hm
  have ha' : Φ.P a < a := by
    have h := hlower a (left_mem_Icc.mpr D.lt.le) p hp' hp.1
    rw [hfix] at h
    have hlt : p - a < m * (p - a) := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hm (sub_pos.mpr hp.1)
    linarith
  have hb' : b < Φ.P b := by
    have h := hlower p hp' b (right_mem_Icc.mpr D.lt.le) hp.2
    rw [hfix] at h
    have hlt : b - p < m * (b - p) := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hm (sub_pos.mpr hp.2)
    linarith
  have hsub : Icc a b ⊆ Φ.P '' Icc a b := by
    intro x hx
    exact intermediate_value_Icc D.lt.le D.continuousOn
      ⟨ha'.le.trans hx.1, hx.2.trans hb'.le⟩
  let Q := invFunOn Φ.P (Icc a b)
  have hinv (x : ℝ) (hx : x ∈ Φ.P '' Icc a b) : Q x ∈ Icc a b ∧ Φ.P (Q x) = x :=
    invFunOn_pos hx
  have hleft : LeftInvOn Q Φ.P (Icc a b) := by
    intro x hx
    have h := hinv (Φ.P x) (mem_image_of_mem Φ.P hx)
    exact D.strictMonoOn.injOn h.1 hx h.2
  have hright : RightInvOn Q Φ.P (Φ.P '' Icc a b) := fun x hx ↦ (hinv x hx).2
  have hmap : MapsTo Q (Icc a b) (Icc a b) := fun x hx ↦ (hinv x (hsub hx)).1
  have hQp : Q p = p := by simpa only [hfix] using hleft hp'
  have hmono : StrictMonoOn Q (Icc a b) := by
    intro x hx y hy hxy
    by_contra! h
    have hh := D.strictMonoOn.monotoneOn (hmap hy) (hmap hx) h
    rw [hright (hsub hy), hright (hsub hx)] at hh
    exact (not_le_of_gt hxy) hh
  have hdist (x : ℝ) (hx : x ∈ Icc a b) : m * dist (Q x) p ≤ dist x p := by
    have hret := hright (hsub hx)
    rcases lt_trichotomy x p with hxp | rfl | hpx
    · have hg : Q x < p := by simpa only [hQp] using hmono hx hp' hxp
      simpa only [Real.dist_eq, abs_of_neg (sub_neg.mpr hg),
        abs_of_neg (sub_neg.mpr hxp), neg_sub, hfix, hret] using
        hlower (Q x) (hmap hx) p hp' hg
    · simp [hQp]
    · have hg : p < Q x := by simpa only [hQp] using hmono hp' hx hpx
      simpa only [Real.dist_eq, abs_of_pos (sub_pos.mpr hg),
        abs_of_pos (sub_pos.mpr hpx), hfix, hret] using hlower p hp' (Q x) (hmap hx) hg
  have hstep (x : ℝ) (hx : x ∈ Icc a b) : dist (Q x) p ≤ m⁻¹ * dist x p := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hm₀).mpr (by simpa only [mul_comm] using hdist x hx)
  have hk₁ : m⁻¹ < 1 := (inv_lt_one₀ hm₀).mpr hm
  obtain ⟨hl, hr, _⟩ := inward_of_contracts hp' hQp hmono hk₁ hstep
  exact ⟨Q, hleft, hright, hmap, hQp, hl, hr, fun _ hx ↦
    iterate_tendsto_of_contracts hmap (inv_nonneg.mpr hm₀.le) hk₁ hstep hx⟩

#print axioms return_iterates_tendsto
#print axioms exists_inverse_iterates_tendsto

end BracketCert
