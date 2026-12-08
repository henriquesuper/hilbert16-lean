import Hilbert16.Robust.MeetsSection
import Hilbert16.Robust.MeetsLimitCycles
import Hilbert16.Robust.BracketIterates
import Hilbert16.Robust.PerkoHalfTrajectory

/-! # Meeting isolation for a certified transverse bracket -/

open Set Filter Function MeetsImpliesContains
open scoped Topology

namespace BracketCert

variable {F : PlanarPolyVectorField} {a b : ℝ}
variable {Φ : LocalPoincareMap F.toFun (verticalSection 0) yzWindow a b}

/-- If a global curve agrees initially with a half-trajectory, it contains
the half-trajectory's nonnegative-time section hits and their limit when its range is closed. -/
private theorem mem_closed_range_of_hits
    {f : ℝ × ℝ → ℝ × ℝ} {ψ z : ℝ → ℝ × ℝ} (hf : LocallyLipschitz f)
    (hψ : IsIntegralCurve ψ (aut f)) (hz : IsIntegralCurveOn z (aut f) (Ici 0))
    (h₀ : ψ 0 = z 0) (hclosed : IsClosed (range ψ))
    {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) {y : ℕ → ℝ} {p : ℝ}
    (hsec : ∀ n, z (s n) = verticalSection 0 (y n)) (hy : Tendsto y atTop (𝓝 p)) :
    verticalSection 0 p ∈ range ψ := by
  have hσ : Continuous (verticalSection 0) := continuous_const.prodMk continuous_id
  apply hclosed.mem_of_tendsto (hσ.continuousAt.tendsto.comp hy)
  apply Eventually.of_forall
  intro n
  have hEq := hψ.eqOn_shift_of_arc hf
    (hz.mono (fun _ (ht : _ ∈ Icc 0 (s n)) ↦ ht.1)) (t₀ := 0) h₀
  exact ⟨s n, by simpa only [Function.comp_apply, add_zero, hsec n] using hEq _ ⟨hs n, le_rfl⟩⟩

/-- Any closed-range global solution crossing the bracket contains the fixed point. -/
private theorem fixedPoint_mem_closed_range (D : BracketCert Φ)
    (hf : LocallyLipschitz F.toFun) {ψ : ℝ → ℝ × ℝ}
    (hψ : IsIntegralCurve ψ (aut F.toFun)) (hclosed : IsClosed (range ψ))
    {w p : ℝ} (hw : w ∈ Icc a b) (hp : p ∈ Ioo a b) (hfix : Φ.P p = p)
    (hinit : ψ 0 = verticalSection 0 w) :
    verticalSection 0 p ∈ range ψ := by
  obtain ⟨m, M, -, hcase, hdd⟩ := D.divDiff
  rcases hcase with hM | hm
  · obtain ⟨hmem, hconv⟩ := (D.return_iterates_tendsto hp hfix hM
      (fun x hx y hy hxy ↦ (hdd x hx y hy hxy).2)).2.2.2 w hw
    have hnext (n : ℕ) : Φ.P (Φ.P^[n] w) = Φ.P^[n + 1] w :=
      (iterate_succ_apply' Φ.P n w).symm
    obtain ⟨z, s, hz, hs₀, -, hrec, hsec, -⟩ := D.exists_forward_half_trajectory hmem hnext
    have hs (n : ℕ) : 0 ≤ s n := by
      induction n with
      | zero => rw [hs₀]
      | succ n ih => rw [hrec]; exact add_nonneg ih (Φ.τ_pos _ (hmem n)).le
    have hz₀ : z 0 = verticalSection 0 w := by
      simpa only [hs₀, iterate_zero_apply] using hsec 0
    exact mem_closed_range_of_hits hf hψ hz (hinit.trans hz₀.symm) hclosed hs hsec hconv
  · have hlower x hx y hy hxy := (hdd x hx y hy hxy).1
    obtain ⟨Q, -, hQright, -, -, -, -, hiter⟩ :=
      D.exists_inverse_iterates_tendsto hp hfix hm hlower
    obtain ⟨hmem, hconv⟩ := hiter w hw
    have hQ := rightInvOn_bracket_of_subset_image
      (D.bracket_subset_return_image hp hfix hm hlower) hQright
    have hprev (n : ℕ) : Φ.P (Q^[n + 1] w) = Q^[n] w := by
      rw [iterate_succ_apply']
      exact hQ (hmem n)
    obtain ⟨z, s, hz, hs₀, -, hrec, hsec, -⟩ := D.exists_backward_half_trajectory hmem hprev
    have hs (n : ℕ) : 0 ≤ s n := by
      induction n with
      | zero => rw [hs₀]
      | succ n ih => rw [hrec]; exact add_nonneg ih (Φ.τ_pos _ (hmem (n + 1))).le
    have hz₀ : z 0 = verticalSection 0 w := by
      simpa only [hs₀, neg_zero, iterate_zero_apply] using hsec 0
    have hf' := isometry_neg.lipschitzWith.locallyLipschitz.comp hf
    have hmaps : MapsTo (fun t : ℝ ↦ 0 - t) (Ici 0) (Iic 0) :=
      fun _ ht ↦ mem_Iic.mpr (sub_nonpos.mpr ht)
    have hzr := PerkoHalfTrajectory.reverse_time hz hmaps
    have hψr := PerkoHalfTrajectory.reverse_time (hψ.isIntegralCurveOn univ)
      (c := 0) (A := univ) (fun _ _ ↦ mem_univ _)
    rw [isIntegralCurveOn_univ] at hψr
    have hr : range (fun t : ℝ ↦ ψ (0 - t)) = range ψ := by
      ext q
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨0 - t, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨-t, by simp⟩
    rw [← hr]
    exact mem_closed_range_of_hits hf' hψr hzr (by simpa using hinit.trans hz₀.symm)
      (hr.symm ▸ hclosed) hs (by simpa only [zero_sub] using hsec) hconv

/-- A certified bracket with a transverse fixed point gives meeting isolation. -/
theorem exists_meets_cycle (D : BracketCert Φ) (hf : LocallyLipschitz F.toFun)
    (htrans : ∀ p ∈ Icc a b, (F.toFun (0, p)).1 ≠ 0) :
    ∃ p ∈ Ioo a b, ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsLimitCycleMeets F γ T ∧
      range γ ∩ (verticalSection 0 '' yzWindow) = {verticalSection 0 p} := by
  obtain ⟨p, hp, hfix⟩ := D.exists_fixedPoint
  have hp' := Ioo_subset_Icc_self hp
  obtain ⟨γ, hγ, harc, hper, hrange⟩ := Φ.exists_cycle hp' hfix
  have hT := Φ.τ_pos p hp'
  have hγ₀ : γ 0 = verticalSection 0 p := (harc ⟨le_rfl, hT.le⟩).trans (Φ.init p hp')
  obtain ⟨U, hU, hsub, hhit⟩ :=
    MeetsSection.exists_open_capture hf hγ hp hT hper hγ₀ (htrans p hp')
  refine ⟨p, hp, γ, Φ.τ p, ⟨⟨hT, hγ, ?_, ?_⟩, U, hU, hsub, ?_⟩, ?_⟩
  · simpa only [Function.comp_apply, zero_add] using hper 0
  · intro t ht htT he
    have hmem : γ t ∈ verticalSection 0 '' yzWindow := by
      rw [he, hγ₀]
      exact mem_image_of_mem _ (Φ.subset hp')
    rw [harc ⟨ht.le, htT.le⟩] at hmem
    exact Φ.avoid p hp' t ⟨ht, htT⟩ hmem
  · intro ψ T' hψ hmeets
    have hψsol : IsIntegralCurve ψ (aut F.toFun) := hψ.2.1
    obtain ⟨s, w, hw, hs⟩ := hhit ψ hψsol hmeets
    have hψper : Periodic ψ T' := by
      have heq := IsIntegralCurve.eq_of_locallyLipschitz hf
        (isIntegralCurve_aut_comp_add hψsol T') hψsol (t₀ := 0)
        (by simpa only [Function.comp_apply, zero_add] using hψ.2.2.1)
      exact congrFun heq
    have hψrange : ψ '' Icc 0 T' = range ψ := by simpa using hψper.image_Icc hψ.1 0
    have hclosed : IsClosed (range ψ) :=
      hψrange ▸ (isCompact_Icc.image hψsol.continuous).isClosed
    have hshift := isIntegralCurve_aut_comp_add hψsol s
    have hshift_range : range (fun t ↦ ψ (t + s)) = range ψ := by
      ext q
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t + s, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t - s, by simp⟩
    have hmem := D.fixedPoint_mem_closed_range hf hshift (hshift_range.symm ▸ hclosed)
      (Ioo_subset_Icc_self hw) hp hfix (by simpa only [Function.comp_apply, zero_add] using hs)
    change verticalSection 0 p ∈ range (fun t ↦ ψ (t + s)) at hmem
    rw [hshift_range] at hmem
    obtain ⟨u, hu⟩ := hmem
    have heq := IsIntegralCurve.eq_of_locallyLipschitz hf
      (isIntegralCurve_aut_comp_add hψsol u) hγ (t₀ := 0)
      (by simpa only [Function.comp_apply, zero_add, hγ₀] using hu)
    ext q
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t - u, by simpa using (congrFun heq (t - u)).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t + u, congrFun heq t⟩
  · rw [hrange]
    exact Φ.arc_inter_window hp' hfix

end BracketCert

#print axioms BracketCert.exists_meets_cycle
