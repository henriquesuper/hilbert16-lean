import Hilbert16.Robust.BracketIterates
import Hilbert16.Robust.PerkoHalfTrajectory
import Hilbert16.Robust.PerkoLapBound
import Hilbert16.Robust.PerkoLimitSet
import Hilbert16.Robust.PerkoLimitCycles

/-!
# Alpha and omega witnesses from certified transverse return arcs

The section crossing bounds each late lap in time. Uniform tracking then
identifies the entire accumulation set of the half-trajectory.
-/

open Set Filter Function PerkoLimitCycles
open scoped Topology

namespace PerkoCertifiedWitnesses

private theorem vertical_window_eq :
    verticalSection 0 '' yzWindow = {q : ℝ × ℝ | q.1 = 0 ∧ q.2 ∈ Ioo 0 1} := by
  ext q
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩
  · intro h
    exact ⟨q.2, h.2, Prod.ext h.1.symm rfl⟩

private theorem cluster_set_eq_of_transverse_laps
    {f : ℝ × ℝ → ℝ × ℝ} (hf : LocallyLipschitz f)
    {z Γ : ℝ → ℝ × ℝ} (hz : IsIntegralCurveOn z (aut f) (Ici 0))
    (hΓ : IsIntegralCurve Γ (aut f)) {T p : ℝ}
    (hT : 0 < T) (hper : Periodic Γ T) (hΓ₀ : Γ 0 = (0, p))
    (hp : p ∈ yzWindow) (htrans : (f (0, p)).1 ≠ 0)
    {s d : ℕ → ℝ} (hs₀ : s 0 = 0) (hst : Tendsto s atTop atTop)
    (hrec : ∀ n, s (n + 1) = s n + d n) (hd : ∀ n, 0 < d n)
    (hstart : Tendsto (fun n ↦ z (s n)) atTop (𝓝 (Γ 0)))
    (havoid : ∀ n t, t ∈ Ioo 0 (d n) → z (s n + t) ∉ verticalSection 0 '' yzWindow) :
    {q | MapClusterPt q atTop z} = range Γ := by
  have hs (n : ℕ) : 0 ≤ s n := by
    induction n with
    | zero => rw [hs₀]
    | succ n ih => rw [hrec]; exact add_nonneg ih (hd n).le
  have hΓT0 : Γ T = Γ 0 := by simpa only [zero_add] using hper 0
  have hΓT : Γ T = (0, p) := hΓT0.trans hΓ₀
  have hder : HasDerivAt (fun t ↦ (Γ t).1) ((f (0, p)).1) T := by
    have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := Γ T)).comp_hasDerivAt T (hΓ T)
    change HasDerivAt (fun t ↦ (Γ t).1) (f (Γ T)).1 T at hh
    simpa only [hΓT] using hh
  obtain ⟨xl, L, ε, hxl, hxT, hTL, hε, hsign, hwindow⟩ :=
    PerkoLapBound.exists_transverse_sign_window hΓ.continuous hΓT hp hT hder htrans
  have htrack (e : ℝ) (he : 0 < e) :
      ∀ᶠ n in atTop, ∀ t ∈ Icc 0 L, dist (z (s n + t)) (Γ t) < e :=
    PerkoHalfTrajectory.eventually_track_forward hf hz hΓ (Eventually.of_forall hs) hstart he
  have hwin : ∀ t ∈ Icc xl L, ∀ q : ℝ × ℝ, q.1 = 0 → dist q (Γ t) < ε →
      q ∈ verticalSection 0 '' yzWindow := by
    rw [vertical_window_eq]
    exact hwindow
  have hcont (n : ℕ) (_ : L < d n) :
      ContinuousOn (fun t ↦ z (s n + t)) (Icc xl L) := by
    apply hz.continuousOn.comp (continuous_const.add continuous_id).continuousOn
    intro t ht
    exact mem_Ici.mpr (add_nonneg (hs n) (hxl.le.trans ht.1))
  have hbd : ∀ᶠ n in atTop, d n ≤ L := PerkoLapBound.eventually_lap_le
    hxl (hxT.trans hTL).le hε hsign hwin hcont havoid
    ((htrack ε hε).mono fun _ hn _ t ht ↦ hn t ⟨hxl.le.trans ht.1, ht.2⟩)
  exact PerkoLimitSet.clusterSet_eq_range_of_tracking hΓ.continuous hT hTL.le hper
    hst hrec hbd htrack

private theorem section_tendsto {z Γ : ℝ → ℝ × ℝ} {s : ℕ → ℝ} {y : ℕ → ℝ} {p : ℝ}
    (hΓ₀ : Γ 0 = verticalSection 0 p) (hsec : ∀ n, z (s n) = verticalSection 0 (y n))
    (hy : Tendsto y atTop (𝓝 p)) :
    Tendsto (fun n ↦ z (s n)) atTop (𝓝 (Γ 0)) := by
  rw [hΓ₀]
  have hσ : Continuous (verticalSection 0) := continuous_const.prodMk continuous_id
  simpa only [Function.comp_def, hsec] using (hσ.continuousAt.tendsto.comp hy)

end PerkoCertifiedWitnesses

namespace BracketCert

variable {F : PlanarPolyVectorField} {a b : ℝ}
variable {Φ : LocalPoincareMap F.toFun (verticalSection 0) yzWindow a b}

/-- The certified cycle through the particular interior fixed point used for the iterates. -/
private theorem cycle_at_fixed_point (D : BracketCert Φ)
    (hf : LocallyLipschitz F.toFun) {p : ℝ} (hp : p ∈ Ioo a b) (hfix : Φ.P p = p) :
    ∃ Γ : ℝ → ℝ × ℝ, IsIntegralCurve Γ (aut F.toFun) ∧ Γ 0 = verticalSection 0 p ∧
      Periodic Γ (Φ.τ p) ∧ F.IsLimitCycle Γ (Φ.τ p) ∧
      range Γ ∩ (verticalSection 0 '' yzWindow) = {verticalSection 0 p} := by
  have hp' := Ioo_subset_Icc_self hp
  obtain ⟨Γ, hΓ, hArc, hper, himg⟩ := Φ.exists_cycle hp' hfix
  have hT := Φ.τ_pos p hp'
  have hΓ₀ : Γ 0 = verticalSection 0 p :=
    (hArc ⟨le_rfl, hT.le⟩).trans (Φ.init p hp')
  have hsec : range Γ ∩ (verticalSection 0 '' yzWindow) = {verticalSection 0 p} := by
    rw [himg]
    exact Φ.arc_inter_window hp' hfix
  obtain ⟨c, hc, hτc⟩ := D.τ_lb
  obtain ⟨U, hUo, hUsub, hUsec, hhit⟩ := D.tube p hp hfix
  refine ⟨Γ, hΓ, hΓ₀, hper, ⟨⟨hT, ?_, ?_, ?_⟩, U, hUo, himg ▸ hUsub, ?_⟩, hsec⟩
  · simpa only [aut_eq_vectorField] using hΓ
  · simpa only [zero_add] using hper 0
  · intro t ht htT he
    have hmem : Γ t ∈ verticalSection 0 '' yzWindow := by
      rw [he, hΓ₀]
      exact mem_image_of_mem _ (Φ.subset hp')
    rw [hArc ⟨ht.le, htT.le⟩] at hmem
    exact Φ.avoid p hp' t ⟨ht, htT⟩ hmem
  · intro γ' T' hper' hsub
    have hγ' : IsIntegralCurve γ' (aut F.toFun) := by
      simpa only [aut_eq_vectorField] using hper'.2.1
    exact Φ.isolation hf (injOn_verticalSection 0 yzWindow) D.strictMonoOn hc hτc
      D.unique hp' hfix hΓ hΓ₀ hUsec hhit hγ' hper'.1 hper'.2.2.1 hsub

private theorem start_outside_cycle {Γ : ℝ → ℝ × ℝ} {p : ℝ} (D : BracketCert Φ)
    (hp : p ∈ Ioo a b)
    (hsec : range Γ ∩ (verticalSection 0 '' yzWindow) = {verticalSection 0 p}) :
    verticalSection 0 a ∉ range Γ := by
  intro ha
  have haJ := Φ.subset (left_mem_Icc.mpr D.lt.le)
  have hmem : verticalSection 0 a ∈ range Γ ∩ (verticalSection 0 '' yzWindow) :=
    ⟨ha, mem_image_of_mem _ haJ⟩
  rw [hsec, mem_singleton_iff] at hmem
  exact hp.1.ne ((injOn_verticalSection 0 yzWindow) haJ (Φ.subset (Ioo_subset_Icc_self hp)) hmem)

/-- A contracting bracket with a transverse window gives a forward limit-set witness. -/
theorem exists_perko_omega (D : BracketCert Φ) (hf : LocallyLipschitz F.toFun)
    (htrans : ∀ y ∈ Icc a b, (F.toFun (0, y)).1 ≠ 0) {M : ℝ} (hM : M < 1)
    (hupper : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → Φ.P y - Φ.P x ≤ M * (y - x)) :
    ∃ p ∈ Ioo a b, ∃ (Γ : ℝ → ℝ × ℝ) (T : ℝ), F.IsLimitCycle Γ T ∧
      range Γ ∩ (verticalSection 0 '' yzWindow) = {verticalSection 0 p} ∧
      HasOmegaWitness F Γ := by
  obtain ⟨p, hp, hfix⟩ := D.exists_fixedPoint
  have hp' := Ioo_subset_Icc_self hp
  obtain ⟨Γ, hΓ, hΓ₀, hper, hlim, hsec⟩ := D.cycle_at_fixed_point hf hp hfix
  obtain ⟨hmem, hconv⟩ :=
    (D.return_iterates_tendsto hp hfix hM hupper).2.2.2 a (left_mem_Icc.mpr D.lt.le)
  let y (n : ℕ) := Φ.P^[n] a
  have hnext (n : ℕ) : Φ.P (y n) = y (n + 1) := (iterate_succ_apply' Φ.P n a).symm
  obtain ⟨z, s, hz, hs₀, hst, hrec, hzs, harc⟩ := D.exists_forward_half_trajectory hmem hnext
  have hstart := PerkoCertifiedWitnesses.section_tendsto hΓ₀ hzs hconv
  have havoid (n : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 (Φ.τ (y n))) :
      z (s n + t) ∉ verticalSection 0 '' yzWindow := by
    rw [harc n t (Ioo_subset_Icc_self ht)]
    exact Φ.avoid _ (hmem n) t ht
  have heq := PerkoCertifiedWitnesses.cluster_set_eq_of_transverse_laps hf hz hΓ
    hlim.1.1 hper hΓ₀ (Φ.subset hp') (htrans p hp') hs₀ hst hrec
    (fun n ↦ Φ.τ_pos _ (hmem n)) hstart havoid
  refine ⟨p, hp, Γ, Φ.τ p, hlim, hsec, z, ?_, ?_, heq⟩
  · simpa only [aut_eq_vectorField] using hz
  · have hz₀ : z 0 = verticalSection 0 a := by
      simpa only [hs₀, y, iterate_zero_apply] using hzs 0
    rw [hz₀]
    exact D.start_outside_cycle hp hsec

/-- An expanding bracket with a transverse window gives a backward limit-set witness. -/
theorem exists_perko_alpha (D : BracketCert Φ) (hf : LocallyLipschitz F.toFun)
    (htrans : ∀ y ∈ Icc a b, (F.toFun (0, y)).1 ≠ 0) {m : ℝ} (hm : 1 < m)
    (hlower : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → m * (y - x) ≤ Φ.P y - Φ.P x) :
    ∃ p ∈ Ioo a b, ∃ (Γ : ℝ → ℝ × ℝ) (T : ℝ), F.IsLimitCycle Γ T ∧
      range Γ ∩ (verticalSection 0 '' yzWindow) = {verticalSection 0 p} ∧
      HasAlphaWitness F Γ := by
  obtain ⟨p, hp, hfix⟩ := D.exists_fixedPoint
  have hp' := Ioo_subset_Icc_self hp
  obtain ⟨Γ, hΓ, hΓ₀, hper, hlim, hsec⟩ := D.cycle_at_fixed_point hf hp hfix
  obtain ⟨Q, _, hQright, _, _, _, _, hiter⟩ :=
    D.exists_inverse_iterates_tendsto hp hfix hm hlower
  obtain ⟨hmem, hconv⟩ := hiter a (left_mem_Icc.mpr D.lt.le)
  have hQ := rightInvOn_bracket_of_subset_image (D.bracket_subset_return_image hp hfix hm hlower)
    hQright
  let y (n : ℕ) := Q^[n] a
  have hprev (n : ℕ) : Φ.P (y (n + 1)) = y n := by
    change Φ.P (Q^[n + 1] a) = Q^[n] a
    rw [iterate_succ_apply']
    exact hQ (hmem n)
  obtain ⟨z, s, hz, hs₀, hst, hrec, hzs, harc⟩ := D.exists_backward_half_trajectory hmem hprev
  let zr (t : ℝ) := z (-t)
  let Γr (t : ℝ) := Γ (-t)
  let fr (q : ℝ × ℝ) := -F.toFun q
  have hfr : LocallyLipschitz fr := isometry_neg.lipschitzWith.locallyLipschitz.comp hf
  have hzmaps : MapsTo (fun t : ℝ ↦ 0 - t) (Ici 0) (Iic 0) :=
    fun t ht ↦ mem_Iic.mpr (sub_nonpos.mpr ht)
  have hzr : IsIntegralCurveOn zr (aut fr) (Ici 0) := by
    simpa only [zero_sub, zr, fr] using PerkoHalfTrajectory.reverse_time hz hzmaps
  have hΓmaps : MapsTo (fun t : ℝ ↦ 0 - t) univ univ := fun _ _ ↦ mem_univ _
  have hΓr : IsIntegralCurve Γr (aut fr) := by
    apply isIntegralCurveOn_univ.mp
    simpa only [zero_sub, Γr, fr] using
      PerkoHalfTrajectory.reverse_time (hΓ.isIntegralCurveOn univ) hΓmaps
  have hΓr₀ : Γr 0 = verticalSection 0 p := by simpa only [Γr, neg_zero] using hΓ₀
  have hperr : Periodic Γr (Φ.τ p) := by
    intro t
    change Γ (-(t + Φ.τ p)) = Γ (-t)
    have h := hper (-(t + Φ.τ p))
    change Γ (-(t + Φ.τ p) + Φ.τ p) = _ at h
    rw [show -(t + Φ.τ p) + Φ.τ p = -t by ring] at h
    exact h.symm
  have hstart := PerkoCertifiedWitnesses.section_tendsto hΓr₀ hzs hconv
  have havoid (n : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 (Φ.τ (y (n + 1)))) :
      zr (s n + t) ∉ verticalSection 0 '' yzWindow := by
    have hu : Φ.τ (y (n + 1)) - t ∈ Ioo 0 (Φ.τ (y (n + 1))) :=
      ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
    have ht' : -(s n + t) = -(s (n + 1)) + (Φ.τ (y (n + 1)) - t) := by
      linarith [hrec n]
    change z (-(s n + t)) ∉ verticalSection 0 '' yzWindow
    rw [ht', harc n _ (Ioo_subset_Icc_self hu)]
    exact Φ.avoid _ (hmem (n + 1)) _ hu
  have htr : (fr (0, p)).1 ≠ 0 := neg_ne_zero.mpr (htrans p hp')
  have heq := PerkoCertifiedWitnesses.cluster_set_eq_of_transverse_laps hfr hzr hΓr
    hlim.1.1 hperr hΓr₀ (Φ.subset hp') htr hs₀ hst hrec
    (fun n ↦ Φ.τ_pos _ (hmem (n + 1))) hstart havoid
  have hrange : range Γr = range Γ := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨-t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨-t, by simp [Γr]⟩
  have hlimset : alphaLimit z = range Γ := by
    rw [← hrange, ← heq]
    ext x
    exact (PerkoLimitSet.mapClusterPt_neg_atTop_iff).symm
  refine ⟨p, hp, Γ, Φ.τ p, hlim, hsec, z, ?_, ?_, hlimset⟩
  · simpa only [aut_eq_vectorField] using hz
  · have hz₀ : z 0 = verticalSection 0 a := by
      simpa only [hs₀, neg_zero, y, iterate_zero_apply] using hzs 0
    rw [hz₀]
    exact D.start_outside_cycle hp hsec

#print axioms exists_perko_omega
#print axioms exists_perko_alpha

end BracketCert
