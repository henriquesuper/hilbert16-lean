import Hilbert16.Robust.PerkoComparison
import Hilbert16.Robust.PerkoLapBound
import Hilbert16.LocalPoincare

/-! # Capturing a transversal section hit from an open neighbourhood -/

open Set Function Metric

namespace MeetsSection

/-- Nearby global solutions also cross the interior of a transverse bracket. -/
private theorem exists_capture_radius {f : ℝ × ℝ → ℝ × ℝ} (hf : LocallyLipschitz f)
    {γ : ℝ → ℝ × ℝ} (hγ : IsIntegralCurve γ (aut f)) {a b p T : ℝ}
    (hp : p ∈ Ioo a b) (hT : 0 < T) (hγT : γ T = (0, p))
    (htrans : (f (0, p)).1 ≠ 0) :
    ∃ δ > 0, ∀ ψ : ℝ → ℝ × ℝ, IsIntegralCurve ψ (aut f) →
      dist (ψ 0) (γ 0) < δ → ∃ t : ℝ, ∃ y ∈ Ioo a b, ψ t = verticalSection 0 y := by
  have hab : 0 < b - a := sub_pos.mpr (hp.1.trans hp.2)
  let A (q : ℝ × ℝ) : ℝ × ℝ := (q.1, (q.2 - a) / (b - a))
  have hA : Continuous A :=
    continuous_fst.prodMk ((continuous_snd.sub continuous_const).div_const _)
  have hTp : (A ∘ γ) T = (0, (p - a) / (b - a)) := by simp [A, hγT]
  have hp' : (p - a) / (b - a) ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨div_pos (sub_pos.mpr hp.1) hab, (div_lt_one hab).mpr (sub_lt_sub_right hp.2 _)⟩
  have hder : HasDerivAt (fun t ↦ ((A ∘ γ) t).1) ((f (0, p)).1) T := by
    have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ T)).comp_hasDerivAt T (hγ T)
    change HasDerivAt (fun t ↦ (γ t).1) (f (γ T)).1 T at hh
    rw [hγT] at hh
    exact hh
  obtain ⟨l, r, ε, hl, hlT, hTr, hε, hsign, hwindow⟩ :=
    PerkoLapBound.exists_transverse_sign_window (hA.comp hγ.continuous) hTp hp' hT hder htrans
  have hlr := hlT.le.trans hTr.le
  let e := min ε (ε * (b - a))
  have he : 0 < e := lt_min hε (mul_pos hε hab)
  obtain ⟨δ, hδ, htrack⟩ := PerkoComparison.exists_pos_forall_dist_lt_of_isIntegralCurveOn hf
    (hγ.isIntegralCurveOn (Icc 0 r)) he
  refine ⟨δ, hδ, fun ψ hψ hinit ↦ ?_⟩
  have hclose (t : ℝ) (ht : t ∈ Icc l r) : dist (ψ t) (γ t) < e :=
    htrack ψ (hψ.isIntegralCurveOn _) hinit t ⟨hl.le.trans ht.1, ht.2⟩
  have hx (t : ℝ) (ht : t ∈ Icc l r) : |(ψ t).1 - (γ t).1| < ε := by
    have hd := hclose t ht
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hd
    exact hd.1.trans_le (min_le_left _ _)
  have hleft := abs_lt.mp (hx l (left_mem_Icc.mpr hlr))
  have hright := abs_lt.mp (hx r (right_mem_Icc.mpr hlr))
  have hcont : ContinuousOn (fun t ↦ (ψ t).1) (Icc l r) :=
    (continuous_fst.comp hψ.continuous).continuousOn
  obtain ⟨t, ht, hz⟩ : ∃ t ∈ Icc l r, (ψ t).1 = 0 := by
    change (γ l).1 < -ε ∧ ε < (γ r).1 ∨ ε < (γ l).1 ∧ (γ r).1 < -ε at hsign
    rcases hsign with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact intermediate_value_Icc hlr hcont
        (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc (ψ l).1 (ψ r).1)
    · exact intermediate_value_Icc' hlr hcont
        (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc (ψ r).1 (ψ l).1)
  have haclose : dist (A (ψ t)) ((A ∘ γ) t) < ε := by
    change dist (A (ψ t)) (A (γ t)) < ε
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa only [A, Real.dist_eq] using hx t ht, ?_⟩
    have hd := hclose t ht
    rw [Prod.dist_eq, max_lt_iff] at hd
    simp only [A, Real.dist_eq] at hd ⊢
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hab]
    exact (div_lt_iff₀ hab).mpr (hd.2.trans_le (min_le_right _ _))
  have hy := (hwindow t ht (A (ψ t)) hz haclose).2
  change ((ψ t).2 - a) / (b - a) ∈ Ioo (0 : ℝ) 1 at hy
  refine ⟨t, (ψ t).2, ⟨?_, ?_⟩, Prod.ext hz rfl⟩
  · linarith [(div_pos_iff_of_pos_right hab).mp hy.1]
  · linarith [(div_lt_one hab).mp hy.2]

/-- Near a periodic reference orbit, every global solution crosses the certified bracket. -/
theorem exists_open_capture {f : ℝ × ℝ → ℝ × ℝ} (hf : LocallyLipschitz f)
    {γ : ℝ → ℝ × ℝ} (hγ : IsIntegralCurve γ (aut f)) {a b p T : ℝ}
    (hp : p ∈ Ioo a b) (hT : 0 < T) (hper : Periodic γ T) (hγ₀ : γ 0 = (0, p))
    (htrans : (f (0, p)).1 ≠ 0) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
      ∀ ψ : ℝ → ℝ × ℝ, IsIntegralCurve ψ (aut f) → (range ψ ∩ U).Nonempty →
        ∃ t : ℝ, ∃ y ∈ Ioo a b, ψ t = verticalSection 0 y := by
  have hrad (s : ℝ) : ∃ δ > 0, ∀ ψ : ℝ → ℝ × ℝ, IsIntegralCurve ψ (aut f) →
      dist (ψ 0) (γ s) < δ → ∃ t : ℝ, ∃ y ∈ Ioo a b, ψ t = verticalSection 0 y := by
    have hshift := isIntegralCurve_aut_comp_add hγ s
    let n : ℤ := ⌊s / T⌋ + 1
    have htime : 0 < (n : ℝ) * T - s := by
      have hn : s / T < (n : ℝ) := by
        simp [n]
      linarith [(div_lt_iff₀ hT).mp hn]
    have hit : γ ((n : ℝ) * T - s + s) = (0, p) := by
      rw [sub_add_cancel]
      simpa [zsmul_eq_mul, hγ₀] using hper.zsmul n 0
    obtain ⟨δ, hδ, hc⟩ := exists_capture_radius hf hshift hp htime hit htrans
    exact ⟨δ, hδ, by simpa only [Function.comp_apply, zero_add] using hc⟩
  choose δ hδ hc using hrad
  refine ⟨⋃ s : ℝ, ball (γ s) (δ s), isOpen_iUnion (fun _ ↦ isOpen_ball), ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact mem_iUnion.mpr ⟨s, mem_ball_self (hδ s)⟩
  · rintro ψ hψ ⟨q, ⟨u, rfl⟩, hU⟩
    obtain ⟨s, hs⟩ := mem_iUnion.mp hU
    obtain ⟨t, y, hy, ht⟩ := hc s _ (isIntegralCurve_aut_comp_add hψ u)
      (by simpa only [Function.comp_apply, zero_add] using mem_ball.mp hs)
    exact ⟨t + u, y, hy, ht⟩

end MeetsSection
