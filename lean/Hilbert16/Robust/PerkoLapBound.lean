import Hilbert16.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-!
# Bounding late return laps by a transverse crossing
-/

namespace PerkoLapBound
open Set Filter
open scoped Topology

/-- If a lap survives past the tracking bracket, closeness to the reference
orbit forces a hit of the return section strictly before its first return.
The signed crossing can have either orientation. -/
theorem eventually_lap_le {u : ℕ → ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {d : ℕ → ℝ}
    {sectionSet : Set (ℝ × ℝ)} {xl xr ε : ℝ}
    (hl : 0 < xl) (hlr : xl ≤ xr) (hε : 0 < ε)
    (hsign : ((γ xl).1 < -ε ∧ ε < (γ xr).1) ∨
      (ε < (γ xl).1 ∧ (γ xr).1 < -ε))
    (hsec : ∀ t ∈ Icc xl xr, ∀ p : ℝ × ℝ,
      p.1 = 0 → dist p (γ t) < ε → p ∈ sectionSet)
    (hcont : ∀ n, xr < d n → ContinuousOn (u n) (Icc xl xr))
    (hno : ∀ n t, t ∈ Ioo 0 (d n) → u n t ∉ sectionSet)
    (htrack : ∀ᶠ n in atTop, xr < d n → ∀ t ∈ Icc xl xr, dist (u n t) (γ t) < ε) :
    ∀ᶠ n in atTop, d n ≤ xr := by
  have hlt : xl < xr := by
    refine lt_of_le_of_ne hlr ?_
    intro he
    subst xr
    rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith
  filter_upwards [htrack] with n hn
  by_contra! hd
  have hc : ContinuousOn (fun t => (u n t).1) (Icc xl xr) :=
    continuous_fst.comp_continuousOn (hcont n hd)
  have hdist (t : ℝ) (ht : t ∈ Icc xl xr) : |(u n t).1 - (γ t).1| < ε := by
    have hh := hn hd t ht
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hh
    exact hh.1
  have hleft := abs_lt.mp (hdist xl (left_mem_Icc.mpr hlt.le))
  have hright := abs_lt.mp (hdist xr (right_mem_Icc.mpr hlt.le))
  obtain ⟨t, ht, hzero⟩ : ∃ t ∈ Icc xl xr, (u n t).1 = 0 := by
    rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Icc hlt.le hc
        (show (0 : ℝ) ∈ Icc (u n xl).1 (u n xr).1 from ⟨by linarith, by linarith⟩)
    · exact intermediate_value_Icc' hlt.le hc
        (show (0 : ℝ) ∈ Icc (u n xr).1 (u n xl).1 from ⟨by linarith, by linarith⟩)
  exact hno n t ⟨hl.trans_le ht.1, ht.2.trans_lt hd⟩ (hsec t ht (u n t) hzero (hn hd t ht))

/-- A transversal crossing of the open unit vertical section gives a robust
bracket for tracking arcs on either side of the crossing time. -/
theorem exists_transverse_sign_window {γ : ℝ → ℝ × ℝ} {T p v : ℝ}
    (hγ : Continuous γ) (hTp : γ T = (0, p)) (hp : p ∈ Ioo 0 1)
    (hT : 0 < T) (hv : HasDerivAt (fun t => (γ t).1) v T) (hv₀ : v ≠ 0) :
    ∃ xl xr ε : ℝ, 0 < xl ∧ xl < T ∧ T < xr ∧ 0 < ε ∧
      (((γ xl).1 < -ε ∧ ε < (γ xr).1) ∨ (ε < (γ xl).1 ∧ (γ xr).1 < -ε)) ∧
      ∀ t ∈ Icc xl xr, ∀ q : ℝ × ℝ, q.1 = 0 → dist q (γ t) < ε →
        q ∈ {q | q.1 = 0 ∧ q.2 ∈ Ioo 0 1} := by
  let ρ := min p (1 - p) / 4
  have hρ : 0 < ρ := div_pos (lt_min hp.1 (sub_pos.mpr hp.2)) (by norm_num)
  have hρp : 4 * ρ ≤ p := by dsimp [ρ]; linarith [min_le_left p (1 - p)]
  have hρq : 4 * ρ ≤ 1 - p := by dsimp [ρ]; linarith [min_le_right p (1 - p)]
  have hy : Tendsto (fun t => (γ t).2) (𝓝 T) (𝓝 p) := by
    have hu := (continuous_snd.comp hγ).continuousAt (x := T)
    simpa [ContinuousAt, Function.comp_def, hTp] using hu
  obtain ⟨r, hr, hrprop⟩ := Metric.mem_nhds_iff.mp (hy (Metric.ball_mem_nhds _ hρ))
  let x := fun t => (γ t).1
  have hxT : x T = 0 := by simp [x, hTp]
  have hsl : Tendsto (slope x T) (𝓝[≠] T) (𝓝 v) := hv.tendsto_slope
  have hmul : {c : ℝ | 0 < c * v} ∈ 𝓝 v :=
    IsOpen.mem_nhds (isOpen_lt continuous_const (continuous_id.mul continuous_const))
      (mul_self_pos.mpr hv₀)
  obtain ⟨s, hs, hsprop⟩ := Metric.mem_nhdsWithin_iff.mp (hsl hmul)
  let η := min T (min r s) / 2
  have hη : 0 < η := div_pos (lt_min hT (lt_min hr hs)) (by norm_num)
  have hηT : η < T := by
    dsimp [η]
    linarith [min_le_left T (min r s)]
  have hηr : η < r := by
    dsimp [η]
    linarith [min_le_right T (min r s), min_le_left r s]
  have hηs : η < s := by
    dsimp [η]
    linarith [min_le_right T (min r s), min_le_right r s]
  have hyl : ∀ t ∈ Icc (T - η) (T + η), |(γ t).2 - p| < ρ := by
    intro t ht
    have htball : t ∈ Metric.ball T r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have hh := hrprop htball
    change dist (γ t).2 p < ρ at hh
    rw [Real.dist_eq] at hh
    exact hh
  have hpSlope (t : ℝ) (ht : |t - T| < s) (ht' : t ≠ T) :
      0 < slope x T t * v := by
    apply hsprop
    exact ⟨by simpa [Metric.mem_ball, Real.dist_eq] using ht, ht'⟩
  have hminus := hpSlope (T - η)
    (by rw [show T - η - T = -η by ring, abs_neg, abs_of_pos hη]; exact hηs)
    (by linarith)
  have hplus := hpSlope (T + η) (by rw [show T + η - T = η by ring, abs_of_pos hη]; exact hηs)
    (by linarith)
  rw [slope_def_field, hxT, sub_zero, show T - η - T = -η by ring] at hminus
  rw [slope_def_field, hxT, sub_zero, show T + η - T = η by ring] at hplus
  have hcross : x (T - η) < 0 ∧ 0 < x (T + η) ∨
      0 < x (T - η) ∧ x (T + η) < 0 := by
    rcases lt_or_gt_of_ne hv₀ with hn | hp'
    · right
      constructor
      · have h := neg_of_mul_pos_left hminus hn.le
        rcases div_neg_iff.mp h with h' | h'
        · exact h'.1
        · linarith [h'.2]
      · have h := neg_of_mul_pos_left hplus hn.le
        rcases div_neg_iff.mp h with h' | h'
        · linarith [h'.2]
        · exact h'.1
    · left
      constructor
      · have h := pos_of_mul_pos_left hminus hp'.le
        rcases div_pos_iff.mp h with h' | h'
        · linarith [h'.2]
        · exact h'.1
      · exact (div_pos_iff_of_pos_right hη).mp (pos_of_mul_pos_left hplus hp'.le)
  let ε := min ρ (min |x (T - η)| |x (T + η)|) / 2
  have habsL : 0 < |x (T - η)| := by
    exact abs_pos.mpr (hcross.elim (fun h => h.1.ne) (fun h => h.1.ne'))
  have habsR : 0 < |x (T + η)| := by
    exact abs_pos.mpr (hcross.elim (fun h => h.2.ne') (fun h => h.2.ne))
  have hε : 0 < ε := div_pos (lt_min hρ (lt_min habsL habsR)) (by norm_num)
  have hερ : ε ≤ ρ := by dsimp [ε]; linarith [min_le_left ρ (min |x (T - η)| |x (T + η)|)]
  have hεL : ε < |x (T - η)| := by
    dsimp [ε]
    linarith [min_le_right ρ (min |x (T - η)| |x (T + η)|), min_le_left |x (T - η)| |x (T + η)|]
  have hεR : ε < |x (T + η)| := by
    dsimp [ε]
    linarith [min_le_right ρ (min |x (T - η)| |x (T + η)|), min_le_right |x (T - η)| |x (T + η)|]
  refine ⟨T - η, T + η, ε, by linarith, by linarith, by linarith, hε, ?_, ?_⟩
  · change (x (T - η) < -ε ∧ ε < x (T + η)) ∨ (ε < x (T - η) ∧ x (T + η) < -ε)
    rcases hcross with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [abs_of_neg hl] at hεL
      rw [abs_of_pos hr] at hεR
      exact Or.inl ⟨by linarith, hεR⟩
    · rw [abs_of_pos hl] at hεL
      rw [abs_of_neg hr] at hεR
      exact Or.inr ⟨hεL, by linarith⟩
  · intro t ht q hq hdist
    have hcoord : |q.2 - (γ t).2| < ε := by
      rw [Prod.dist_eq, max_lt_iff] at hdist
      simpa only [Real.dist_eq] using hdist.2
    have hy₁ := abs_lt.mp (hyl t ht)
    have hy₂ := abs_lt.mp hcoord
    exact ⟨hq, by constructor <;> linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2]⟩

/-- Enlarging an eventual lap bound covers the finitely many early laps as well. -/
theorem exists_uniform_lap_bound {d : ℕ → ℝ} {L : ℝ}
    (h : ∀ᶠ n in atTop, d n ≤ L) : ∃ L' ≥ L, ∀ n, d n ≤ L' := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨B, hB⟩ := ((Set.finite_lt_nat N).image d).bddAbove
  refine ⟨max L B, le_max_left _ _, fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (le_max_left _ _)
  · exact (hB (mem_image_of_mem d (lt_of_not_ge hn))).trans (le_max_right _ _)

#print axioms exists_uniform_lap_bound
#print axioms eventually_lap_le
#print axioms exists_transverse_sign_window
end PerkoLapBound
