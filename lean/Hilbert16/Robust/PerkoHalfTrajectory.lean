import Hilbert16.LocalPoincare
import Hilbert16.Robust.PerkoGlue
import Hilbert16.Robust.PerkoComparison

/-!
# Half-trajectories of certified return arcs

The expanding return map covers the bracket, so backward iterates can
be realized by reversing certified forward arcs.
-/

open Set Filter
open scoped Topology

namespace BracketCert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → E} {σ : ℝ → E} {J : Set ℝ} {a b : ℝ}
variable {Φ : LocalPoincareMap f σ J a b}

/-- An expanding return map covers the entire certified bracket. -/
theorem bracket_subset_return_image (D : BracketCert Φ) {p m : ℝ}
    (hp : p ∈ Ioo a b) (hfix : Φ.P p = p) (hm : 1 < m)
    (hlower : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → m * (y - x) ≤ Φ.P y - Φ.P x) :
    Icc a b ⊆ Φ.P '' Icc a b := by
  have hp' := Ioo_subset_Icc_self hp
  have ha : Φ.P a < a := by
    have h := hlower a (left_mem_Icc.mpr D.lt.le) p hp' hp.1
    rw [hfix] at h
    have hlt : p - a < m * (p - a) := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hm (sub_pos.mpr hp.1)
    linarith
  have hb : b < Φ.P b := by
    have h := hlower p hp' b (right_mem_Icc.mpr D.lt.le) hp.2
    rw [hfix] at h
    have hlt : b - p < m * (b - p) := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hm (sub_pos.mpr hp.2)
    linarith
  intro x hx
  exact intermediate_value_Icc D.lt.le D.continuousOn
    ⟨ha.le.trans hx.1, hx.2.trans hb.le⟩

/-- Restrict a right inverse on the image to the covered bracket. -/
theorem rightInvOn_bracket_of_subset_image {Q : ℝ → ℝ}
    (hcover : Icc a b ⊆ Φ.P '' Icc a b)
    (hQ : Set.RightInvOn Q Φ.P (Φ.P '' Icc a b)) : Set.RightInvOn Q Φ.P (Icc a b) :=
  fun _ hx ↦ hQ (hcover hx)

end BracketCert

namespace PerkoHalfTrajectory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine changes of time on autonomous solution arcs. -/
theorem affine_time {f : E → E} {z : ℝ → E} {A B : Set ℝ} {c k : ℝ}
    (hz : IsIntegralCurveOn z (aut f) B)
    (hm : MapsTo (fun t : ℝ ↦ c + k * t) A B) :
    IsIntegralCurveOn (fun t ↦ z (c + k * t)) (aut fun x ↦ k • f x) A := by
  intro t ht
  have hlin : HasDerivWithinAt (fun s : ℝ ↦ c + k * s) k A t := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id t).const_mul k).const_add c).hasDerivWithinAt
  change HasDerivWithinAt (fun s ↦ z (c + k * s)) (k • f (z (c + k * t))) A t
  exact HasDerivWithinAt.scomp (h := fun s : ℝ ↦ c + k * s) (t' := B)
    t (hz _ (hm ht)) hlin hm

/-- Reverse time, negating the autonomous field. -/
theorem reverse_time {f : E → E} {z : ℝ → E} {A B : Set ℝ} {c : ℝ}
    (hz : IsIntegralCurveOn z (aut f) B)
    (hm : MapsTo (fun t : ℝ ↦ c - t) A B) :
    IsIntegralCurveOn (fun t ↦ z (c - t)) (aut fun x ↦ -f x) A := by
  have hm' : MapsTo (fun t : ℝ ↦ c + (-1) * t) A B := by simpa [sub_eq_add_neg] using hm
  simpa [sub_eq_add_neg] using affine_time hz hm'

end PerkoHalfTrajectory

#print axioms BracketCert.bracket_subset_return_image
#print axioms BracketCert.rightInvOn_bracket_of_subset_image
#print axioms PerkoHalfTrajectory.affine_time
#print axioms PerkoHalfTrajectory.reverse_time

namespace BracketCert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → E} {σ : ℝ → E} {J : Set ℝ} {a b : ℝ}
variable {Φ : LocalPoincareMap f σ J a b}

/-- Realize a sequence of forward return coordinates as a positive half-trajectory. -/
theorem exists_forward_half_trajectory (D : BracketCert Φ) {y : ℕ → ℝ}
    (hy : ∀ n, y n ∈ Icc a b) (hnext : ∀ n, Φ.P (y n) = y (n + 1)) :
    ∃ (z : ℝ → E) (s : ℕ → ℝ),
      IsIntegralCurveOn z (aut f) (Ici 0) ∧ s 0 = 0 ∧ Tendsto s atTop atTop ∧
      (∀ n, s (n + 1) = s n + Φ.τ (y n)) ∧
      (∀ n, z (s n) = σ (y n)) ∧
      ∀ n, ∀ t ∈ Icc 0 (Φ.τ (y n)), z (s n + t) = Φ.orbit (y n) t := by
  obtain ⟨c, hc, hlower⟩ := D.τ_lb
  have hjoin (n : ℕ) : Φ.orbit (y n) (Φ.τ (y n)) = Φ.orbit (y (n + 1)) 0 := by
    rw [Φ.ret _ (hy n), hnext n, Φ.init _ (hy (n + 1))]
  obtain ⟨z, s, hz, hs₀, hst, hrec, harc⟩ := PerkoGlue.exists_glued_forward hc
    (fun n ↦ hlower _ (hy n)) (fun n ↦ Φ.solves _ (hy n)) hjoin
  refine ⟨z, s, hz, hs₀, hst, hrec, ?_, harc⟩
  intro n
  have h := harc n 0 ⟨le_rfl, (Φ.τ_pos _ (hy n)).le⟩
  simpa only [add_zero, Φ.init _ (hy n)] using h

/-- Realize predecessor coordinates as a negative half-trajectory of the original field. -/
theorem exists_backward_half_trajectory (D : BracketCert Φ) {y : ℕ → ℝ}
    (hy : ∀ n, y n ∈ Icc a b) (hprev : ∀ n, Φ.P (y (n + 1)) = y n) :
    ∃ (z : ℝ → E) (s : ℕ → ℝ),
      IsIntegralCurveOn z (aut f) (Iic 0) ∧ s 0 = 0 ∧ Tendsto s atTop atTop ∧
      (∀ n, s (n + 1) = s n + Φ.τ (y (n + 1))) ∧
      (∀ n, z (-s n) = σ (y n)) ∧
      ∀ n, ∀ t ∈ Icc 0 (Φ.τ (y (n + 1))),
        z (-(s (n + 1)) + t) = Φ.orbit (y (n + 1)) t := by
  obtain ⟨c, hc, hlower⟩ := D.τ_lb
  let d (n : ℕ) := Φ.τ (y (n + 1))
  let A (n : ℕ) (t : ℝ) := Φ.orbit (y (n + 1)) (d n - t)
  have hA (n : ℕ) : IsIntegralCurveOn (A n) (aut fun x ↦ -f x) (Icc 0 (d n)) := by
    apply PerkoHalfTrajectory.reverse_time (Φ.solves _ (hy (n + 1)))
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hinit (n : ℕ) : A n 0 = σ (y n) := by
    dsimp [A, d]
    rw [sub_zero, Φ.ret _ (hy (n + 1)), hprev n]
  have hjoin (n : ℕ) : A n (d n) = A (n + 1) 0 := by
    rw [hinit]
    dsimp [A, d]
    rw [sub_self, Φ.init _ (hy (n + 1))]
  obtain ⟨w, s, hw, hs₀, hst, hrec, harc⟩ := PerkoGlue.exists_glued_forward hc
    (fun n ↦ hlower _ (hy (n + 1))) hA hjoin
  have hmaps : MapsTo (fun t : ℝ ↦ 0 - t) (Iic 0) (Ici 0) :=
    fun _ ht ↦ mem_Ici.mpr (sub_nonneg.mpr ht)
  have hz := PerkoHalfTrajectory.reverse_time hw hmaps
  refine ⟨fun t ↦ w (-t), s, ?_, hs₀, hst, hrec, ?_, ?_⟩
  · simpa only [zero_sub, neg_neg] using hz
  · intro n
    have h := harc n 0 ⟨le_rfl, (Φ.τ_pos _ (hy (n + 1))).le⟩
    simpa only [neg_neg, add_zero, hinit] using h
  · intro n t ht
    have h := harc n (d n - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    have hs : s n + (d n - t) = - (-(s (n + 1)) + t) := by linarith [hrec n]
    have ht' : d n - (d n - t) = t := by ring
    rw [hs] at h
    simpa only [A, ht'] using h

end BracketCert

#print axioms BracketCert.exists_forward_half_trajectory
#print axioms BracketCert.exists_backward_half_trajectory

namespace PerkoHalfTrajectory

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {f : E → E} {z Γ : ℝ → E} {s : ℕ → ℝ} {L : ℝ}

/-- Compare a forward half-trajectory, restarted at section times, over a fixed lap. -/
theorem eventually_track_forward (hf : LocallyLipschitz f)
    (hz : IsIntegralCurveOn z (aut f) (Ici 0)) (hΓ : IsIntegralCurve Γ (aut f))
    (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (hstart : Tendsto (fun n ↦ z (s n)) atTop (𝓝 (Γ 0))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 L, dist (z (s n + t)) (Γ t) < ε := by
  obtain ⟨δ, hδ, htrack⟩ :=
    PerkoComparison.exists_pos_forall_dist_lt_of_isIntegralCurveOn hf
      (hΓ.isIntegralCurveOn (Icc 0 L)) hε
  filter_upwards [hs, Metric.tendsto_nhds.mp hstart δ hδ] with n hn hnear
  have hmaps : MapsTo (fun t : ℝ ↦ s n + 1 * t) (Icc 0 L) (Ici 0) := by
    intro t ht
    exact mem_Ici.mpr (by simpa only [one_mul] using add_nonneg hn ht.1)
  have hshift : IsIntegralCurveOn (fun t ↦ z (s n + t)) (aut f) (Icc 0 L) := by
    simpa only [one_mul, one_smul] using affine_time hz hmaps
  exact htrack _ hshift (by simpa only [add_zero] using hnear)

/-- Compare a backward half-trajectory over a fixed lap, reversing both curves. -/
theorem eventually_track_backward (hf : LocallyLipschitz f)
    (hz : IsIntegralCurveOn z (aut f) (Iic 0)) (hΓ : IsIntegralCurve Γ (aut f))
    (hs : ∀ᶠ n in atTop, s n ≤ 0)
    (hstart : Tendsto (fun n ↦ z (s n)) atTop (𝓝 (Γ 0))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 L, dist (z (s n - t)) (Γ (-t)) < ε := by
  have hf' : LocallyLipschitz (fun x ↦ -f x) :=
    isometry_neg.lipschitzWith.locallyLipschitz.comp hf
  have hmapsΓ : MapsTo (fun t : ℝ ↦ 0 - t) (Icc 0 L) univ := fun _ _ ↦ mem_univ _
  have hrevΓ : IsIntegralCurveOn (fun t ↦ Γ (0 - t)) (aut fun x ↦ -f x) (Icc 0 L) :=
    reverse_time (hΓ.isIntegralCurveOn univ) hmapsΓ
  obtain ⟨δ, hδ, htrack⟩ :=
    PerkoComparison.exists_pos_forall_dist_lt_of_isIntegralCurveOn hf' hrevΓ hε
  filter_upwards [hs, Metric.tendsto_nhds.mp hstart δ hδ] with n hn hnear
  have hmaps : MapsTo (fun t : ℝ ↦ s n - t) (Icc 0 L) (Iic 0) :=
    fun t ht ↦ mem_Iic.mpr ((sub_le_self _ ht.1).trans hn)
  have hshift := reverse_time hz hmaps
  simpa only [zero_sub] using htrack _ hshift (by simpa only [sub_zero] using hnear)

end PerkoHalfTrajectory

#print axioms PerkoHalfTrajectory.eventually_track_forward
#print axioms PerkoHalfTrajectory.eventually_track_backward
