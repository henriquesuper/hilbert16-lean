import Hilbert16.Basic
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Limit sets from finite-time tracking between section hits

Repeated tracking of a periodic reference orbit on a fixed time interval
supports both inclusions for the forward limit set, if the tracking intervals
cover a tail and each is long enough to see one entire reference period.
-/

namespace PerkoLimitSet

open Filter Set
open scoped Topology

/-- Every time at or after the N-th section hit is in one of the later laps. -/
private theorem exists_mem_lap {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {N : ℕ} {x : ℝ} (hx : s N ≤ x) :
    ∃ n ≥ N, x ∈ Ico (s n) (s (n + 1)) := by
  classical
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hs.eventually_gt_atTop x)
  have hex : ∃ k : ℕ, x < s (N + k) := ⟨M, hM _ (by omega)⟩
  have hfind := Nat.find_spec hex
  cases hk : Nat.find hex with
  | zero =>
    rw [hk, Nat.add_zero] at hfind
    exact (not_lt_of_ge hx hfind).elim
  | succ k =>
    have hlt : k < Nat.find hex := by rw [hk]; omega
    have hleft : s (N + k) ≤ x := le_of_not_gt (Nat.find_min hex hlt)
    rw [hk] at hfind
    exact ⟨N + k, by omega, hleft, hfind⟩

/-- The forward limit set equals the entire reference orbit. The lower
inclusion samples each reference phase after each hit. The upper inclusion
uses eventual coverage by the tracked intervals. -/
theorem clusterSet_eq_range_of_tracking {E : Type*} [MetricSpace E]
    {z Γ : ℝ → E} (hΓ : Continuous Γ) {T L : ℝ}
    (hT : 0 < T) (hTL : T ≤ L) (hper : Function.Periodic Γ T)
    {s d : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hstep : ∀ n, s (n + 1) = s n + d n)
    (hdL : ∀ᶠ n in atTop, d n ≤ L)
    (htrack : ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ t ∈ Icc 0 L, dist (z (s n + t)) (Γ t) < ε) :
    {p | MapClusterPt p atTop z} = range Γ := by
  have hΓI : Γ '' Icc 0 T = range Γ := by simpa using hper.image_Icc hT 0
  have hclosed : IsClosed (range Γ) := hΓI ▸ (isCompact_Icc.image hΓ).isClosed
  apply Subset.antisymm
  · intro p hp
    have hp' : MapClusterPt p atTop z := hp
    rw [← hclosed.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have he := half_pos hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hdL.and (htrack (ε / 2) he))
    have hf : ∃ᶠ x : ℝ in atTop, dist p (z x) < ε / 2 ∧ s N ≤ x :=
      ((hp'.frequently <| Metric.ball_mem_nhds p he).and_eventually
        (eventually_ge_atTop (s N))).mono fun x hx ↦ ⟨by simpa [dist_comm] using hx.1, hx.2⟩
    obtain ⟨x, hx, hxN⟩ := hf.exists
    obtain ⟨n, hn, hxn⟩ := exists_mem_lap hs hxN
    obtain ⟨hdn, htr⟩ := hN n hn
    have ht : x - s n ∈ Icc 0 L := by
      refine ⟨sub_nonneg.mpr hxn.1, ?_⟩
      have hu := hxn.2
      rw [hstep] at hu
      exact (sub_lt_iff_lt_add'.mpr hu).le.trans hdn
    have hnear := htr (x - s n) ht
    rw [add_sub_cancel] at hnear
    refine ⟨Γ (x - s n), mem_range_self _, ?_⟩
    exact (dist_triangle p (z x) _).trans_lt (by linarith)
  · intro p hp
    rw [← hΓI] at hp
    obtain ⟨θ, hθ, rfl⟩ := hp
    have hθL : θ ∈ Icc 0 L := ⟨hθ.1, hθ.2.trans hTL⟩
    have hsample : Tendsto (fun n : ℕ ↦ s n + θ) atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right hθ.1) hs
    have hlimit : Tendsto (fun n : ℕ ↦ z (s n + θ)) atTop (𝓝 (Γ θ)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      exact (htrack ε hε).mono fun _ h ↦ h θ hθL
    exact MapClusterPt.of_comp hsample hlimit.mapClusterPt

/-- Negating time identifies the forward limit set of the reversed curve
with the backward limit set of the original curve. -/
theorem mapClusterPt_neg_atTop_iff {E : Type*} [TopologicalSpace E]
    {z : ℝ → E} {p : E} :
    MapClusterPt p atTop (fun t ↦ z (-t)) ↔ MapClusterPt p atBot z := by
  constructor
  · exact MapClusterPt.of_comp tendsto_neg_atTop_atBot
  · intro h
    apply MapClusterPt.of_comp (φ := fun t : ℝ ↦ -t) tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using h

#print axioms clusterSet_eq_range_of_tracking
#print axioms mapClusterPt_neg_atTop_iff

end PerkoLimitSet
