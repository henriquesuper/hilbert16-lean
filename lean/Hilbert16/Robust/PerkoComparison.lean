import Hilbert16.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Finite-time comparison of existing integral curves

A solution which starts sufficiently close to a reference solution stays close
throughout a given compact time interval, provided both curves exist there.
-/

namespace PerkoComparison

open Metric Set
open scoped NNReal Topology

/-- The tolerance for the starting points depends only on the reference
curve, the time interval, the vector field and the desired error.
No a priori spatial bound on the competing curve is required. -/
theorem exists_pos_forall_dist_lt_of_isIntegralCurveOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} (hf : LocallyLipschitz f) {γ : ℝ → E} {a b : ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ f) (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ψ : ℝ → E, IsIntegralCurveOn ψ (fun _ ↦ f) (Icc a b) →
      dist (ψ a) (γ a) < δ → ∀ t ∈ Icc a b, dist (ψ t) (γ t) < ε := by
  have hγc : ContinuousOn γ (Icc a b) := hγ.continuousOn
  obtain ⟨R, hR⟩ := isCompact_Icc.bddAbove_image
    (continuous_dist.comp_continuousOn (hγc.prodMk (continuousOn_const (c := (0 : E)))))
  have hγR (t : ℝ) (ht : t ∈ Icc a b) : dist (γ t) 0 ≤ R :=
    hR ⟨t, ht, rfl⟩
  let B := closedBall (0 : E) (R + ε)
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, LipschitzOnWith K f B :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall _ _) hf.locallyLipschitzOn
  let M := Real.exp ((K : ℝ) * (b - a))
  have hM : 0 < M := Real.exp_pos _
  refine ⟨ε / M, div_pos hε hM, ?_⟩
  intro ψ hψ hinit
  have hψc : ContinuousOn ψ (Icc a b) := hψ.continuousOn
  let S := Icc a b ∩ (fun t ↦ dist (ψ t) (γ t)) ⁻¹' Ici ε
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((continuous_dist.comp_continuousOn (hψc.prodMk hγc)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici)
    inter_subset_left
  intro t ht
  by_contra! hbad
  obtain ⟨u, hu, hmin⟩ := hSc.exists_isLeast (show S.Nonempty from ⟨t, ht, hbad⟩)
  have hu' : u ∈ Icc a b := hu.1
  have hsub : Icc a u ⊆ Icc a b := Icc_subset_Icc_right hu'.2
  have hbefore (v : ℝ) (hv : v ∈ Ico a u) : dist (ψ v) (γ v) < ε := by
    by_contra! hdist
    have hvS : v ∈ S := ⟨hsub (Ico_subset_Icc_self hv), hdist⟩
    exact (not_lt_of_ge (hmin hvS)) hv.2
  have hdist := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ ↦ f) (s := fun _ ↦ B) (a := a) (b := u)
    (fun _ _ ↦ hK)
    (hψc.mono hsub)
    (fun v hv ↦ (hψ v (hsub (Ico_subset_Icc_self hv))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨hv.1, hv.2.trans_le hu'.2⟩))
    (fun v hv ↦ mem_closedBall.mpr <|
      (dist_triangle (ψ v) (γ v) 0).trans <|
        (add_le_add (hbefore v hv).le (hγR v (hsub (Ico_subset_Icc_self hv)))).trans_eq
          (add_comm ε R))
    (hγc.mono hsub)
    (fun v hv ↦ (hγ v (hsub (Ico_subset_Icc_self hv))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨hv.1, hv.2.trans_le hu'.2⟩))
    (fun v hv ↦ mem_closedBall.mpr <|
      (hγR v (hsub (Ico_subset_Icc_self hv))).trans (le_add_of_nonneg_right hε.le))
    (le_refl (dist (ψ a) (γ a))) u ⟨hu'.1, le_rfl⟩
  have hmult : Real.exp ((K : ℝ) * (u - a)) ≤ M :=
    Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left (sub_le_sub_right hu'.2 _) K.coe_nonneg
  have hbound : dist (ψ u) (γ u) < ε := calc
    dist (ψ u) (γ u) ≤ dist (ψ a) (γ a) * Real.exp ((K : ℝ) * (u - a)) := hdist
    _ ≤ dist (ψ a) (γ a) * M := mul_le_mul_of_nonneg_left hmult dist_nonneg
    _ < ε := (lt_div_iff₀ hM).mp hinit
  exact (not_lt_of_ge hu.2) hbound

#print axioms exists_pos_forall_dist_lt_of_isIntegralCurveOn

end PerkoComparison
