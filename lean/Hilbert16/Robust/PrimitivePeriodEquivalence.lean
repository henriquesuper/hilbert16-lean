import Hilbert16.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.Monotone

/-!
# Equivalent presentations of periodic orbit images

For the unchanged `Hilbert16.Basic` at 2c5e8cf. The forward implication
uses uniqueness of integral curves of autonomous polynomial fields. In
the reverse direction, a nonzero initial velocity separates the positive
return times from zero; their infimum is then a return time.
-/

namespace PrimitivePeriodEquivalence

open Set Filter MvPolynomial
open scoped Topology

private theorem eval_contDiff (p : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ => eval ![q.1, q.2] p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ × ℝ => c))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    fin_cases i
    · simpa using hp.mul contDiff_fst
    · simpa using hp.mul contDiff_snd

private theorem field_locallyLipschitz (F : PlanarPolyVectorField) :
    LocallyLipschitz F.toFun :=
  (show ContDiff ℝ 1 F.toFun from
    (eval_contDiff F.P).prodMk (eval_contDiff F.Q)).locallyLipschitz

private theorem curve_continuous {F : PlanarPolyVectorField} {z : ℝ → ℝ × ℝ}
    (hz : IsIntegralCurve z F.vectorField) : Continuous z :=
  continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt

-- The equality set of two solutions is closed by continuity and open by
-- local uniqueness. Since time is connected, one agreement makes them equal.
private theorem curve_eq_of_agree {F : PlanarPolyVectorField} {u v : ℝ → ℝ × ℝ}
    (hu : IsIntegralCurve u F.vectorField) (hv : IsIntegralCurve v F.vectorField)
    {t₀ : ℝ} (heq : u t₀ = v t₀) : u = v := by
  let S : Set ℝ := {t | u t = v t}
  have hc : IsClosed S := isClosed_eq (curve_continuous hu) (curve_continuous hv)
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have ht' : u t = v t := ht
    obtain ⟨K, U, hU, hK⟩ := field_locallyLipschitz F (u t)
    have hum : ∀ᶠ s in 𝓝 t, u s ∈ U :=
      (hu t).continuousAt hU
    have hvm : ∀ᶠ s in 𝓝 t, v s ∈ U :=
      (hv t).continuousAt (ht' ▸ hU)
    exact ODE_solution_unique_of_eventually
      (v := F.vectorField) (s := fun _ => U) (K := K)
      (Eventually.of_forall fun _ => hK)
      (hum.mono fun s hs => ⟨hu s, hs⟩)
      (hvm.mono fun s hs => ⟨hv s, hs⟩) ht'
  have hS : S = univ := IsClopen.eq_univ ⟨hc, ho⟩ ⟨t₀, heq⟩
  funext t
  change t ∈ S
  rw [hS]
  exact mem_univ t

/-- A primitive return gives a global positive period and excludes constant curves. -/
theorem periodic_of_primitive {F : PlanarPolyVectorField} {z : ℝ → ℝ × ℝ} {T : ℝ}
    (h : F.IsPeriodicOrbit z T) :
    IsIntegralCurve z F.vectorField ∧ 0 < T ∧ Function.Periodic z T ∧
      (∃ s t : ℝ, z s ≠ z t) := by
  rcases h with ⟨hT, hz, hreturn, hmin⟩
  have hshift : IsIntegralCurve (fun t => z (t + T)) F.vectorField :=
    fun t => (hz (t + T)).comp_add_const t T
  have heq : (fun t => z (t + T)) = z :=
    curve_eq_of_agree hshift hz (t₀ := 0) (by simpa using hreturn)
  refine ⟨hz, hT, fun t => congrFun heq t, T / 2, 0, ?_⟩
  exact hmin _ (by linarith) (by linarith)

/-- A nonconstant global orbit with a positive period has a primitive return. -/
theorem exists_primitive_of_periodic {F : PlanarPolyVectorField} {z : ℝ → ℝ × ℝ}
    {P : ℝ} (hz : IsIntegralCurve z F.vectorField) (hP : 0 < P)
    (hp : Function.Periodic z P) (hn : ∃ s t : ℝ, z s ≠ z t) :
    ∃ T : ℝ, F.IsPeriodicOrbit z T := by
  have hv : F.toFun (z 0) ≠ 0 := by
    intro hv
    have hconst : IsIntegralCurve (fun _ : ℝ => z 0) F.vectorField := by
      intro t
      change HasDerivAt (fun _ : ℝ => z 0) (F.toFun (z 0)) t
      rw [hv]
      exact hasDerivAt_const t (z 0)
    have heq := curve_eq_of_agree hz hconst (t₀ := 0) rfl
    obtain ⟨s, t, hne⟩ := hn
    exact hne ((congrFun heq s).trans (congrFun heq t).symm)
  have hpunct : ∀ᶠ t in 𝓝[≠] (0 : ℝ), z t ≠ z 0 :=
    (hz 0).eventually_ne hv
  have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ≠ z 0 :=
    hpunct.filter_mono (nhdsWithin_mono _ fun _ hx => ne_of_gt hx)
  obtain ⟨ε, hε, hgap⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hright
  let R : Set ℝ := {t | z t = z 0}
  have hR : IsClosed R := isClosed_eq (curve_continuous hz) continuous_const
  let S : Set ℝ := Ici ε ∩ R
  have hclosed : IsClosed S := isClosed_Ici.inter hR
  have hret : z P = z 0 := by simpa using hp 0
  have hPε : ε ≤ P := le_of_not_gt fun h => hgap ⟨hP, h⟩ hret
  have hne : S.Nonempty := ⟨P, hPε, hret⟩
  have hbounded : BddBelow S := ⟨ε, fun _ ht => ht.1⟩
  have hT : sInf S ∈ S := hclosed.csInf_mem hne hbounded
  refine ⟨sInf S, hε.trans_le hT.1, hz, hT.2, ?_⟩
  intro t ht hlt hreturn
  by_cases hεt : ε ≤ t
  · exact (not_lt_of_ge (csInf_le hbounded (show t ∈ S from ⟨hεt, hreturn⟩))) hlt
  · exact hgap ⟨ht, lt_of_not_ge hεt⟩ hreturn

/-- An orbit image is unchanged when the primitive-return definition is
replaced by global periodicity with any positive period and nonconstancy. -/
theorem image_iff_periodic_nonconstant (F : PlanarPolyVectorField) (C : Set (ℝ × ℝ)) :
    (∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), F.IsPeriodicOrbit γ T ∧ C = range γ) ↔
    (∃ (z : ℝ → ℝ × ℝ) (P : ℝ),
      IsIntegralCurve z F.vectorField ∧ 0 < P ∧ Function.Periodic z P ∧
        (∃ s t : ℝ, z s ≠ z t) ∧ C = range z) := by
  constructor
  · rintro ⟨γ, T, h, hC⟩
    obtain ⟨hγ, hT, hp, hn⟩ := periodic_of_primitive h
    exact ⟨γ, T, hγ, hT, hp, hn, hC⟩
  · rintro ⟨z, P, hz, hP, hp, hn, hC⟩
    obtain ⟨T, hT⟩ := exists_primitive_of_periodic hz hP hp hn
    exact ⟨z, T, hT, hC⟩

#print axioms periodic_of_primitive
#print axioms exists_primitive_of_periodic
#print axioms image_iff_periodic_nonconstant

end PrimitivePeriodEquivalence
