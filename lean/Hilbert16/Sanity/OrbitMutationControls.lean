import Hilbert16.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Controls for primitive return and counting orbit images

This file imports the unchanged Hilbert16.Basic at commit 2c5e8cf.
-/

namespace Hilbert16MutationControls.Drain

open Set MvPolynomial

noncomputable section

/-- The linear sink x' = -x, y' = -y. -/
def sink : PlanarPolyVectorField :=
  ⟨-X 0, -X 1⟩

private theorem sink_apply (t : ℝ) (p : ℝ × ℝ) :
    sink.vectorField t p = -p := by
  apply Prod.ext <;> simp [sink, PlanarPolyVectorField.vectorField, PlanarPolyVectorField.toFun]

/-- The period mutant deletes only the no-earlier-return conjunct. -/
def IsPeriodicOrbitNoPrimitive (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ)
    (T : ℝ) : Prop :=
  0 < T ∧ IsIntegralCurve γ F.vectorField ∧ γ T = γ 0

/-- The original isolation clause, using the mutant orbit predicate throughout. -/
def IsLimitCycleNoPrimitive (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ)
    (T : ℝ) : Prop :=
  IsPeriodicOrbitNoPrimitive F γ T ∧
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
      ∀ (γ' : ℝ → ℝ × ℝ) (T' : ℝ),
        IsPeriodicOrbitNoPrimitive F γ' T' → range γ' ⊆ U → range γ' = range γ

def limitCycleSetNoPrimitive (F : PlanarPolyVectorField) : Set (Set (ℝ × ℝ)) :=
  {C | ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsLimitCycleNoPrimitive F γ T ∧ C = range γ}

private def stationary (_ : ℝ) : ℝ × ℝ := 0

private theorem exp_mul_const {x : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (-x t) t) (t : ℝ) :
    Real.exp t * x t = x 0 := by
  have hd (s : ℝ) : HasDerivAt (fun u => Real.exp u * x u) 0 s := by
    convert (Real.hasDerivAt_exp s).mul (hx s) using 1; ring
  simpa using is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0

private theorem scalar_zero_of_return {x : ℝ → ℝ} {T : ℝ}
    (hx : ∀ t, HasDerivAt x (-x t) t) (hT : 0 < T) (hret : x T = x 0) :
    x = fun _ => 0 := by
  have hne : Real.exp T - 1 ≠ 0 := by
    have he := Real.exp_strictMono hT
    rw [Real.exp_zero] at he
    exact (sub_pos.mpr he).ne'
  have h0 : x 0 = 0 := by
    have h := exp_mul_const hx T
    rw [hret] at h
    apply (mul_eq_zero.mp (_ : (Real.exp T - 1) * x 0 = 0)).resolve_left hne
    rw [sub_mul, one_mul, h, sub_self]
  funext t
  exact (mul_eq_zero.mp ((exp_mul_const hx t).trans h0)).resolve_left (Real.exp_pos t).ne'

private theorem stationary_of_return {γ : ℝ → ℝ × ℝ} {T : ℝ}
    (h : IsPeriodicOrbitNoPrimitive sink γ T) : γ = stationary := by
  have hd (t : ℝ) : HasDerivAt γ (-γ t) t := by
    simpa only [sink_apply] using h.2.1 t
  have hx (t : ℝ) : HasDerivAt (fun u => (γ u).1) (-(γ t).1) t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hd t)
  have hy (t : ℝ) : HasDerivAt (fun u => (γ u).2) (-(γ t).2) t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hd t)
  have hx0 := scalar_zero_of_return hx h.1 (congrArg Prod.fst h.2.2)
  have hy0 := scalar_zero_of_return hy h.1 (congrArg Prod.snd h.2.2)
  funext t
  exact Prod.ext (congrFun hx0 t) (congrFun hy0 t)

theorem sink_numLimitCycles_eq_zero : sink.numLimitCycles = 0 := by
  have he : sink.limitCycleSet = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro C ⟨γ, T, h, _⟩
    have hz := stationary_of_return (show IsPeriodicOrbitNoPrimitive sink γ T from
      ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩)
    have hT := h.1.1
    exact h.1.2.2.2 (T / 2) (by linarith) (by linarith) (by rw [hz]; rfl)
  simp [PlanarPolyVectorField.numLimitCycles, he]

private theorem stationary_range : range stationary = {0} := by
  simp [stationary]

private theorem stationary_mutant_cycle : IsLimitCycleNoPrimitive sink stationary 1 := by
  refine ⟨⟨zero_lt_one, ?_, rfl⟩, univ, isOpen_univ, subset_univ _, ?_⟩
  · intro t
    change HasDerivAt (fun _ : ℝ => (0 : ℝ × ℝ)) (sink.vectorField t 0) t
    simpa only [sink_apply, neg_zero] using
      (hasDerivAt_const t (0 : ℝ × ℝ))
  · intro γ T h _
    rw [stationary_of_return h]

theorem sink_mutant_limitCycleSet_eq_singleton :
    limitCycleSetNoPrimitive sink = {({0} : Set (ℝ × ℝ))} := by
  ext C
  constructor
  · rintro ⟨γ, T, h, hC⟩
    exact mem_singleton_iff.mpr
      (hC.trans ((congrArg range (stationary_of_return h.1)).trans stationary_range))
  · intro h
    have hC : C = ({0} : Set (ℝ × ℝ)) := mem_singleton_iff.mp h
    exact ⟨stationary, 1, stationary_mutant_cycle, hC.trans stationary_range.symm⟩

theorem sink_mutant_numLimitCycles_eq_one : (limitCycleSetNoPrimitive sink).encard = 1 := by
  rw [sink_mutant_limitCycleSet_eq_singleton, encard_singleton]

#print axioms sink_numLimitCycles_eq_zero
#print axioms sink_mutant_limitCycleSet_eq_singleton
#print axioms sink_mutant_numLimitCycles_eq_one

end

end Hilbert16MutationControls.Drain

namespace AttractingCircleControl
open Set MvPolynomial
noncomputable section

def field : PlanarPolyVectorField :=
  let x : MvPolynomial (Fin 2) ℝ := X 0
  let y : MvPolynomial (Fin 2) ℝ := X 1
  let a := 1 - (x^2 + y^2)
  ⟨a * x - y, a * y + x⟩

def orbit (a t : ℝ) : ℝ × ℝ := (Real.cos (t + a), Real.sin (t + a))

private def q (p : ℝ × ℝ) : ℝ := p.1^2 + p.2^2
private def J (p : ℝ × ℝ) : ℝ × ℝ := (-p.2, p.1)
private def circle : Set (ℝ × ℝ) := {p | q p = 1}

private theorem field_apply (t : ℝ) (p : ℝ × ℝ) :
    field.vectorField t p = ((1 - q p) * p.1 - p.2, (1 - q p) * p.2 + p.1) := by
  simp [field, PlanarPolyVectorField.vectorField, PlanarPolyVectorField.toFun, q]

private theorem q_hasDeriv {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ v t) :
    HasDerivAt (fun s => q (γ s)) (2*(γ t).1*v.1 + 2*(γ t).2*v.2) t := by
  have hx : HasDerivAt (fun s => (γ s).1) v.1 t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t h
  have hy : HasDerivAt (fun s => (γ s).2) v.2 t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t h
  convert (hx.pow 2).add (hy.pow 2) using 1 <;> first | rfl | ring

private theorem orbit_q (a t : ℝ) : q (orbit a t) = 1 := by
  change Real.cos (t + a)^2 + Real.sin (t + a)^2 = 1
  rw [add_comm, Real.sin_sq_add_cos_sq]

private theorem orbit_deriv (a t : ℝ) : HasDerivAt (orbit a) (J (orbit a t)) t := by
  have h : HasDerivAt (fun s => s + a) 1 t := (hasDerivAt_id t).add_const a
  change HasDerivAt (fun s => (Real.cos (s+a), Real.sin (s+a))) _ t
  simpa [J, orbit] using h.cos.prodMk h.sin

private theorem orbit_periodic (a : ℝ) : field.IsPeriodicOrbit (orbit a) (2 * Real.pi) := by
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · intro t
    rw [field_apply, orbit_q]
    simpa [J] using orbit_deriv a t
  · simp [orbit, add_comm (2 * Real.pi) a, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · intro t ht ht' he
    have hc : Real.cos (t + a) = Real.cos a := by simpa [orbit] using congrArg Prod.fst he
    have hs : Real.sin (t + a) = Real.sin a := by simpa [orbit] using congrArg Prod.snd he
    have e : Real.cos t = 1 := by
      rw [show t = t + a - a by ring, Real.cos_sub, hc, hs, add_comm, ← pow_two,
        ← pow_two, Real.sin_sq_add_cos_sq]
    exact ht.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) ht').mp e)

private theorem phase {p : ℝ × ℝ} (hp : q p = 1) : ∃ a, orbit a 0 = p := by
  let z : ℂ := ⟨p.1, p.2⟩
  have hz : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa [z, q, pow_two] using hp
  refine ⟨Complex.arg z, Prod.ext ?_ ?_⟩
  · simpa [orbit, hz] using Complex.norm_mul_cos_arg z
  · simpa [orbit, hz] using Complex.norm_mul_sin_arg z

private theorem orbit_range (a : ℝ) : range (orbit a) = circle := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact orbit_q a t
  · intro hp
    obtain ⟨b, hb⟩ := phase hp
    exact ⟨b-a, by simpa [orbit] using hb⟩

-- On the punctured plane the radial equation is q' = 2q(1-q).
-- The integrating factor makes (1/q-1) exp(2t) constant.
private theorem on_circle {γ : ℝ → ℝ × ℝ} {T : ℝ}
    (h : field.IsPeriodicOrbit γ T) (hpos : ∀ t, 0 < q (γ t)) :
    ∀ t, q (γ t) = 1 := by
  have hd (t : ℝ) : HasDerivAt (fun s => q (γ s)) (2*q (γ t)*(1-q (γ t))) t := by
    have ht := h.2.1 t
    rw [field_apply] at ht
    convert q_hasDeriv ht using 1
    simp only [q]
    ring
  let f := fun t => (q (γ t))⁻¹ - 1
  have hf (t : ℝ) : HasDerivAt f (-2 * f t) t := by
    convert ((hd t).inv (hpos t).ne').sub_const 1 using 1
    dsimp [f]
    field_simp [(hpos t).ne']
  let E := fun t : ℝ => Real.exp (2*t)
  have he (t : ℝ) : HasDerivAt E (2 * E t) t := by
    simpa [E, mul_comm] using ((hasDerivAt_id t).const_mul 2).exp
  have hk (t : ℝ) : HasDerivAt (fun s => f s * E s) 0 t := by
    convert (hf t).mul (he t) using 1
    ring
  have hc (t : ℝ) : f t * E t = f 0 * E 0 :=
    is_const_of_deriv_eq_zero (fun s => (hk s).differentiableAt)
      (fun s => (hk s).deriv) t 0
  have hret : f T = f 0 := by dsimp [f]; rw [h.2.2.1]
  have hE0 : E 0 = 1 := by simp [E]
  have hE : 1 < E T := by
    dsimp [E]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith [h.1])
  have h0 : f 0 = 0 := by
    have ht := hc T
    rw [hret, hE0, mul_one] at ht
    have hz : f 0 * (E T - 1) = 0 := by rw [mul_sub, mul_one, ht, sub_self]
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hE.ne')
  intro t
  have ht := hc t
  rw [h0, zero_mul] at ht
  have hz := (mul_eq_zero.mp ht).resolve_right (Real.exp_pos (2*t)).ne'
  have hi : (q (γ t))⁻¹ = 1 := sub_eq_zero.mp hz
  simpa using congrArg Inv.inv hi

private theorem orbit_eq_on_circle {γ : ℝ → ℝ × ℝ} (h : IsIntegralCurve γ field.vectorField)
    (hq : ∀ t, q (γ t) = 1) : ∃ a, γ = orbit a := by
  obtain ⟨a, ha⟩ := phase (hq 0)
  have hlin (t : ℝ) : HasDerivAt γ (J (γ t)) t := by
    have ht := h t
    rw [field_apply, hq t] at ht
    simpa [J] using ht
  have hd (t : ℝ) : HasDerivAt (fun s => γ s - orbit a s) (J (γ t - orbit a t)) t := by
    convert (hlin t).sub (orbit_deriv a t) using 1
    apply Prod.ext
    · simp [J]; ring
    · simp [J]
  have hz (t : ℝ) : HasDerivAt (fun s => q (γ s - orbit a s)) 0 t := by
    convert q_hasDeriv (hd t) using 1
    simp only [J]
    ring
  refine ⟨a, funext fun t => ?_⟩
  have ht := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) t 0
  simp [ha, q] at ht
  apply Prod.ext
  · by_contra hn
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn), sq_nonneg ((γ t).2 - (orbit a t).2)]
  · by_contra hn
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn), sq_nonneg ((γ t).1 - (orbit a t).1)]

theorem attracting_orbit_is_limit_cycle (a : ℝ) : field.IsLimitCycle (orbit a) (2 * Real.pi) := by
  let U : Set (ℝ × ℝ) := {p | 0 < q p}
  have hU : IsOpen U :=
    isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  refine ⟨orbit_periodic a, U, hU, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    change 0 < q (orbit a t)
    rw [orbit_q]
    exact zero_lt_one
  · intro γ T hγ hsub
    have hpos (t : ℝ) : 0 < q (γ t) := hsub (mem_range_self t)
    obtain ⟨b, rfl⟩ := orbit_eq_on_circle hγ.2.1 (on_circle hγ hpos)
    rw [orbit_range, orbit_range]

/-- The two distinct maps (time shift of π) give one geometric element of limitCycleSet. -/
theorem time_shifted_orbits_count_once :
    let γ := orbit 0
    let z := fun t => γ (t + Real.pi)
    γ ≠ z ∧ field.IsLimitCycle γ (2 * Real.pi) ∧ field.IsLimitCycle z (2 * Real.pi) ∧
    range γ = range z ∧
    ({range γ, range z} : Set (Set (ℝ × ℝ))) ⊆ field.limitCycleSet ∧
    ({range γ, range z} : Set (Set (ℝ × ℝ))).encard = 1 := by
  have hshift : (fun t => orbit 0 (t + Real.pi)) = orbit Real.pi := by
    funext t
    simp [orbit]
  dsimp only
  rw [hshift]
  have hγ := attracting_orbit_is_limit_cycle 0
  have hz := attracting_orbit_is_limit_cycle Real.pi
  have he : range (orbit 0) = range (orbit Real.pi) := by rw [orbit_range, orbit_range]
  refine ⟨?_, hγ, hz, he, ?_, ?_⟩
  · intro h
    have ht := congrArg (fun c : ℝ → ℝ × ℝ => (c 0).1) h
    norm_num [orbit] at ht
  · rw [← he, pair_eq_singleton, singleton_subset_iff]
    exact ⟨orbit 0, 2 * Real.pi, hγ, rfl⟩
  · rw [← he, pair_eq_singleton, encard_singleton]

#print axioms attracting_orbit_is_limit_cycle
#print axioms time_shifted_orbits_count_once

end
end AttractingCircleControl
