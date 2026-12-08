import Hilbert16.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A negative control for the same-period mutation of `IsLimitCycle`

Target: hilbert16-lean at 2c5e8cf. The original predicates are imported
without changes. The mutant adds only the hypothesis `T' = T` to the
comparison with neighbouring orbits.
-/

namespace SamePeriodMutation

open Set MvPolynomial

noncomputable section

def field : PlanarPolyVectorField :=
  let x : MvPolynomial (Fin 2) ℝ := X 0
  let y : MvPolynomial (Fin 2) ℝ := X 1
  ⟨-(1 + x ^ 2 + y ^ 2) * y, (1 + x ^ 2 + y ^ 2) * x⟩

private def sqNorm (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2
private def speed (r : ℝ) : ℝ := 1 + r ^ 2
private def rotation (w : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-w * p.2, w * p.1)

def orbit (r a t : ℝ) : ℝ × ℝ :=
  (r * Real.cos (speed r * t + a), r * Real.sin (speed r * t + a))

def period (r : ℝ) : ℝ := (2 * Real.pi) / speed r

private def circle (r : ℝ) : Set (ℝ × ℝ) := {p | sqNorm p = r ^ 2}

private theorem speed_pos (r : ℝ) : 0 < speed r := by
  unfold speed
  positivity

private theorem field_apply (t : ℝ) (p : ℝ × ℝ) :
    field.vectorField t p = rotation (1 + sqNorm p) p := by
  simp [PlanarPolyVectorField.vectorField, PlanarPolyVectorField.toFun,
    field, rotation, sqNorm, add_assoc]

private theorem orbit_sqNorm (r a t : ℝ) : sqNorm (orbit r a t) = r ^ 2 := by
  calc
    _ = r ^ 2 * (Real.sin (speed r * t + a) ^ 2 + Real.cos (speed r * t + a) ^ 2) := by
      unfold sqNorm orbit
      dsimp
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

private theorem sqNorm_const {γ : ℝ → ℝ × ℝ} {w : ℝ → ℝ}
    (h : ∀ t, HasDerivAt γ (rotation (w t) (γ t)) t) (t : ℝ) :
    sqNorm (γ t) = sqNorm (γ 0) := by
  have hd (s : ℝ) : HasDerivAt (fun u => sqNorm (γ u)) 0 s := by
    have hx : HasDerivAt (fun u => (γ u).1) (-w s * (γ s).2) s :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := γ s)).comp_hasDerivAt s (h s)
    have hy : HasDerivAt (fun u => (γ u).2) (w s * (γ s).1) s :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := γ s)).comp_hasDerivAt s (h s)
    convert (hx.pow 2).add (hy.pow 2) using 1
    · rfl
    · ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0

private theorem orbit_deriv (r a t : ℝ) :
    HasDerivAt (orbit r a) (rotation (speed r) (orbit r a t)) t := by
  have h : HasDerivAt (fun s : ℝ => speed r * s + a) (speed r) t := by
    simpa using (((hasDerivAt_id t).const_mul (speed r)).add_const a)
  have hc := (h.cos.const_mul r)
  have hs := (h.sin.const_mul r)
  convert hc.prodMk hs using 1
  · rfl
  · apply Prod.ext <;> simp only [orbit, rotation] <;> ring

private theorem orbit_isIntegralCurve (r a : ℝ) :
    IsIntegralCurve (orbit r a) field.vectorField := by
  intro t
  rw [field_apply, orbit_sqNorm]
  exact orbit_deriv r a t

private theorem orbit_return (r a : ℝ) : orbit r a (period r) = orbit r a 0 := by
  have h : speed r * period r + a = a + 2 * Real.pi := by
    unfold period
    field_simp [(speed_pos r).ne']; ring
  simp [orbit, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem orbit_no_early_return {r : ℝ} (hr : 0 < r) (a : ℝ)
    {t : ℝ} (ht : 0 < t) (ht' : t < period r) : orbit r a t ≠ orbit r a 0 := by
  intro he
  have hc : Real.cos (speed r * t + a) = Real.cos a := by
    have e := congrArg Prod.fst he
    simp only [orbit, mul_zero, zero_add] at e
    exact mul_left_cancel₀ hr.ne' e
  have hs : Real.sin (speed r * t + a) = Real.sin a := by
    have e := congrArg Prod.snd he
    simp only [orbit, mul_zero, zero_add] at e
    exact mul_left_cancel₀ hr.ne' e
  have e : Real.cos (speed r * t) = 1 := by
    rw [show speed r * t = (speed r * t + a) - a by ring,
      Real.cos_sub, hc, hs, add_comm, ← pow_two, ← pow_two, Real.sin_sq_add_cos_sq]
  have hpos : 0 < speed r * t := mul_pos (speed_pos r) ht
  have hlt : speed r * t < 2 * Real.pi := by
    rw [mul_comm]
    exact (lt_div_iff₀ (speed_pos r)).mp ht'
  have hn : -(2 * Real.pi) < speed r * t := by linarith [Real.pi_pos]
  exact hpos.ne' ((Real.cos_eq_one_iff_of_lt_of_lt hn hlt).mp e)

private theorem orbit_periodic {r : ℝ} (hr : 0 < r) (a : ℝ) :
    field.IsPeriodicOrbit (orbit r a) (period r) :=
  ⟨div_pos (mul_pos (by norm_num) Real.pi_pos) (speed_pos r),
    orbit_isIntegralCurve r a, orbit_return r a, fun _ => orbit_no_early_return hr a⟩

-- Each geometrical point on the circle has an angle.
private theorem polar {r : ℝ} (hr : 0 ≤ r) {p : ℝ × ℝ} (hp : sqNorm p = r ^ 2) :
    ∃ a : ℝ, (r * Real.cos a, r * Real.sin a) = p := by
  let z : ℂ := ⟨p.1, p.2⟩
  have hz : ‖z‖ = r := by
    have hsq : ‖z‖ ^ 2 = r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change p.1 * p.1 + p.2 * p.2 = r ^ 2
      simpa [sqNorm, pow_two] using hp
    exact (sq_eq_sq₀ (norm_nonneg z) hr).mp hsq
  refine ⟨Complex.arg z, Prod.ext ?_ ?_⟩
  · simpa only [hz] using Complex.norm_mul_cos_arg z
  · simpa only [hz] using Complex.norm_mul_sin_arg z

private theorem range_orbit {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    range (orbit r a) = circle r := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact orbit_sqNorm r a t
  · intro hp
    obtain ⟨b, hb⟩ := polar hr hp
    refine ⟨(b-a) / speed r, ?_⟩
    have he : speed r * ((b-a) / speed r) + a = b := by
      field_simp [(speed_pos r).ne']; ring
    simpa [orbit, he] using hb

-- An arbitrary orbit is a phase shift of one of the explicit circular solutions.
private theorem classify {γ : ℝ → ℝ × ℝ} {T : ℝ}
    (h : field.IsPeriodicOrbit γ T) :
    ∃ r > 0, ∃ a : ℝ, γ = orbit r a ∧ T = period r := by
  let q := sqNorm (γ 0)
  let r := Real.sqrt q
  have hq : 0 ≤ q := by dsimp [q, sqNorm]; positivity
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hrq : r ^ 2 = q := Real.sq_sqrt hq
  have hfield (t : ℝ) :
      HasDerivAt γ (rotation (1 + sqNorm (γ t)) (γ t)) t := by
    simpa only [field_apply] using h.2.1 t
  have hconst (t : ℝ) : sqNorm (γ t) = q := sqNorm_const hfield t
  have hlin (t : ℝ) : HasDerivAt γ (rotation (speed r) (γ t)) t := by
    simpa only [speed, hrq, hconst] using hfield t
  obtain ⟨a, ha⟩ := polar hr₀ hrq.symm
  have hinit : orbit r a 0 = γ 0 := by simpa [orbit] using ha
  have hd (t : ℝ) : HasDerivAt (fun s => γ s - orbit r a s)
      (rotation (speed r) (γ t - orbit r a t)) t := by
    convert (hlin t).sub (orbit_deriv r a t) using 1
    apply Prod.ext <;> simp [rotation] <;> ring
  have he : γ = orbit r a := by
    funext t
    have hzero := sqNorm_const hd t
    simp [hinit, sqNorm] at hzero
    apply Prod.ext
    · by_contra hn
      linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn),
        sq_nonneg ((γ t).2 - (orbit r a t).2)]
    · by_contra hn
      linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn),
        sq_nonneg ((γ t).1 - (orbit r a t).1)]
  have hr : 0 < r := by
    by_contra! hn
    have hz : r = 0 := le_antisymm hn hr₀
    apply h.2.2.2 (T / 2) (by linarith [h.1]) (by linarith [h.1])
    simp [he, orbit, hz]
  refine ⟨r, hr, a, he, le_antisymm ?_ ?_⟩
  · by_contra! hlt
    exact h.2.2.2 (period r) (orbit_periodic hr a).1 hlt (by simpa only [he] using orbit_return r a)
  · by_contra! hlt
    apply orbit_no_early_return hr a h.1 hlt
    simpa only [he] using h.2.2.1

private theorem circle_compact {r : ℝ} (hr : 0 ≤ r) : IsCompact (circle r) := by
  have hc : Continuous sqNorm := (continuous_fst.pow 2).add (continuous_snd.pow 2)
  have hclosed : IsClosed (circle r) := isClosed_eq hc continuous_const
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-r) r ×ˢ Icc (-r) r)).of_isClosed_subset hclosed
  rintro ⟨x,y⟩ hp
  change x ^ 2 + y ^ 2 = r ^ 2 at hp
  change (-r ≤ x ∧ x ≤ r) ∧ (-r ≤ y ∧ y ≤ r)
  have hx : |x| ≤ r := by
    apply (sq_le_sq₀ (abs_nonneg x) hr).mp
    rw [sq_abs]
    linarith [sq_nonneg y]
  have hy : |y| ≤ r := by
    apply (sq_le_sq₀ (abs_nonneg y) hr).mp
    rw [sq_abs]
    linarith [sq_nonneg x]
  exact ⟨abs_le.mp hx, abs_le.mp hy⟩

private theorem circle_nearby {r : ℝ} (hr : 0 < r) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hsub : circle r ⊆ U) :
    ∃ s > r, circle s ⊆ U := by
  obtain ⟨δ, hδ, hth⟩ := (circle_compact hr.le).exists_thickening_subset_open hU hsub
  let s := r + δ / 2
  have hrs : r < s := by dsimp [s]; linarith
  refine ⟨s, hrs, ?_⟩
  intro p hp
  obtain ⟨a, ha⟩ := polar (hr.trans hrs).le hp
  apply hth
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(r * Real.cos a, r * Real.sin a), ?_, ?_⟩
  · have h := orbit_sqNorm r a 0
    simpa [circle, orbit] using h
  · rw [← ha, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    have hsr : s - r = δ / 2 := by dsimp [s]; ring
    constructor
    · rw [show s * Real.cos a - r * Real.cos a = (s-r) * Real.cos a by ring,
        abs_mul, hsr, abs_of_pos (half_pos hδ)]
      calc
        δ / 2 * |Real.cos a| ≤ δ / 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one a) (half_pos hδ).le
        _ < δ := by linarith
    · rw [show s * Real.sin a - r * Real.sin a = (s-r) * Real.sin a by ring,
        abs_mul, hsr, abs_of_pos (half_pos hδ)]
      calc
        δ / 2 * |Real.sin a| ≤ δ / 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one a) (half_pos hδ).le
        _ < δ := by linarith

theorem no_limit_cycle {γ : ℝ → ℝ × ℝ} {T : ℝ} : ¬ field.IsLimitCycle γ T := by
  rintro ⟨hp, U, hU, hsub, hisol⟩
  obtain ⟨r, hr, a, rfl, _⟩ := classify hp
  rw [range_orbit hr.le a] at hsub
  obtain ⟨s, hs, hsU⟩ := circle_nearby hr hU hsub
  have hs₀ := hr.trans hs
  have he := hisol (orbit s 0) (period s) (orbit_periodic hs₀ 0)
    (by simpa only [range_orbit hs₀.le] using hsU)
  have hmem : orbit s 0 0 ∈ range (orbit r a) := by
    rw [← he]
    exact mem_range_self 0
  rw [range_orbit hr.le] at hmem
  change sqNorm (orbit s 0 0) = r ^ 2 at hmem
  rw [orbit_sqNorm] at hmem
  exact hs.ne' ((sq_eq_sq₀ hs₀.le hr.le).mp hmem)

theorem unit_not_limit_cycle : ¬ field.IsLimitCycle (orbit 1 0) (period 1) :=
  no_limit_cycle

/-- The only change is to compare against orbits of the same primitive period. -/
def IsLimitCycleSamePeriod (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  F.IsPeriodicOrbit γ T ∧
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
      ∀ (γ' : ℝ → ℝ × ℝ) (T' : ℝ),
        F.IsPeriodicOrbit γ' T' → T' = T → range γ' ⊆ U → range γ' = range γ

theorem unit_mutant_limit_cycle : IsLimitCycleSamePeriod field (orbit 1 0) (period 1) := by
  refine ⟨orbit_periodic zero_lt_one 0, univ, isOpen_univ, subset_univ _, ?_⟩
  intro γ T hp hT _
  obtain ⟨r, hr, a, rfl, rfl⟩ := classify hp
  have hspeed : speed r = speed 1 := by
    unfold period at hT
    have h1 := (div_eq_div_iff (speed_pos r).ne' (speed_pos 1).ne').mp hT
    have h2 : 2 * Real.pi ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
    exact (mul_left_cancel₀ h2 h1).symm
  have hr1 : r = 1 := by
    apply (sq_eq_sq₀ hr.le zero_le_one).mp
    unfold speed at hspeed
    linarith
  subst r
  rw [range_orbit zero_le_one a, range_orbit zero_le_one 0]

theorem numLimitCycles_eq_zero : field.numLimitCycles = 0 := by
  have he : field.limitCycleSet = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro C ⟨γ, T, h, _⟩
    exact no_limit_cycle h
  simp [PlanarPolyVectorField.numLimitCycles, he]

#print axioms unit_not_limit_cycle
#print axioms unit_mutant_limit_cycle
#print axioms numLimitCycles_eq_zero

end

end SamePeriodMutation
