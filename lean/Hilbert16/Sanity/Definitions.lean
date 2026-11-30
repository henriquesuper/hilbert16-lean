/-
Copyright (c) 2026 Hilbert16 project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hilbert16 project
-/
import Hilbert16.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Hilbert16.Sanity.AuxODE

/-!
# Definition sanity theorems: general facts, the linear center, the Hilbert number

Tests of the definitions of `Hilbert16/Basic.lean` (`IsPeriodicOrbit`, `IsLimitCycle`,
`numLimitCycles`, `HilbertNumber`) against known facts and a known field: groups G (G1, G2, G3,
G4, G5, G7, G9), C (C0, C1, C1′, C2, C3) and H (H1, H2).

The statements are copied verbatim from `publication/reviews/fable-sanity-statements.md`
(SHA-256 `a465ae78…6e37`), as approved; only the proofs may change. This module is outside
the closure of `four_le_hilbertNumber_two`: nothing under `Hilbert16.YuZengFinal` imports it.
-/

open MvPolynomial Set

noncomputable section

namespace PlanarPolyVectorField

variable {F : PlanarPolyVectorField} {γ γ' : ℝ → ℝ × ℝ} {T T' : ℝ}

/-- G1 (required). A periodic orbit repeats with period `T` at every time. -/
theorem IsPeriodicOrbit.apply_add_period (h : F.IsPeriodicOrbit γ T) :
    ∀ t : ℝ, γ (t + T) = γ t := by
  intro t
  exact apply_add_eq_of_apply_add_eq h.2.1 (a := 0) (by rw [zero_add]; exact h.2.2.1) t

/-- G2 (recommended). A periodic orbit does not self-intersect within one period. -/
theorem IsPeriodicOrbit.injOn_Ico (h : F.IsPeriodicOrbit γ T) :
    InjOn γ (Ico 0 T) := by
  have key : ∀ s t, s ∈ Ico 0 T → t ∈ Ico 0 T → s < t → γ s = γ t → False := by
    intro s t hs ht hst heq
    have h1 : γ (s + (t - s)) = γ s := by
      rw [show s + (t - s) = t by ring]; exact heq.symm
    have h2 := apply_add_eq_of_apply_add_eq h.2.1 h1 0
    rw [zero_add] at h2
    exact h.2.2.2 (t - s) (by linarith) (by linarith [hs.1, ht.2]) h2
  intro s hs t ht heq
  rcases lt_trichotomy s t with hlt | heq' | hgt
  · exact (key s t hs ht hlt heq).elim
  · exact heq'
  · exact (key t s ht hs hgt heq.symm).elim

/-- G3 (recommended). A periodic orbit contains no equilibrium of the field. -/
theorem IsPeriodicOrbit.toFun_ne_zero (h : F.IsPeriodicOrbit γ T) :
    ∀ t : ℝ, F.toFun (γ t) ≠ 0 := by
  intro t₀ h0
  have hc : IsIntegralCurve (fun _ : ℝ => γ t₀) F.vectorField := fun u => by
    change HasDerivAt _ (F.toFun (γ t₀)) u
    rw [h0]
    exact hasDerivAt_const u (γ t₀)
  have hEq := eq_of_isIntegralCurve h.2.1 hc (t₀ := t₀) rfl
  exact h.2.2.2 (T / 2) (by linarith [h.1]) (by linarith [h.1])
    ((congrFun hEq (T / 2)).trans (congrFun hEq 0).symm)

/-- G4 (recommended). A constant curve is never a periodic orbit. -/
theorem not_isPeriodicOrbit_const (F : PlanarPolyVectorField) (p : ℝ × ℝ) (T : ℝ) :
    ¬ F.IsPeriodicOrbit (fun _ => p) T :=
  fun h => h.2.2.2 (T / 2) (by linarith [h.1]) (by linarith [h.1]) rfl

/-- G5 (recommended). The base point is irrelevant: every time shift is again a periodic
orbit, with the same period and the same image. -/
theorem IsPeriodicOrbit.comp_add (h : F.IsPeriodicOrbit γ T) (s : ℝ) :
    F.IsPeriodicOrbit (fun t => γ (t + s)) T ∧ range (fun t => γ (t + s)) = range γ := by
  have hP := h.apply_add_period
  obtain ⟨hT, hγ, -, hmin⟩ := h
  refine ⟨⟨hT, isIntegralCurve_comp_add hγ s, ?_, ?_⟩, ?_⟩
  · change γ (T + s) = γ (0 + s)
    rw [add_comm T s, hP, zero_add]
  · intro t ht0 htT heq
    have h1 : γ (s + t) = γ s := by rw [add_comm s t]; simpa using heq
    have h2 := apply_add_eq_of_apply_add_eq hγ h1 0
    rw [zero_add] at h2
    exact hmin t ht0 htT h2
  · ext p
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨u + s, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨u - s, by simp⟩

/-- G7 (recommended). Two periodic orbits whose images meet have the same image. -/
theorem IsPeriodicOrbit.range_eq_of_inter_nonempty
    (h : F.IsPeriodicOrbit γ T) (h' : F.IsPeriodicOrbit γ' T')
    (hne : (range γ ∩ range γ').Nonempty) : range γ' = range γ := by
  obtain ⟨p, ⟨a, rfl⟩, ⟨b, hb⟩⟩ := hne
  have hEq : (fun u => γ (u + (a - b))) = γ' :=
    eq_of_isIntegralCurve (isIntegralCurve_comp_add h.2.1 (a - b)) h'.2.1 (t₀ := b)
      (by simp [hb])
  rw [← hEq]
  ext q
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨u + (a - b), rfl⟩
  · rintro ⟨u, rfl⟩; exact ⟨u - (a - b), by simp⟩

/-- G9 (recommended). Being a limit cycle is a property of the image, not of the
parametrization. -/
theorem IsLimitCycle.of_range_eq
    (h : F.IsLimitCycle γ T) (h' : F.IsPeriodicOrbit γ' T')
    (hr : range γ' = range γ) : F.IsLimitCycle γ' T' := by
  obtain ⟨-, U, hU, hsub, hiso⟩ := h
  exact ⟨h', U, hU, by rw [hr]; exact hsub,
    fun γ'' T'' h'' hs => (hiso γ'' T'' h'' hs).trans hr.symm⟩

end PlanarPolyVectorField

/-- The linear center, in the conventions of `Basic.lean` / `ShiFamily.lean`
(`X 0` is `x`, `X 1` is `y`). -/
def linearCenter : PlanarPolyVectorField := ⟨-X 1, X 0⟩

/-- C0 (required). The polynomial pair really is the field `(x, y) ↦ (−y, x)`. -/
theorem linearCenter_toFun (p : ℝ × ℝ) : linearCenter.toFun p = (-p.2, p.1) := by
  simp [PlanarPolyVectorField.toFun, linearCenter]

/-- C1 (required, non-vacuity). The unit circle, traversed counterclockwise, is a periodic
orbit of primitive period `2π`. -/
theorem linearCenter_isPeriodicOrbit_unitCircle :
    linearCenter.IsPeriodicOrbit (fun t => (Real.cos t, Real.sin t)) (2 * Real.pi) := by
  refine ⟨mul_pos two_pos Real.pi_pos, ?_, ?_, ?_⟩
  · intro t
    change HasDerivAt _ (linearCenter.toFun (Real.cos t, Real.sin t)) t
    rw [linearCenter_toFun]
    exact (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
  · simp
  · intro t ht0 ht2 heq
    have hc := congrArg Prod.fst heq
    dsimp only at hc
    rw [Real.cos_zero] at hc
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) ht2).mp hc
    linarith

/-- C1′ (recommended). Every circle about the origin is a periodic orbit of period `2π`. -/
theorem linearCenter_isPeriodicOrbit_circle (r : ℝ) (hr : 0 < r) :
    linearCenter.IsPeriodicOrbit (fun t => (r * Real.cos t, r * Real.sin t)) (2 * Real.pi) := by
  refine ⟨mul_pos two_pos Real.pi_pos, ?_, ?_, ?_⟩
  · intro t
    change HasDerivAt _ (linearCenter.toFun (r * Real.cos t, r * Real.sin t)) t
    rw [linearCenter_toFun]
    have := ((Real.hasDerivAt_cos t).const_mul r).prodMk ((Real.hasDerivAt_sin t).const_mul r)
    convert this using 1
    simp
  · simp
  · intro t ht0 ht2 heq
    have hc := congrArg Prod.fst heq
    dsimp only at hc
    rw [Real.cos_zero] at hc
    have hc1 : Real.cos t = 1 := mul_left_cancel₀ hr.ne' hc
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) ht2).mp hc1
    linarith

/-- C2 (required). No periodic orbit of the center is a limit cycle. -/
theorem linearCenter_not_isLimitCycle (γ : ℝ → ℝ × ℝ) (T : ℝ) :
    ¬ linearCenter.IsLimitCycle γ T := by
  rintro ⟨hγ, U, hU, hsub, hiso⟩
  have hP := hγ.apply_add_period
  obtain ⟨hT, hint, hper, hmin⟩ := hγ
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, γ 0 = (a, b) := ⟨_, _, rfl⟩
  -- `c s` is the circle through `s • (a, b)`, run counterclockwise at unit speed
  let c : ℝ → ℝ → ℝ × ℝ := fun s t =>
    (s * (a * Real.cos t - b * Real.sin t), s * (a * Real.sin t + b * Real.cos t))
  have hc_int : ∀ s, IsIntegralCurve (c s) linearCenter.vectorField := by
    intro s t
    change HasDerivAt (c s) (linearCenter.toFun (c s t)) t
    rw [linearCenter_toFun]
    have h1 := (((Real.hasDerivAt_cos t).const_mul a).sub
      ((Real.hasDerivAt_sin t).const_mul b)).const_mul s
    have h2 := (((Real.hasDerivAt_sin t).const_mul a).add
      ((Real.hasDerivAt_cos t).const_mul b)).const_mul s
    convert h1.prodMk h2 using 1
    simp only [c, Prod.mk.injEq]
    constructor <;> ring
  have hcs : ∀ s t, c s t = s • c 1 t := by
    intro s t
    simp only [c, Prod.smul_mk, smul_eq_mul, one_mul]
  have hγc : γ = c 1 :=
    PlanarPolyVectorField.eq_of_isIntegralCurve hint (hc_int 1) (t₀ := 0)
      (by rw [hab]; simp [c])
  have hN : ∀ s t, (c s t).1 ^ 2 + (c s t).2 ^ 2 = s ^ 2 * (a ^ 2 + b ^ 2) := by
    intro s t
    simp only [c]
    linear_combination (s ^ 2 * (a ^ 2 + b ^ 2)) * Real.sin_sq_add_cos_sq t
  have hρ : 0 < a ^ 2 + b ^ 2 := by
    by_contra hlt
    have hle : a ^ 2 + b ^ 2 ≤ 0 := not_lt.mp hlt
    have ha : a = 0 := (pow_eq_zero_iff two_ne_zero).mp (by nlinarith [sq_nonneg a, sq_nonneg b])
    have hb : b = 0 := (pow_eq_zero_iff two_ne_zero).mp (by nlinarith [sq_nonneg a, sq_nonneg b])
    apply hmin (T / 2) (by linarith) (by linarith)
    rw [hab, hγc]
    simp [c, ha, hb]
  -- the image is compact: a thickening of it lies in `U`, and it is bounded
  have hK : IsCompact (range γ) := by
    rw [← Function.Periodic.image_Icc hP hT 0]
    exact isCompact_Icc.image hint.continuous
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hU hsub
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  obtain ⟨η, hη0, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ η * |M| < δ := by
    refine ⟨δ / (2 * (|M| + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg M]
  have hs0 : (1 + η : ℝ) ≠ 0 := by linarith
  -- `c (1 + η)` is a periodic orbit of period `T`
  have hper_s : linearCenter.IsPeriodicOrbit (c (1 + η)) T := by
    refine ⟨hT, hc_int (1 + η), ?_, ?_⟩
    · rw [hcs (1 + η) T, hcs (1 + η) 0, ← hγc, hper]
    · intro t ht0 htT heq
      rw [hcs (1 + η) t, hcs (1 + η) 0] at heq
      exact hmin t ht0 htT (by rw [hγc]; exact smul_right_injective (ℝ × ℝ) hs0 heq)
  -- whose image lies in `U`
  have hsubU : range (c (1 + η)) ⊆ U := by
    rintro _ ⟨t, rfl⟩
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨c 1 t, ⟨t, by rw [hγc]⟩, ?_⟩
    rw [hcs (1 + η) t, dist_eq_norm,
      show (1 + η) • c 1 t - c 1 t = η • c 1 t by rw [add_smul, one_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
    have hle : ‖c 1 t‖ ≤ |M| := (hM _ ⟨t, by rw [hγc]⟩).trans (le_abs_self M)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hη0.le) hηδ
  -- so its image is that of `γ`; impossible, since its points are farther from the origin
  have hr := hiso (c (1 + η)) T hper_s hsubU
  obtain ⟨t, ht⟩ : c (1 + η) 0 ∈ range γ := by rw [← hr]; exact ⟨0, rfl⟩
  have h1 := hN 1 t
  have h2 := hN (1 + η) 0
  rw [hγc] at ht
  rw [ht] at h1
  nlinarith [mul_pos hη0 hρ, mul_pos (mul_pos hη0 hη0) hρ]

/-- C3 (required). The center has zero limit cycles. -/
theorem linearCenter_numLimitCycles : linearCenter.numLimitCycles = 0 := by
  have : linearCenter.limitCycleSet = ∅ := by
    ext S
    simp only [PlanarPolyVectorField.limitCycleSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨γ, T, h, -⟩
    exact linearCenter_not_isLimitCycle γ T h
  simp [PlanarPolyVectorField.numLimitCycles, this]

/-- H1 (recommended). `H` is monotone in the degree bound. -/
theorem hilbertNumber_mono {m n : ℕ} (h : m ≤ n) : HilbertNumber m ≤ HilbertNumber n := by
  unfold HilbertNumber
  exact iSup₂_le fun _ hF => PlanarPolyVectorField.le_HilbertNumber (hF.trans h)

/-- H2 (optional). Constant fields have no limit cycles. -/
theorem hilbertNumber_zero : HilbertNumber 0 = 0 := by
  unfold HilbertNumber
  refine le_antisymm (iSup₂_le fun F hF => ?_) zero_le
  have hP : F.P.totalDegree = 0 :=
    Nat.le_zero.mp ((le_max_left F.P.totalDegree F.Q.totalDegree).trans hF)
  have hQ : F.Q.totalDegree = 0 :=
    Nat.le_zero.mp ((le_max_right F.P.totalDegree F.Q.totalDegree).trans hF)
  obtain ⟨c₁, hc₁⟩ : ∃ c, F.P = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp hP⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, F.Q = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp hQ⟩
  have hconst : ∀ p, F.toFun p = (c₁, c₂) := by
    intro p
    rw [PlanarPolyVectorField.toFun, hc₁, hc₂]
    simp
  -- a constant field has no periodic orbit: the solution is affine in `t`
  have hnone : ∀ γ T, ¬ F.IsPeriodicOrbit γ T := by
    rintro γ T ⟨hT, hint, hper, hmin⟩
    have hlin : IsIntegralCurve (fun t => γ 0 + t • ((c₁, c₂) : ℝ × ℝ)) F.vectorField := by
      intro t
      change HasDerivAt _ (F.toFun _) t
      rw [hconst]
      simpa using ((hasDerivAt_id t).smul_const ((c₁, c₂) : ℝ × ℝ)).const_add (γ 0)
    have hEq := PlanarPolyVectorField.eq_of_isIntegralCurve hint hlin (t₀ := 0) (by simp)
    have hv : T • ((c₁, c₂) : ℝ × ℝ) = 0 := by
      have h' := hper
      rw [hEq] at h'
      simpa using h'
    have hv0 : ((c₁, c₂) : ℝ × ℝ) = 0 := (smul_eq_zero.mp hv).resolve_left hT.ne'
    apply hmin (T / 2) (by linarith) (by linarith)
    rw [hEq]
    simp [hv0]
  have hempty : F.limitCycleSet = ∅ := by
    ext S
    simp only [PlanarPolyVectorField.limitCycleSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨γ, T, hlc, -⟩
    exact hnone γ T hlc.1
  simp [PlanarPolyVectorField.numLimitCycles, hempty]

end
