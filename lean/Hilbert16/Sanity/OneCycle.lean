/-
Copyright (c) 2026 Hilbert16 project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hilbert16 project
-/
import Hilbert16.Basic
import Hilbert16.Sanity.AuxODE

/-!
# Definition sanity theorems: a cubic field with exactly one limit cycle

`cubicOneCycle` (`ṙ = r(1 − r²)`, `θ̇ = 1` in polar coordinates); K0: its polynomials are the
intended field; K1: its set of limit cycles is exactly the unit circle; K2: it has exactly one.

The statements are copied verbatim from `publication/reviews/fable-sanity-statements.md`
(SHA-256 `a465ae78…6e37`), as approved; only the proofs may change. This module is outside
the closure of `four_le_hilbertNumber_two`: nothing under `Hilbert16.YuZengFinal` imports it.
-/

open MvPolynomial Set

noncomputable section

/-- `ẋ = −y + x(1 − x² − y²)`, `ẏ = x + y(1 − x² − y²)`. -/
def cubicOneCycle : PlanarPolyVectorField :=
  ⟨-X 1 + X 0 * (1 - X 0 ^ 2 - X 1 ^ 2), X 0 + X 1 * (1 - X 0 ^ 2 - X 1 ^ 2)⟩

/-- K0 (needed for K1). -/
theorem cubicOneCycle_toFun (p : ℝ × ℝ) :
    cubicOneCycle.toFun p =
      (-p.2 + p.1 * (1 - p.1 ^ 2 - p.2 ^ 2), p.1 + p.2 * (1 - p.1 ^ 2 - p.2 ^ 2)) := by
  simp [PlanarPolyVectorField.toFun, cubicOneCycle]

/-- K1 (optional, recommended). The set of limit cycles is exactly `{unit circle}`. -/
theorem cubicOneCycle_limitCycleSet :
    cubicOneCycle.limitCycleSet = {{p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1}} := by
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} with hS
  -- the unit circle, run at unit speed from any angle, solves the equation
  have hrot : ∀ α : ℝ, IsIntegralCurve (fun t => (Real.cos (t + α), Real.sin (t + α)))
      cubicOneCycle.vectorField := by
    intro α t
    change HasDerivAt _ (cubicOneCycle.toFun (Real.cos (t + α), Real.sin (t + α))) t
    rw [cubicOneCycle_toFun]
    have hc := (Real.hasDerivAt_cos (t + α)).comp_add_const t α
    have hs := (Real.hasDerivAt_sin (t + α)).comp_add_const t α
    convert hc.prodMk hs using 1
    have h1 := Real.sin_sq_add_cos_sq (t + α)
    refine Prod.ext ?_ ?_
    · dsimp only
      linear_combination (-Real.cos (t + α)) * h1
    · dsimp only
      linear_combination (-Real.sin (t + α)) * h1
  -- every periodic orbit has the unit circle as image
  have hper_range : ∀ γ T, cubicOneCycle.IsPeriodicOrbit γ T → range γ = S := by
    rintro γ T ⟨hT, hint, hret, hmin⟩
    have hP : Function.Periodic γ T := fun u =>
      PlanarPolyVectorField.apply_add_eq_of_apply_add_eq hint (a := 0)
        (by rw [zero_add]; exact hret) u
    -- the origin is an equilibrium, so `γ` avoids it
    have hne : ∀ t, γ t ≠ (0, 0) := by
      intro t₀ h0
      have hc : IsIntegralCurve (fun _ : ℝ => ((0 : ℝ), (0 : ℝ))) cubicOneCycle.vectorField :=
        fun u => by
          change HasDerivAt _ (cubicOneCycle.toFun (0, 0)) u
          rw [cubicOneCycle_toFun]
          convert hasDerivAt_const u ((0 : ℝ), (0 : ℝ)) using 1
          simp
      have hEq := PlanarPolyVectorField.eq_of_isIntegralCurve hint hc (t₀ := t₀) h0
      exact hmin (T / 2) (by linarith) (by linarith)
        ((congrFun hEq (T / 2)).trans (congrFun hEq 0).symm)
    -- `ρ = x² + y²` along `γ` solves `ρ' = 2ρ(1 - ρ)`
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ, ρ = fun t => (γ t).1 ^ 2 + (γ t).2 ^ 2 := ⟨_, rfl⟩
    have hρt : ∀ t, ρ t = (γ t).1 ^ 2 + (γ t).2 ^ 2 := fun t => by rw [hρ]
    have hρd : ∀ t, HasDerivAt ρ (2 * ρ t * (1 - ρ t)) t := by
      intro t
      have hγt : HasDerivAt γ (cubicOneCycle.toFun (γ t)) t := hint t
      rw [cubicOneCycle_toFun] at hγt
      have h1 := hasDerivAt_fst' hγt
      have h2 := hasDerivAt_snd' hγt
      rw [hρt, hρ]
      convert (h1.mul h1).add (h2.mul h2) using 1
      · funext s
        simp only [Pi.add_apply, Pi.mul_apply]
        ring
      · dsimp only
        ring
    have hρc : Continuous ρ := continuous_iff_continuousAt.mpr fun t => (hρd t).continuousAt
    have hρpos : ∀ t, 0 < ρ t := by
      intro t
      by_contra hlt
      have hle : (γ t).1 ^ 2 + (γ t).2 ^ 2 ≤ 0 := hρt t ▸ not_lt.mp hlt
      apply hne t
      exact Prod.ext
        ((pow_eq_zero_iff two_ne_zero).mp (by nlinarith [sq_nonneg (γ t).1, sq_nonneg (γ t).2]))
        ((pow_eq_zero_iff two_ne_zero).mp (by nlinarith [sq_nonneg (γ t).1, sq_nonneg (γ t).2]))
    have hρP : Function.Periodic ρ T := fun u => by rw [hρt, hρt, hP u]
    -- a global maximum and a global minimum, where `ρ' = 0`, hence `ρ = 1` there
    have hne_Icc : (Icc (0 : ℝ) (0 + T)).Nonempty := nonempty_Icc.mpr (by linarith)
    obtain ⟨t₁, -, ht₁⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hρc.continuousOn
    obtain ⟨t₂, -, ht₂⟩ := isCompact_Icc.exists_isMinOn hne_Icc hρc.continuousOn
    have hmem : ∀ t, ∃ s ∈ Icc (0 : ℝ) (0 + T), ρ s = ρ t := fun t => by
      have : ρ t ∈ ρ '' Icc 0 (0 + T) := by rw [hρP.image_Icc hT 0]; exact ⟨t, rfl⟩
      exact this
    have hmax : ∀ t, ρ t ≤ ρ t₁ := fun t => by
      obtain ⟨s, hs, hst⟩ := hmem t
      rw [← hst]; exact isMaxOn_iff.mp ht₁ s hs
    have hmin' : ∀ t, ρ t₂ ≤ ρ t := fun t => by
      obtain ⟨s, hs, hst⟩ := hmem t
      rw [← hst]; exact isMinOn_iff.mp ht₂ s hs
    have hcrit : ∀ t, 2 * ρ t * (1 - ρ t) = 0 → ρ t = 1 := fun t h0 => by
      have := hρpos t
      rcases mul_eq_zero.mp h0 with h | h
      · nlinarith
      · linarith
    have h₁ : ρ t₁ = 1 := hcrit t₁
      ((show IsLocalMax ρ t₁ from Filter.Eventually.of_forall hmax).hasDerivAt_eq_zero (hρd t₁))
    have h₂ : ρ t₂ = 1 := hcrit t₂
      ((show IsLocalMin ρ t₂ from Filter.Eventually.of_forall hmin').hasDerivAt_eq_zero (hρd t₂))
    have hρ1 : ∀ t, ρ t = 1 := fun t => le_antisymm (h₁ ▸ hmax t) (h₂ ▸ hmin' t)
    -- so `γ 0` is on the circle, and `γ` is the rotation through it
    obtain ⟨α, hα₁, hα₂⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one ((hρt 0).symm.trans (hρ1 0))
    have hEq : γ = fun t => (Real.cos (t + α), Real.sin (t + α)) :=
      PlanarPolyVectorField.eq_of_isIntegralCurve hint (hrot α) (t₀ := 0)
        (Prod.ext (by simp [hα₁]) (by simp [hα₂]))
    rw [hEq]
    ext ⟨x, y⟩
    constructor
    · rintro ⟨t, ht⟩
      rw [← ht]
      change Real.cos (t + α) ^ 2 + Real.sin (t + α) ^ 2 = 1
      rw [add_comm]; exact Real.sin_sq_add_cos_sq _
    · intro hxy
      obtain ⟨β, hβ₁, hβ₂⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one (x := x) (y := y) hxy
      exact ⟨β - α, by simp [hβ₁, hβ₂]⟩
  -- the unit circle itself, from angle 0
  have hu : cubicOneCycle.IsPeriodicOrbit (fun t => (Real.cos t, Real.sin t)) (2 * Real.pi) := by
    refine ⟨mul_pos two_pos Real.pi_pos, by simpa using hrot 0, by simp, ?_⟩
    intro t ht0 ht2 heq
    have hc := congrArg Prod.fst heq
    dsimp only at hc
    rw [Real.cos_zero] at hc
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) ht2).mp hc
    linarith
  -- it is a limit cycle, isolated by `U = univ`, since every periodic orbit has its image
  have hlc : cubicOneCycle.IsLimitCycle (fun t => (Real.cos t, Real.sin t)) (2 * Real.pi) :=
    ⟨hu, univ, isOpen_univ, subset_univ _, fun γ' T' h' _ =>
      (hper_range γ' T' h').trans (hper_range _ _ hu).symm⟩
  ext D
  constructor
  · rintro ⟨γ, T, h, rfl⟩
    exact mem_singleton_iff.mpr (hper_range γ T h.1)
  · intro hD
    exact ⟨_, _, hlc, (mem_singleton_iff.mp hD).trans (hper_range _ _ hu).symm⟩

/-- K2 (optional, recommended). Exactly one limit cycle. -/
theorem cubicOneCycle_numLimitCycles : cubicOneCycle.numLimitCycles = 1 := by
  rw [PlanarPolyVectorField.numLimitCycles, cubicOneCycle_limitCycleSet, Set.encard_singleton]

end
