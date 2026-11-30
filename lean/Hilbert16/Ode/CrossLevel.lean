/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.AffTube

/-!
# Crossing of a level `u₁ = w` (milestone M6, cycle 4)

`ACross` certifies a crossing of `x = 0`. In cycle 4 every leg is integrated in coordinates where
the target section is a level `u₁ = w` of the first coordinate, with `w` an integer
(`−1, −10, −50, 0, 50, 10, 4, 1`), and `u₁` decreasing through it. `ACrossL.check p QB w` is
`ACross.check` with `x` replaced by `x − w` (`W = B.ofInt p w`, an exact ball). It is exactly the
conjunction the generator writes out as `c4L{n}B_crossLvl` (notes/c4_slice.md).

## Main results (no `sorry`)

* `ACrossL.check`, `ACrossL.check_sound`: a unique crossing time `τ ∈ (t₁, t₂)` with
  `(γ τ).1 = w`, `u₁ > w` on `[0, τ)`, `u̇₁ < 0` at `τ`, `(γ τ).2` in a rational interval,
  `h ≥ t₂`.
* `ACrossL.check_sound_E`: the a-priori box `d.step.E` encloses the solution on the whole step.
-/

open Set

namespace H16Num

namespace ACrossL

/-- The level-crossing checker (`ACross.check` with `x ↦ x − w`). -/
def check (p : ℕ) (QB : QF B) (w : ℤ) (X₀ : AF2) (d : ACross) : Bool :=
  let sc := d.step.cert X₀
  let W := B.ofInt p w
  sc.check p QB && (sc.ball.dxE p QB).negB && Nat.ble d.r d.c && Nat.blt 0 d.step.hd &&
  Nat.ble ((d.c + d.r) * d.step.hd) (d.step.hn * 2 ^ p) &&
  (B.sub (AF.hull (sc.outAt p QB d.T1).1) W).posB &&
  (B.sub (AF.hull (sc.outAt p QB d.T2).1) W).negB &&
  ballInRat p (AF.hull (sc.outAt p QB d.Tb).2) d.Pln d.Pld d.Phn d.Phd

end ACrossL

/-- **Soundness of the level crossing.** -/
theorem ACrossL.check_sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {w : ℤ}
    {X₀ : AF2} {d : ACross} (hc : ACrossL.check p QB w X₀ d = true) {δ : ℝ} (hδ : |δ| ≤ 1) :
    (∀ q, AF.Mem2 p δ X₀ q → ∃ γ : ℝ → ℝ × ℝ, γ 0 = q ∧
        IsIntegralCurveOn γ (aut Q.field) (Icc 0 d.step.toSD.h)) ∧
    ∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (aut Q.field) (Icc 0 d.step.toSD.h) →
      AF.Mem2 p δ X₀ (γ 0) →
      ∃ τ ∈ Ioo (d.t1 p) (d.t2 p), (γ τ).1 = w ∧ (Q.field (γ τ)).1 < 0 ∧
        (∀ s ∈ Ico 0 τ, (w : ℝ) < (γ s).1) ∧
        (d.Pln : ℝ) / d.Pld ≤ (γ τ).2 ∧ (γ τ).2 ≤ (d.Phn : ℝ) / d.Phd ∧
        d.step.toSD.h ≥ d.t2 p := by
  simp only [ACrossL.check, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hstep, hneg⟩, hrc⟩, hd0⟩, ht2⟩, hp1⟩, hp2⟩, hP⟩ := hc
  set sc := d.step.cert X₀ with hsc
  have hcs : sc.ball.h = d.step.toSD.h := rfl
  obtain ⟨ex, all⟩ := AStep.check_sound hQ hstep hδ
  rw [hcs] at ex all
  refine ⟨ex, fun γ hγ h0 => ?_⟩
  have hγ' : IsIntegralCurveOn γ (aut Q.field) (Icc 0 sc.ball.h) := hγ
  obtain ⟨hE, -⟩ := all γ hγ h0
  have hE' : ∀ t ∈ Icc 0 sc.ball.h, Mem2 p sc.ball.E (γ t) := hE
  have hA := x_strictAntiOn hQ hγ' hE' hneg
  have hu : (0 : ℝ) < 2 ^ p := by positivity
  have h1nn : 0 ≤ d.t1 p := by unfold ACross.t1; positivity
  have h12 : d.t1 p ≤ d.t2 p := by
    unfold ACross.t1 ACross.t2
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) hu.le
  have h2h : d.t2 p ≤ sc.ball.h := by
    change _ ≤ (d.step.hn : ℝ) / d.step.hd
    unfold ACross.t2
    have hdR : (0 : ℝ) < d.step.hd := by exact_mod_cast hd0
    rw [div_le_div_iff₀ hu hdR]
    have : (((d.c + d.r) * d.step.hd : ℕ) : ℝ) ≤ ((d.step.hn * 2 ^ p : ℕ) : ℝ) := by
      exact_mod_cast ht2
    push_cast at this ⊢; linarith
  have h1I : d.t1 p ∈ Icc 0 sc.ball.h := ⟨h1nn, h12.trans h2h⟩
  have h2I : d.t2 p ∈ Icc 0 sc.ball.h := ⟨h1nn.trans h12, h2h⟩
  have m1 : B.Mem p d.T1 (d.t1 p) := by simp [B.Mem, ACross.T1, ACross.t1, val, zval]
  have m2 : B.Mem p d.T2 (d.t2 p) := by simp [B.Mem, ACross.T2, ACross.t2, val, zval]
  have hW := B.mem_ofInt p w
  have x1 : (w : ℝ) < (γ (d.t1 p)).1 := by
    have := B.pos_of_posB p hp1 (B.mem_sub p
      (AF.mem_hull hδ (AStep.mem_outAt hQ hδ hγ' h0 hE' h1I m1).1) hW)
    linarith
  have x2 : (γ (d.t2 p)).1 < w := by
    have := B.neg_of_negB p hp2 (B.mem_sub p
      (AF.mem_hull hδ (AStep.mem_outAt hQ hδ hγ' h0 hE' h2I m2).1) hW)
    linarith
  have hcont : ContinuousOn (fun t => (γ t).1) (Icc (d.t1 p) (d.t2 p)) := fun t ht =>
    ((x_hasDeriv hγ' (Icc_subset_Icc h1I.1 h2I.2 ht)).continuousWithinAt).mono
      (Icc_subset_Icc h1I.1 h2I.2)
  obtain ⟨τ, hτ, hxw⟩ := intermediate_value_Icc' h12 hcont ⟨x2.le, x1.le⟩
  have hτ1 : d.t1 p < τ := lt_of_le_of_ne hτ.1 (by rintro rfl; simp only at hxw; linarith)
  have hτ2 : τ < d.t2 p := lt_of_le_of_ne hτ.2 (by rintro rfl; simp only at hxw; linarith)
  have hτI : τ ∈ Icc 0 sc.ball.h := ⟨h1nn.trans hτ.1, hτ.2.trans h2h⟩
  have mb : B.Mem p d.Tb τ := by
    have hc' : ((d.c - d.r : ℕ) : ℝ) = (d.c : ℝ) - d.r := by push_cast [Nat.cast_sub hrc]; ring
    have a1 := hτ1; have a2 := hτ2
    unfold ACross.t1 at a1; unfold ACross.t2 at a2
    rw [hc', sub_div] at a1; push_cast at a2; rw [add_div] at a2
    simp only [B.Mem, ACross.Tb, val, zval, Int.cast_natCast]
    rw [abs_le]; constructor <;> linarith
  obtain ⟨Plo, Phi⟩ :=
    ballInRat_sound hP (AF.mem_hull hδ (AStep.mem_outAt hQ hδ hγ' h0 hE' hτI mb).2)
  refine ⟨τ, ⟨hτ1, hτ2⟩, hxw, ?_, ?_, Plo, Phi, h2h⟩
  · rw [← rx_one]
    exact B.neg_of_negB p hneg (jets_mem hQ (hE' τ hτI) (sc.N + 1) 1 (by omega)).1
  · intro s hs
    have := hA ⟨hs.1, hs.2.le.trans hτI.2⟩ hτI hs.2
    simp only at this hxw; linarith

/-- **Level-crossing step enclosure.** The solution stays in `d.step.E` on the whole step. -/
theorem ACrossL.check_sound_E {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {w : ℤ}
    {X₀ : AF2} {d : ACross} (hc : ACrossL.check p QB w X₀ d = true) {δ : ℝ} (hδ : |δ| ≤ 1) :
    ∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (aut Q.field) (Icc 0 d.step.toSD.h) →
      AF.Mem2 p δ X₀ (γ 0) → ∀ t ∈ Icc 0 d.step.toSD.h, Mem2 p d.step.E (γ t) := by
  intro γ hγ h0
  simp only [ACrossL.check, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hstep, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  exact ((AStep.check_sound hQ hstep hδ).2 γ hγ h0).1

end H16Num
