/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.JetDeriv
import Hilbert16.Ode.JetsFast
import Hilbert16.LocalPoincare
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# One certified Taylor step (milestone M2)

A step certificate `StepCert` holds:
* the order `N` and the step `h = hn/hd`;
* an input box `X₀` and an a-priori box `E`, each given as two balls;
* a claimed output box `X₁`;
* a margin `a = A/2^p`.

`checkStep p QB c : Bool` uses only ball arithmetic. It checks:
1. every point of `X₀` has its sup-norm ball of radius `a` inside `E`;
2. `‖f‖ ≤ L` on `E`, with `L·h ≤ a`, using the order-1 ball jets on `E`;
3. the Taylor polynomial of ball jets on `X₀`, plus `h^{N+1}` times the ball `(N+1)`-st jets on
   `E`, lies inside `X₁`.

`checkStep_sound`: if `checkStep = true`, then for every `q ∈ X₀`
* a solution through `q` exists on `[0, h]` (Picard–Lindelöf), and
* every solution on `[0, h]` that starts in `X₀` stays in `E` and ends in `X₁`
  (uniqueness from local Lipschitz continuity, then `taylor_step_real`).
-/

open Set Metric
open scoped NNReal

namespace H16Num

/-! ### Existence with an a-priori ball -/

theorem exists_sol_closedBall {f : ℝ × ℝ → ℝ × ℝ} (hf : LocallyLipschitz f) {q : ℝ × ℝ}
    {a L : ℝ≥0} {h : ℝ} (hh : 0 ≤ h) (hL : ∀ z ∈ closedBall q a, ‖f z‖ ≤ L)
    (hLh : (L : ℝ) * h ≤ a) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = q ∧ IsIntegralCurveOn γ (aut f) (Icc 0 h) ∧
      ∀ t ∈ Icc 0 h, γ t ∈ closedBall q a := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall q (a : ℝ)) hf.locallyLipschitzOn
  let t₀ : Icc (0 : ℝ) h := ⟨0, le_rfl, hh⟩
  have hpl : IsPicardLindelof (fun _ => f) t₀ q a 0 L K :=
    IsPicardLindelof.of_time_independent hL hK (by simpa [t₀, hh] using hLh)
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (mem_closedBall_self le_rfl)
  refine ⟨α.compProj, ?_, fun t ht => ?_, fun t _ => α.compProj_mem_closedBall hpl.mul_max_le⟩
  · show α.compProj (t₀ : ℝ) = q
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · apply ODE.hasDerivWithinAt_picard_Icc t₀.property hpl.continuousOn_uncurry
      α.continuous_compProj.continuousOn
      (fun _ _ => α.compProj_mem_closedBall hpl.mul_max_le) q ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-! ### Boxes of balls -/

/-- A point lies in a pair of balls (a box). -/
def Mem2 (p : ℕ) (X : B × B) (q : ℝ × ℝ) : Prop := B.Mem p X.1 q.1 ∧ B.Mem p X.2 q.2

/-- `|c_X − c_E| + r_X + A ≤ r_E`: the `A`-neighbourhood of ball `X` is inside ball `E`. -/
def inclB (X : B) (A : ℕ) (E : B) : Bool :=
  Nat.ble ((zval X.s X.m - zval E.s E.m).natAbs + X.r + A) E.r

theorem mem_of_inclB {p : ℕ} {X E : B} {A : ℕ} (hc : inclB X A E = true) {x z : ℝ}
    (hx : B.Mem p X x) (hz : |z - x| ≤ (A : ℝ) / 2 ^ p) : B.Mem p E z := by
  unfold inclB at hc
  rw [Nat.ble_eq] at hc
  unfold B.Mem val at *
  have hu : (0 : ℝ) < 2 ^ p := by positivity
  have hcR : (((zval X.s X.m - zval E.s E.m).natAbs : ℕ) : ℝ) + X.r + A ≤ E.r := by
    exact_mod_cast hc
  have habs : |((zval X.s X.m : ℤ) : ℝ) - (zval E.s E.m : ℤ)| =
      (((zval X.s X.m - zval E.s E.m).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs]; push_cast; rfl
  calc |z - ((zval E.s E.m : ℤ) : ℝ) / 2 ^ p|
      = |(z - x) + (x - ((zval X.s X.m : ℤ) : ℝ) / 2 ^ p) +
          (((zval X.s X.m : ℤ) : ℝ) - (zval E.s E.m : ℤ)) / 2 ^ p| := by ring_nf
    _ ≤ |z - x| + |x - ((zval X.s X.m : ℤ) : ℝ) / 2 ^ p| +
          |(((zval X.s X.m : ℤ) : ℝ) - (zval E.s E.m : ℤ)) / 2 ^ p| := abs_add_three _ _ _
    _ ≤ (A : ℝ) / 2 ^ p + (X.r : ℝ) / 2 ^ p +
          (((zval X.s X.m - zval E.s E.m).natAbs : ℕ) : ℝ) / 2 ^ p := by
        rw [abs_div, abs_of_pos hu, habs]; linarith
    _ ≤ (E.r : ℝ) / 2 ^ p := by
        rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) hu.le

/-- `|x| ≤ (m + r)/2^p` for `x` in a ball. -/
lemma abs_le_of_mem {p : ℕ} {X : B} {x : ℝ} (hx : B.Mem p X x) :
    |x| ≤ ((X.m + X.r : ℕ) : ℝ) / 2 ^ p := by
  unfold B.Mem val at hx
  have := B.zval_cast_abs X.s X.m
  calc |x| = |(x - ((zval X.s X.m : ℤ) : ℝ) / 2 ^ p) + ((zval X.s X.m : ℤ) : ℝ) / 2 ^ p| := by
        ring_nf
    _ ≤ |x - ((zval X.s X.m : ℤ) : ℝ) / 2 ^ p| + |((zval X.s X.m : ℤ) : ℝ) / 2 ^ p| :=
        abs_add_le _ _
    _ ≤ (X.r : ℝ) / 2 ^ p + (X.m : ℝ) / 2 ^ p := by
        rw [abs_div, this, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p)]; linarith
    _ = ((X.m + X.r : ℕ) : ℝ) / 2 ^ p := by push_cast; ring

/-! ### The step certificate -/

structure StepCert where
  N : ℕ
  hn : ℕ
  hd : ℕ
  A : ℕ
  X₀ : B × B
  E : B × B
  X₁ : B × B
  deriving Repr

namespace StepCert

variable (p : ℕ) (QB : QF B) (c : StepCert)

/-- Ball jets on the a-priori box, up to order `N + 1` (fast coefficient sums, `= jets`). -/
def jE : List B × List B := (ballAr p).jetsF QB c.E.1 c.E.2 (c.N + 1)
/-- Ball jets on the input box, up to order `N`. -/
def jX : List B × List B := (ballAr p).jetsF QB c.X₀.1 c.X₀.2 c.N
/-- The step as a ball. -/
def hB : B := B.ofRat p c.hn c.hd

/-- Output enclosure. -/
def out : B × B :=
  let jE := c.jE p QB
  let jX := c.jX p QB
  let H := c.hB p
  let Hn := B.npow p H (c.N + 1)
  (B.add ((ballAr p).horner jX.1 H) (B.mul p Hn (jE.1.getD (c.N + 1) (ballAr p).zero)),
   B.add ((ballAr p).horner jX.2 H) (B.mul p Hn (jE.2.getD (c.N + 1) (ballAr p).zero)))

/-- The Boolean step checker. -/
def check : Bool :=
  let jE := c.jE p QB
  let F₁ := jE.1.getD 1 (ballAr p).zero
  let F₂ := jE.2.getD 1 (ballAr p).zero
  let o := c.out p QB
  inclB c.X₀.1 c.A c.E.1 && inclB c.X₀.2 c.A c.E.2 &&
  Nat.ble ((F₁.m + F₁.r) * c.hn) (c.A * c.hd) && Nat.ble ((F₂.m + F₂.r) * c.hn) (c.A * c.hd) &&
  inclB o.1 0 c.X₁.1 && inclB o.2 0 c.X₁.2

/-- The real step `h = hn / hd`. -/
noncomputable def h : ℝ := (c.hn : ℝ) / c.hd

end StepCert

theorem QF.field_locallyLipschitz (Q : QF ℝ) : LocallyLipschitz Q.field := by
  have : ContDiff ℝ 1 Q.field := by unfold QF.field; fun_prop
  exact this.locallyLipschitz

/-- Ball jets on a ball box enclose the real jets at every point of the box. -/
lemma jets_mem {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {X : B × B} {q : ℝ × ℝ}
    (hq : Mem2 p X q) (n k : ℕ) (hk : k ≤ n) :
    B.Mem p (((ballAr p).jetsF QB X.1 X.2 n).1.getD k (ballAr p).zero) (rx Q q k) ∧
    B.Mem p (((ballAr p).jetsF QB X.1 X.2 n).2.getD k (ballAr p).zero) (ry Q q k) := by
  rw [Ar.jetsF_eq]
  obtain ⟨h1, h2⟩ := jets_rel hQ hq.1 hq.2 n
  have e := realAr.jets_getD Q q.1 q.2 hk
  refine ⟨?_, ?_⟩
  · have := mem_getD h1 k; rw [e.1] at this; exact this
  · have := mem_getD h2 k; rw [e.2] at this; exact this

/-- **Soundness of one certified Taylor step.** -/
theorem StepCert.check_sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q)
    {c : StepCert} (hc : c.check p QB = true) :
    (∀ q, Mem2 p c.X₀ q → ∃ γ : ℝ → ℝ × ℝ, γ 0 = q ∧
        IsIntegralCurveOn γ (aut Q.field) (Icc 0 c.h)) ∧
    (∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (aut Q.field) (Icc 0 c.h) → Mem2 p c.X₀ (γ 0) →
        (∀ t ∈ Icc 0 c.h, Mem2 p c.E (γ t)) ∧ Mem2 p c.X₁ (γ c.h)) := by
  simp only [StepCert.check, Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨⟨iX1, iX2⟩, L1⟩, L2⟩, o1⟩, o2⟩ := hc
  have hu : (0 : ℝ) < 2 ^ p := by positivity
  have hh : 0 ≤ c.h := by unfold StepCert.h; positivity
  have ha0 : (0 : ℝ) ≤ (c.A : ℝ) / 2 ^ p := by positivity
  set a : ℝ≥0 := Real.toNNReal ((c.A : ℝ) / 2 ^ p) with ha
  have haR : (a : ℝ) = (c.A : ℝ) / 2 ^ p := Real.coe_toNNReal _ ha0
  set F₁ := (c.jE p QB).1.getD 1 (ballAr p).zero
  set F₂ := (c.jE p QB).2.getD 1 (ballAr p).zero
  have hL0 : (0 : ℝ) ≤ ((max (F₁.m + F₁.r) (F₂.m + F₂.r) : ℕ) : ℝ) / 2 ^ p := by positivity
  set L : ℝ≥0 := Real.toNNReal (((max (F₁.m + F₁.r) (F₂.m + F₂.r) : ℕ) : ℝ) / 2 ^ p) with hLdef
  have hLR : (L : ℝ) = ((max (F₁.m + F₁.r) (F₂.m + F₂.r) : ℕ) : ℝ) / 2 ^ p :=
    Real.coe_toNNReal _ hL0
  -- the a-priori ball around any point of `X₀` lies in `E`
  have hball : ∀ q, Mem2 p c.X₀ q → ∀ z ∈ closedBall q (a : ℝ), Mem2 p c.E z := by
    intro q hq z hz
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, haR] at hz
    exact ⟨mem_of_inclB iX1 hq.1 hz.1, mem_of_inclB iX2 hq.2 hz.2⟩
  -- the field is bounded by `L` on `E`
  have hF : ∀ z, Mem2 p c.E z → ‖Q.field z‖ ≤ L := by
    intro z hz
    obtain ⟨m1, -⟩ := jets_mem hQ hz (c.N + 1) 1 (by omega)
    obtain ⟨-, m2⟩ := jets_mem hQ hz (c.N + 1) 1 (by omega)
    rw [rx_one] at m1; rw [ry_one] at m2
    have b1 := abs_le_of_mem m1
    have b2 := abs_le_of_mem m2
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
    rw [hLR]
    constructor
    · refine b1.trans (div_le_div_of_nonneg_right ?_ hu.le)
      exact_mod_cast le_max_left _ _
    · refine b2.trans (div_le_div_of_nonneg_right ?_ hu.le)
      exact_mod_cast le_max_right _ _
  have hLh : (L : ℝ) * c.h ≤ a := by
    rw [hLR, haR, StepCert.h]
    rcases Nat.eq_zero_or_pos c.hd with h0 | hpos
    · simp only [h0, Nat.cast_zero, div_zero, mul_zero]; exact ha0
    have hdR : (0 : ℝ) < c.hd := by exact_mod_cast hpos
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hu]
    have : (max (F₁.m + F₁.r) (F₂.m + F₂.r)) * c.hn ≤ c.A * c.hd := by
      rcases le_total (F₁.m + F₁.r) (F₂.m + F₂.r) with hle | hle
      · rw [max_eq_right hle]; exact L2
      · rw [max_eq_left hle]; exact L1
    have : ((max (F₁.m + F₁.r) (F₂.m + F₂.r) : ℕ) : ℝ) * c.hn ≤ (c.A : ℝ) * c.hd := by
      exact_mod_cast this
    nlinarith
  have hlip := Q.field_locallyLipschitz
  -- existence, staying in the closed ball of radius `a`
  have hex : ∀ q, Mem2 p c.X₀ q → ∃ γ : ℝ → ℝ × ℝ, γ 0 = q ∧
      IsIntegralCurveOn γ (aut Q.field) (Icc 0 c.h) ∧ ∀ t ∈ Icc 0 c.h, γ t ∈ closedBall q a :=
    fun q hq => exists_sol_closedBall hlip hh (fun z hz => hF z (hball q hq z hz)) hLh
  refine ⟨fun q hq => (hex q hq).imp fun γ h => ⟨h.1, h.2.1⟩, fun γ hγ h0 => ?_⟩
  -- every solution coincides with the constructed one, hence stays in `E`
  obtain ⟨γ', h0', hγ', hin'⟩ := hex (γ 0) h0
  have heq : EqOn γ' γ (Icc 0 c.h) :=
    IsIntegralCurveOn.eqOn_Icc_of_locallyLipschitz hlip hγ' hγ h0'
  have hE : ∀ t ∈ Icc 0 c.h, Mem2 p c.E (γ t) := fun t ht => by
    rw [← heq ht]; exact hball _ h0 _ (hin' t ht)
  refine ⟨hE, ?_⟩
  -- Taylor with remainder
  have hR : ∀ t ∈ Icc 0 c.h,
      B.Mem p ((c.jE p QB).1.getD (c.N + 1) (ballAr p).zero) (rx Q (γ t) (c.N + 1)) ∧
      B.Mem p ((c.jE p QB).2.getD (c.N + 1) (ballAr p).zero) (ry Q (γ t) (c.N + 1)) :=
    fun t ht => jets_mem hQ (hE t ht) (c.N + 1) (c.N + 1) le_rfl
  set R₁ := (c.jE p QB).1.getD (c.N + 1) (ballAr p).zero
  set R₂ := (c.jE p QB).2.getD (c.N + 1) (ballAr p).zero
  have bnd : ∀ {R : B} {x : ℝ}, B.Mem p R x →
      val p (zval R.s R.m) - (R.r : ℝ) / 2 ^ p ≤ x ∧ x ≤ val p (zval R.s R.m) + (R.r : ℝ) / 2 ^ p :=
    fun {R x} hm => by unfold B.Mem at hm; rw [abs_le] at hm; constructor <;> linarith [hm.1, hm.2]
  obtain ⟨⟨θ₁, hθ₁, e₁⟩, ⟨θ₂, hθ₂, e₂⟩⟩ := taylor_step_real Q hh hγ c.N
    (fun t ht => bnd (hR t ht).1) (fun t ht => bnd (hR t ht).2)
  have mθ : ∀ {R : B} {θ : ℝ}, θ ∈ Icc (val p (zval R.s R.m) - (R.r : ℝ) / 2 ^ p)
      (val p (zval R.s R.m) + (R.r : ℝ) / 2 ^ p) → B.Mem p R θ :=
    fun {R θ} hθ => by unfold B.Mem; rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
  have hH : B.Mem p (c.hB p) c.h := B.mem_ofRat p c.hn c.hd
  have hHn := B.mem_npow p hH (c.N + 1)
  obtain ⟨T₁, T₂⟩ := horner_jets Q (γ 0) c.N c.h
  obtain ⟨j1, j2⟩ := jets_relF hQ h0.1 h0.2 c.N
  have P₁ := horner_rel hH j1
  have P₂ := horner_rel hH j2
  rw [T₁] at P₁; rw [T₂] at P₂
  have out₁ : B.Mem p (c.out p QB).1 (γ c.h).1 := by
    rw [e₁]; exact B.mem_add p P₁ (B.mem_mul p hHn (mθ hθ₁))
  have out₂ : B.Mem p (c.out p QB).2 (γ c.h).2 := by
    rw [e₂]; exact B.mem_add p P₂ (B.mem_mul p hHn (mθ hθ₂))
  exact ⟨mem_of_inclB o1 out₁ (by simp), mem_of_inclB o2 out₂ (by simp)⟩

end H16Num

namespace H16Num

/-- Only the a-priori part of the step check (existence, staying in `E`). -/
def StepCert.aprioriB (p : ℕ) (QB : QF B) (c : StepCert) : Bool :=
  let jE := c.jE p QB
  let F₁ := jE.1.getD 1 (ballAr p).zero
  let F₂ := jE.2.getD 1 (ballAr p).zero
  inclB c.X₀.1 c.A c.E.1 && inclB c.X₀.2 c.A c.E.2 &&
  Nat.ble ((F₁.m + F₁.r) * c.hn) (c.A * c.hd) && Nat.ble ((F₂.m + F₂.r) * c.hn) (c.A * c.hd)

lemma inclB_self (X : B) : inclB X 0 X = true := by simp [inclB]

/-- **Soundness of the a-priori check.** -/
theorem StepCert.apriori_sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q)
    {c : StepCert} (hc : c.aprioriB p QB = true) :
    (∀ q, Mem2 p c.X₀ q → ∃ γ : ℝ → ℝ × ℝ, γ 0 = q ∧
        IsIntegralCurveOn γ (aut Q.field) (Icc 0 c.h)) ∧
    (∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (aut Q.field) (Icc 0 c.h) → Mem2 p c.X₀ (γ 0) →
        ∀ t ∈ Icc 0 c.h, Mem2 p c.E (γ t)) := by
  let c' : StepCert := { c with X₁ := c.out p QB }
  have e : c'.check p QB = (c.aprioriB p QB && inclB (c.out p QB).1 0 (c.out p QB).1 &&
      inclB (c.out p QB).2 0 (c.out p QB).2) := rfl
  have hc' : c'.check p QB = true := by rw [e, hc, inclB_self, inclB_self]; rfl
  obtain ⟨ex, all⟩ := StepCert.check_sound hQ hc'
  exact ⟨ex, fun γ hγ h0 => (all γ hγ h0).1⟩

end H16Num
