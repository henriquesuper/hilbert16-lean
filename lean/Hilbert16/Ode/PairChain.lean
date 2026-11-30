/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.PairStep

/-!
# Pair chains, the pair crossing step, and divided differences of `P` (milestone M5)

* `checkChainP`, `checkChainP_sound`: chains of pair steps.
* `PCross`, `PCross.sound`: the last step of a pair across the section, with the window lemma:
  `m·ε ≤ y₂(s₂) − y₁(s₁) ≤ M·ε` for the crossing times `s₁, s₂`.
* `yz_seg_return2`: the M4 segment returns, keeping the solution on the whole certified interval.
* **`yz_seg_divDiff`**: for every local Poincaré map, `DDOn Φ.P m M u v` on a segment.
-/

open Set

namespace H16Num

/-! ### Chains -/

structure PStepData where
  N : ℕ
  hn : ℕ
  hd : ℕ
  A : ℕ
  E : B × B
  AD : ℕ
  ED : B × B
  Z₁ : KF2
  deriving Repr

def PStepData.cert (Z₀ : KF2) (s : PStepData) : PStep :=
  ⟨s.N, s.hn, s.hd, s.A, s.E, s.AD, s.ED, Z₀, s.Z₁⟩

def PStepData.toSD (s : PStepData) : StepData := ⟨s.N, s.hn, s.hd, s.A, s.E, s.E⟩

def checkChainP (p : ℕ) (QB : QF B) (K Rho : B) : KF2 → List PStepData → Bool
  | _, [] => true
  | Z, s :: ss => (s.cert Z).check p QB K Rho && checkChainP p QB K Rho s.Z₁ ss

def chainLastP : KF2 → List PStepData → KF2
  | Z, [] => Z
  | _, s :: ss => chainLastP s.Z₁ ss

noncomputable def chainTimeP (ss : List PStepData) : ℝ := chainTime (ss.map PStepData.toSD)

lemma checkChainP_append (p : ℕ) (QB : QF B) (K Rho : B) :
    ∀ (Z : KF2) (ss₁ ss₂ : List PStepData),
      checkChainP p QB K Rho Z (ss₁ ++ ss₂) =
        (checkChainP p QB K Rho Z ss₁ && checkChainP p QB K Rho (chainLastP Z ss₁) ss₂)
  | Z, [], ss₂ => by simp [checkChainP, chainLastP]
  | Z, s :: ss₁, ss₂ => by
    simp only [List.cons_append, checkChainP, chainLastP,
      checkChainP_append p QB K Rho s.Z₁ ss₁ ss₂, Bool.and_assoc]

lemma chainLastP_append : ∀ (Z : KF2) (ss₁ ss₂ : List PStepData),
    chainLastP Z (ss₁ ++ ss₂) = chainLastP (chainLastP Z ss₁) ss₂
  | _, [], _ => rfl
  | _, s :: ss₁, ss₂ => chainLastP_append s.Z₁ ss₁ ss₂

lemma checkChainP_append_of {p : ℕ} {QB : QF B} {K Rho : B} {Z Y : KF2} {ss₁ ss₂ : List PStepData}
    (h₁ : checkChainP p QB K Rho Z ss₁ = true) (hl : chainLastP Z ss₁ = Y)
    (h₂ : checkChainP p QB K Rho Y ss₂ = true) : checkChainP p QB K Rho Z (ss₁ ++ ss₂) = true := by
  rw [checkChainP_append, h₁, hl, h₂]; rfl

lemma chainLastP_append_of {Z Y : KF2} {ss₁ ss₂ : List PStepData}
    (hl : chainLastP Z ss₁ = Y) : chainLastP Z (ss₁ ++ ss₂) = chainLastP Y ss₂ := by
  rw [chainLastP_append, hl]

theorem checkChainP_sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {K Rho : B}
    {δ ε : ℝ} (hδ : |δ| ≤ 1) (hε : 0 < ε) (hK : B.Mem p K (ε ^ 2 / 4))
    (hR₁ : B.Mem p Rho (-(ε / 2))) (hR₂ : B.Mem p Rho (ε / 2)) :
    ∀ (ss : List PStepData) (Z₀ : KF2), checkChainP p QB K Rho Z₀ ss = true →
    ∀ Γ₁ Γ₂ : ℝ → ℝ × ℝ, IsIntegralCurveOn Γ₁ (aut Q.field) (Icc 0 (chainTimeP ss)) →
      IsIntegralCurveOn Γ₂ (aut Q.field) (Icc 0 (chainTimeP ss)) →
      PMem p δ ε Z₀ (Γ₁ 0) (Γ₂ 0) →
      PMem p δ ε (chainLastP Z₀ ss) (Γ₁ (chainTimeP ss)) (Γ₂ (chainTimeP ss))
  | [], Z₀, _ => fun Γ₁ Γ₂ _ _ h0 => by simpa [chainTimeP, chainTime, chainLastP] using h0
  | s :: ss, Z₀, hc => by
    intro Γ₁ Γ₂ h₁ h₂ h0
    simp only [checkChainP, Bool.and_eq_true] at hc
    obtain ⟨hstep, hrest⟩ := hc
    have hcs : (s.cert Z₀).h = s.toSD.h := rfl
    have hh : 0 ≤ s.toSD.h := by unfold StepData.h; positivity
    have hT : 0 ≤ chainTimeP ss := chainTime_nonneg _
    have e : chainTimeP (s :: ss) = s.toSD.h + chainTimeP ss := rfl
    rw [e] at h₁ h₂ ⊢
    have hm : Icc 0 (s.cert Z₀).h ⊆ Icc 0 (s.toSD.h + chainTimeP ss) :=
      Icc_subset_Icc le_rfl (by rw [hcs]; linarith)
    have hend := PStep.check_sound hQ hstep hδ hε hK hR₁ hR₂ (h₁.mono hm) (h₂.mono hm) h0
    rw [hcs] at hend
    have := checkChainP_sound hQ hδ hε hK hR₁ hR₂ ss s.Z₁ hrest _ _
      (IsIntegralCurveOn.shift hh h₁) (IsIntegralCurveOn.shift hh h₂)
      (by simpa using (show PMem p δ ε s.Z₁ _ _ from hend))
    simpa [chainLastP] using this

/-! ### The pair crossing step -/

/-- The window error bound `2ρ · Dₓ² · L · f₁ / f₀²` (all in units of `2^{-p}`). -/
def errQ (p Rr DA Lb Fm Fr : ℕ) : ℚ :=
  2 * Rr * DA ^ 2 * Lb * (Fm + Fr) / ((2 : ℚ) ^ p) ^ 3 / ((Fm : ℚ) - Fr) ^ 2

structure PCross where
  step : PStepData
  c : ℕ
  r : ℕ
  mn : ℤ
  md : ℕ
  Mn : ℤ
  Md : ℕ
  deriving Repr

namespace PCross

noncomputable def t1 (p : ℕ) (d : PCross) : ℝ := ((d.c - d.r : ℕ) : ℝ) / 2 ^ p
noncomputable def t2 (p : ℕ) (d : PCross) : ℝ := ((d.c + d.r : ℕ) : ℝ) / 2 ^ p

def check (p : ℕ) (QB : QF B) (K Rho : B) (Z₀ : KF2) (d : PCross) : Bool :=
  let sc := d.step.cert Z₀
  let F := (sc.ball p Rho).dxE p QB
  let o := sc.outAt p QB K ⟨false, d.c, d.r⟩
  let DyB := AF.hull o.2.2
  let DxB := AF.hull o.1.2
  let Lb := B.add QB.b₁ (B.add (B.mul p QB.b₃ d.step.E.1) (B.mul p QB.b₄ d.step.E.2))
  let err := errQ p Rho.r (DxB.m + DxB.r) (Lb.m + Lb.r) F.m F.r
  sc.check p QB K Rho && F.negB && Nat.ble d.r d.c &&
  Nat.ble ((d.c + d.r) * d.step.hd) (d.step.hn * 2 ^ p) &&
  decide ((d.mn : ℚ) / d.md ≤ ((zval DyB.s DyB.m : ℚ) - DyB.r) / 2 ^ p - err) &&
  decide (((zval DyB.s DyB.m : ℚ) + DyB.r) / 2 ^ p + err ≤ (d.Mn : ℚ) / d.Md)

end PCross

lemma neg_bounds {p : ℕ} {F : B} (hF : F.negB = true) {x : ℝ} (hx : B.Mem p F x) :
    x ≤ -(((F.m : ℝ) - F.r) / 2 ^ p) ∧ 0 < ((F.m : ℝ) - F.r) / 2 ^ p := by
  obtain ⟨s, m, r⟩ := F
  simp only [B.negB, Bool.and_eq_true, Nat.blt_eq] at hF
  obtain ⟨rfl, hrm⟩ := hF
  have hu : (0 : ℝ) < 2 ^ p := by positivity
  unfold B.Mem val at hx
  simp only [zval, Int.cast_neg, Int.cast_natCast] at hx
  rw [abs_le] at hx
  have hrm' : (r : ℝ) < m := by exact_mod_cast hrm
  refine ⟨?_, div_pos (by linarith) hu⟩
  have : -(((m : ℝ) - r) / 2 ^ p) = -(m : ℝ) / 2 ^ p + r / 2 ^ p := by ring
  rw [this]; linarith [hx.2]

lemma mem_timeBall {p c r : ℕ} (hrc : r ≤ c) {s : ℝ}
    (hs : s ∈ Icc (((c - r : ℕ) : ℝ) / 2 ^ p) (((c + r : ℕ) : ℝ) / 2 ^ p)) :
    B.Mem p ⟨false, c, r⟩ s := by
  have hc' : ((c - r : ℕ) : ℝ) = (c : ℝ) - r := by push_cast [Nat.cast_sub hrc]; ring
  obtain ⟨a1, a2⟩ := hs
  rw [hc', sub_div] at a1; push_cast at a2; rw [add_div] at a2
  simp only [B.Mem, val, zval, Int.cast_natCast]
  rw [abs_le]; constructor <;> linarith

/-- **Soundness of the pair crossing step (divided-difference window).** -/
theorem PCross.sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) (hb2 : Q.b₂ = 0)
    (hb5 : Q.b₅ = 0) {K Rho : B} {Z₀ : KF2} {d : PCross} (hc : d.check p QB K Rho Z₀ = true)
    {δ ε : ℝ} (hδ : |δ| ≤ 1) (hε : 0 < ε) (hK : B.Mem p K (ε ^ 2 / 4))
    (hR₁ : B.Mem p Rho (-(ε / 2))) (hR₂ : B.Mem p Rho (ε / 2))
    (hεR : ε ≤ 2 * (Rho.r : ℝ) / 2 ^ p)
    {Γ₁ Γ₂ : ℝ → ℝ × ℝ} (h₁ : IsIntegralCurveOn Γ₁ (aut Q.field) (Icc 0 (d.step.cert Z₀).h))
    (h₂ : IsIntegralCurveOn Γ₂ (aut Q.field) (Icc 0 (d.step.cert Z₀).h))
    (h0 : PMem p δ ε Z₀ (Γ₁ 0) (Γ₂ 0)) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (d.t1 p) (d.t2 p))
    (hs₂ : s₂ ∈ Icc (d.t1 p) (d.t2 p)) (hx₁ : (Γ₁ s₁).1 = 0) (hx₂ : (Γ₂ s₂).1 = 0) :
    (d.mn : ℝ) / d.md * ε ≤ (Γ₂ s₂).2 - (Γ₁ s₁).2 ∧
      (Γ₂ s₂).2 - (Γ₁ s₁).2 ≤ (d.Mn : ℝ) / d.Md * ε := by
  set sc := d.step.cert Z₀ with hsc
  set F := (sc.ball p Rho).dxE p QB with hF
  set o := sc.outAt p QB K ⟨false, d.c, d.r⟩ with ho
  set DyB := AF.hull o.2.2 with hDyB
  set DxB := AF.hull o.1.2 with hDxB
  set Lb := B.add QB.b₁ (B.add (B.mul p QB.b₃ d.step.E.1) (B.mul p QB.b₄ d.step.E.2)) with hLb
  set err := errQ p Rho.r (DxB.m + DxB.r) (Lb.m + Lb.r) F.m F.r with herr
  have hc' : (sc.check p QB K Rho && F.negB && Nat.ble d.r d.c &&
      Nat.ble ((d.c + d.r) * d.step.hd) (d.step.hn * 2 ^ p) &&
      decide ((d.mn : ℚ) / d.md ≤ ((zval DyB.s DyB.m : ℚ) - DyB.r) / 2 ^ p - err) &&
      decide (((zval DyB.s DyB.m : ℚ) + DyB.r) / 2 ^ p + err ≤ (d.Mn : ℚ) / d.Md)) = true := hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨hstep, hneg⟩, hrc⟩, ht2⟩, qlo⟩, qhi⟩ := hc'
  rw [Nat.ble_eq] at hrc ht2
  have qlo' := of_decide_eq_true qlo
  have qhi' := of_decide_eq_true qhi
  -- step soundness
  have hstep' := hstep
  unfold PStep.check at hstep'
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at hstep'
  obtain ⟨⟨⟨⟨⟨ha, hdap⟩, -⟩, -⟩, -⟩, -⟩ := hstep'
  obtain ⟨hE, hout⟩ := PStep.sound hQ ha hdap hδ hε hK hR₁ hR₂ h₁ h₂ h0
  have hu : (0 : ℝ) < 2 ^ p := by positivity
  -- times
  have hd0 : 0 < d.step.hd := by
    have := hdap; unfold PStep.dapB at this
    simp only [Bool.and_eq_true, Nat.blt_eq] at this; exact this.2
  have h1nn : 0 ≤ d.t1 p := by unfold PCross.t1; positivity
  have h2h : d.t2 p ≤ sc.h := by
    change _ ≤ (d.step.hn : ℝ) / d.step.hd
    unfold PCross.t2
    have hdR : (0 : ℝ) < d.step.hd := by exact_mod_cast hd0
    rw [div_le_div_iff₀ hu hdR]
    have : (((d.c + d.r) * d.step.hd : ℕ) : ℝ) ≤ ((d.step.hn * 2 ^ p : ℕ) : ℝ) := by
      exact_mod_cast ht2
    push_cast at this ⊢; linarith
  have hs₁I : s₁ ∈ Icc 0 sc.h := ⟨h1nn.trans hs₁.1, hs₁.2.trans h2h⟩
  have hs₂I : s₂ ∈ Icc 0 sc.h := ⟨h1nn.trans hs₂.1, hs₂.2.trans h2h⟩
  -- enclosures at s₁
  obtain ⟨⟨-, mDx⟩, ⟨-, mDy⟩⟩ := hout s₁ hs₁I _ (mem_timeBall hrc hs₁)
  have bDx := abs_le_of_mem (AF.mem_hull hδ mDx)
  have bDy := bnd_of_mem (AF.mem_hull hδ mDy)
  -- field bounds on the box
  have hQ' := hQ
  obtain ⟨-, -, -, -, -, qb1, -, qb3, qb4, -⟩ := hQ'
  have hW : ∀ t ∈ Icc 0 sc.h, (Q.field (Γ₂ t)).1 ≤ -(((F.m : ℝ) - F.r) / 2 ^ p) ∧
      |(Q.field (Γ₂ t)).1| ≤ ((F.m + F.r : ℕ) : ℝ) / 2 ^ p ∧
      |Q.b₁ + Q.b₃ * (Γ₂ t).1 + Q.b₄ * (Γ₂ t).2| ≤ ((Lb.m + Lb.r : ℕ) : ℝ) / 2 ^ p := by
    intro t ht
    have hE₂ := (hE t ht).2
    have j := (jets_mem hQ hE₂ (sc.N + 1) 1 (by omega)).1
    rw [rx_one] at j
    have hl := B.mem_add p qb1 (B.mem_add p (B.mem_mul p qb3 hE₂.1) (B.mem_mul p qb4 hE₂.2))
    refine ⟨(neg_bounds hneg j).1, abs_le_of_mem j, ?_⟩
    rw [add_assoc]; exact abs_le_of_mem hl
  have hf0 : 0 < ((F.m : ℝ) - F.r) / 2 ^ p := by
    have j := (jets_mem hQ (hE 0 ⟨le_rfl, hs₁I.1.trans hs₁I.2⟩).2 (sc.N + 1) 1 (by omega)).1
    exact (neg_bounds hneg j).2
  have hm' : ((F.m : ℝ) - F.r) ≠ 0 := by
    intro h0'; rw [h0', zero_div] at hf0; exact lt_irrefl _ hf0
  have hwin := window_divDiff Q hb2 hb5 h₂ hf0 hW hs₁I hs₂I hx₁ hx₂ hε
  -- error bound
  set Dx := ((Γ₂ s₁).1 - (Γ₁ s₁).1) / ε
  set Dy := ((Γ₂ s₁).2 - (Γ₁ s₁).2) / ε
  set f₀ := ((F.m : ℝ) - F.r) / 2 ^ p
  set f₁ := ((F.m + F.r : ℕ) : ℝ) / 2 ^ p
  set L := ((Lb.m + Lb.r : ℕ) : ℝ) / 2 ^ p
  set DA := ((DxB.m + DxB.r : ℕ) : ℝ) / 2 ^ p
  have hL0 : 0 ≤ L := by positivity
  have hf₁ : 0 ≤ f₁ := by positivity
  have hC : 0 ≤ L * f₁ / f₀ ^ 2 := by positivity
  have hDx2 : Dx ^ 2 ≤ DA ^ 2 := by
    rw [← sq_abs Dx]; exact pow_le_pow_left₀ (abs_nonneg _) bDx 2
  have herrR : ε * Dx ^ 2 * (L * f₁ / f₀ ^ 2) ≤ (err : ℝ) := by
    have e : (err : ℝ) = 2 * (Rho.r : ℝ) / 2 ^ p * DA ^ 2 * (L * f₁ / f₀ ^ 2) := by
      rw [herr, errQ]
      push_cast
      simp only [f₀, f₁, L, DA]
      push_cast
      field_simp
    rw [e]
    have : 0 ≤ DA ^ 2 := sq_nonneg _
    calc ε * Dx ^ 2 * (L * f₁ / f₀ ^ 2) ≤ (2 * (Rho.r : ℝ) / 2 ^ p) * DA ^ 2 * (L * f₁ / f₀ ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ hC
          exact mul_le_mul hεR hDx2 (sq_nonneg _) (by positivity)
      _ = _ := rfl
  have qlo'' : ((d.mn : ℚ) / d.md : ℝ) ≤ ((((zval DyB.s DyB.m : ℚ) - DyB.r) / 2 ^ p - err : ℚ) : ℝ) := by
    exact_mod_cast qlo'
  have qhi'' : ((((zval DyB.s DyB.m : ℚ) + DyB.r) / 2 ^ p + err : ℚ) : ℝ) ≤ ((d.Mn : ℚ) / d.Md : ℝ) := by
    exact_mod_cast qhi'
  push_cast at qlo'' qhi''
  simp only [val] at bDy
  rw [abs_le] at hwin
  have eA : (Γ₂ s₂).2 - (Γ₁ s₁).2 = ε * (((Γ₂ s₂).2 - (Γ₁ s₁).2) / ε) := by field_simp
  have lo : (d.mn : ℝ) / d.md ≤ ((Γ₂ s₂).2 - (Γ₁ s₁).2) / ε := by
    have : ((zval DyB.s DyB.m : ℝ) - DyB.r) / 2 ^ p = (zval DyB.s DyB.m : ℝ) / 2 ^ p - (DyB.r : ℝ) / 2 ^ p := by ring
    linarith [hwin.1, bDy.1]
  have hi : ((Γ₂ s₂).2 - (Γ₁ s₁).2) / ε ≤ (d.Mn : ℝ) / d.Md := by
    have : ((zval DyB.s DyB.m : ℝ) + DyB.r) / 2 ^ p = (zval DyB.s DyB.m : ℝ) / 2 ^ p + (DyB.r : ℝ) / 2 ^ p := by ring
    linarith [hwin.2, bDy.2]
  constructor
  · rw [eA, mul_comm]; exact mul_le_mul_of_nonneg_left lo hε.le
  · rw [eA, mul_comm ((d.Mn : ℝ) / d.Md)]; exact mul_le_mul_of_nonneg_left hi hε.le

end H16Num
