/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.Affine
import Hilbert16.Ode.YuZengReturn

/-!
# Certified steps, chains and returns for a *segment* of initial points (milestone M4)

The input of a step is a pair of affine forms `X₀ = (x-form, y-form)`; for a fixed noise value
`δ ∈ [−1, 1]` it denotes one point. The a-priori box `E` (balls) is checked on the ball hull of `X₀`
exactly as in M2; the Taylor polynomial is evaluated in affine arithmetic; the remainder is the
ball remainder from `E`. All soundness statements hold **for each fixed `δ`**, so a whole segment of
initial conditions `{0} × [c − ρ, c + ρ]` is certified by one chain (`δ = (y − c)/ρ`).
-/

open Set

namespace H16Num

/-- Two affine forms (an "affine box"). -/
abbrev AF2 := (B × B) × (B × B)

def AF.Mem2 (p : ℕ) (δ : ℝ) (X : AF2) (q : ℝ × ℝ) : Prop :=
  AF.Mem p δ X.1 q.1 ∧ AF.Mem p δ X.2 q.2

def AF.hull2 (X : AF2) : B × B := (AF.hull X.1, AF.hull X.2)

lemma AF.mem_hull2 {p : ℕ} {δ : ℝ} (hδ : |δ| ≤ 1) {X : AF2} {q : ℝ × ℝ} (h : AF.Mem2 p δ X q) :
    H16Num.Mem2 p (AF.hull2 X) q := ⟨AF.mem_hull hδ h.1, AF.mem_hull hδ h.2⟩

/-- An affine step certificate. -/
structure AStep where
  N : ℕ
  hn : ℕ
  hd : ℕ
  A : ℕ
  X₀ : AF2
  E : B × B
  X₁ : AF2
  deriving Repr

namespace AStep

variable (p : ℕ) (QB : QF B) (c : AStep)

/-- The ball step on the hulls (a-priori data, avoidance, `ẋ` bounds). -/
def ball : StepCert := ⟨c.N, c.hn, c.hd, c.A, AF.hull2 c.X₀, c.E, AF.hull2 c.X₁⟩

/-- Affine jets on the input. -/
def jX : List (B × B) × List (B × B) := (affAr p).jetsF QB.toAF c.X₀.1 c.X₀.2 c.N

/-- Affine Taylor enclosure at a time ball `T`. -/
def outAt (T : B) : AF2 :=
  let jE := c.ball.jE p QB
  let jX := c.jX p QB
  let Hn := B.npow p T (c.N + 1)
  ((affAr p).add ((affAr p).horner jX.1 (AF.ofB T))
      (AF.ofB (B.mul p Hn (jE.1.getD (c.N + 1) (ballAr p).zero))),
   (affAr p).add ((affAr p).horner jX.2 (AF.ofB T))
      (AF.ofB (B.mul p Hn (jE.2.getD (c.N + 1) (ballAr p).zero))))

/-- The affine step checker. -/
def check : Bool :=
  let o := c.outAt p QB (c.ball.hB p)
  c.ball.aprioriB p QB && AF.incl o.1 c.X₁.1 && AF.incl o.2 c.X₁.2

end AStep

theorem AStep.mem_outAt {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {c : AStep}
    {δ : ℝ} (hδ : |δ| ≤ 1)
    {γ : ℝ → ℝ × ℝ} (hγ : IsIntegralCurveOn γ (aut Q.field) (Icc 0 c.ball.h))
    (h0 : AF.Mem2 p δ c.X₀ (γ 0)) (hE : ∀ t ∈ Icc 0 c.ball.h, Mem2 p c.E (γ t))
    {t : ℝ} (ht : t ∈ Icc 0 c.ball.h) {T : B} (hT : B.Mem p T t) :
    AF.Mem2 p δ (c.outAt p QB T) (γ t) := by
  have hS := affAr_sound p hδ
  have hsub : Icc 0 t ⊆ Icc 0 c.ball.h := Icc_subset_Icc le_rfl ht.2
  have hR : ∀ s ∈ Icc 0 t,
      B.Mem p ((c.ball.jE p QB).1.getD (c.N + 1) (ballAr p).zero) (rx Q (γ s) (c.N + 1)) ∧
      B.Mem p ((c.ball.jE p QB).2.getD (c.N + 1) (ballAr p).zero) (ry Q (γ s) (c.N + 1)) :=
    fun s hs => jets_mem hQ (hE s (hsub hs)) (c.N + 1) (c.N + 1) le_rfl
  have bnd : ∀ {R : B} {x : ℝ}, B.Mem p R x →
      val p (zval R.s R.m) - (R.r : ℝ) / 2 ^ p ≤ x ∧ x ≤ val p (zval R.s R.m) + (R.r : ℝ) / 2 ^ p :=
    fun {R x} hm => by unfold B.Mem at hm; rw [abs_le] at hm; constructor <;> linarith [hm.1, hm.2]
  obtain ⟨⟨θ₁, hθ₁, e₁⟩, ⟨θ₂, hθ₂, e₂⟩⟩ := taylor_step_real Q ht.1 (hγ.mono hsub) c.N
    (fun s hs => bnd (hR s hs).1) (fun s hs => bnd (hR s hs).2)
  have mθ : ∀ {R : B} {θ : ℝ}, θ ∈ Icc (val p (zval R.s R.m) - (R.r : ℝ) / 2 ^ p)
      (val p (zval R.s R.m) + (R.r : ℝ) / 2 ^ p) → B.Mem p R θ :=
    fun {R θ} hθ => by unfold B.Mem; rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
  have hHn := B.mem_npow p hT (c.N + 1)
  obtain ⟨T₁, T₂⟩ := horner_jets Q (γ 0) c.N t
  obtain ⟨j1, j2⟩ := Ar.jetsF_relG hS (QF.toAF_encl (δ := δ) hQ) h0.1 h0.2 c.N
  have P₁ := Ar.horner_relG hS (AF.mem_ofB (δ := δ) hT) j1
  have P₂ := Ar.horner_relG hS (AF.mem_ofB (δ := δ) hT) j2
  rw [T₁] at P₁; rw [T₂] at P₂
  refine ⟨?_, ?_⟩
  · rw [e₁]; exact hS.add P₁ (AF.mem_ofB (B.mem_mul p hHn (mθ hθ₁)))
  · rw [e₂]; exact hS.add P₂ (AF.mem_ofB (B.mem_mul p hHn (mθ hθ₂)))

/-- **Soundness of one affine step** (for each fixed `δ`). -/
theorem AStep.check_sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {c : AStep}
    (hc : c.check p QB = true) {δ : ℝ} (hδ : |δ| ≤ 1) :
    (∀ q, AF.Mem2 p δ c.X₀ q → ∃ γ : ℝ → ℝ × ℝ, γ 0 = q ∧
        IsIntegralCurveOn γ (aut Q.field) (Icc 0 c.ball.h)) ∧
    (∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (aut Q.field) (Icc 0 c.ball.h) →
        AF.Mem2 p δ c.X₀ (γ 0) →
        (∀ t ∈ Icc 0 c.ball.h, Mem2 p c.E (γ t)) ∧ AF.Mem2 p δ c.X₁ (γ c.ball.h)) := by
  simp only [AStep.check, Bool.and_eq_true] at hc
  obtain ⟨⟨ha, i1⟩, i2⟩ := hc
  obtain ⟨ex, all⟩ := StepCert.apriori_sound hQ ha
  refine ⟨fun q hq => ex q (AF.mem_hull2 hδ hq), fun γ hγ h0 => ?_⟩
  have hE := all γ hγ (AF.mem_hull2 hδ h0)
  have hh : 0 ≤ c.ball.h := by unfold StepCert.h; positivity
  have ho := AStep.mem_outAt hQ hδ hγ h0 hE ⟨hh, le_rfl⟩ (B.mem_ofRat p c.hn c.hd)
  exact ⟨hE, AF.mem_of_incl i1 ho.1, AF.mem_of_incl i2 ho.2⟩

/-! ### Chains -/

structure AStepData where
  N : ℕ
  hn : ℕ
  hd : ℕ
  A : ℕ
  E : B × B
  X₁ : AF2
  deriving Repr

def AStepData.cert (X₀ : AF2) (s : AStepData) : AStep := ⟨s.N, s.hn, s.hd, s.A, X₀, s.E, s.X₁⟩

/-- The same step as ball data (for times). -/
def AStepData.toSD (s : AStepData) : StepData := ⟨s.N, s.hn, s.hd, s.A, s.E, AF.hull2 s.X₁⟩

def checkChainAff (p : ℕ) (QB : QF B) : AF2 → List AStepData → Bool
  | _, [] => true
  | X₀, s :: ss => ((s.cert X₀).check p QB && (s.cert X₀).ball.avoidB p QB) &&
      checkChainAff p QB s.X₁ ss

def chainLastAff : AF2 → List AStepData → AF2
  | X, [] => X
  | _, s :: ss => chainLastAff s.X₁ ss

noncomputable def chainTimeAff (ss : List AStepData) : ℝ := chainTime (ss.map AStepData.toSD)

lemma chainTimeAff_cons (s : AStepData) (ss : List AStepData) :
    chainTimeAff (s :: ss) = s.toSD.h + chainTimeAff ss := rfl

lemma checkChainAff_append (p : ℕ) (QB : QF B) :
    ∀ (X : AF2) (ss₁ ss₂ : List AStepData),
      checkChainAff p QB X (ss₁ ++ ss₂) =
        (checkChainAff p QB X ss₁ && checkChainAff p QB (chainLastAff X ss₁) ss₂)
  | X, [], ss₂ => by simp [checkChainAff, chainLastAff]
  | X, s :: ss₁, ss₂ => by
    simp only [List.cons_append, checkChainAff, chainLastAff,
      checkChainAff_append p QB s.X₁ ss₁ ss₂, Bool.and_assoc]

lemma chainLastAff_append : ∀ (X : AF2) (ss₁ ss₂ : List AStepData),
    chainLastAff X (ss₁ ++ ss₂) = chainLastAff (chainLastAff X ss₁) ss₂
  | _, [], _ => rfl
  | _, s :: ss₁, ss₂ => chainLastAff_append s.X₁ ss₁ ss₂

lemma checkChainAff_append_of {p : ℕ} {QB : QF B} {X Y : AF2} {ss₁ ss₂ : List AStepData}
    (h₁ : checkChainAff p QB X ss₁ = true) (hl : chainLastAff X ss₁ = Y)
    (h₂ : checkChainAff p QB Y ss₂ = true) : checkChainAff p QB X (ss₁ ++ ss₂) = true := by
  rw [checkChainAff_append, h₁, hl, h₂]; rfl

lemma chainLastAff_append_of {X Y : AF2} {ss₁ ss₂ : List AStepData}
    (hl : chainLastAff X ss₁ = Y) : chainLastAff X (ss₁ ++ ss₂) = chainLastAff Y ss₂ := by
  rw [chainLastAff_append, hl]

/-- **Soundness of an affine chain with avoidance** (each fixed `δ`). -/
theorem checkChainAff_sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {δ : ℝ}
    (hδ : |δ| ≤ 1) :
    ∀ (ss : List AStepData) (X₀ : AF2), checkChainAff p QB X₀ ss = true →
    (∀ q, AF.Mem2 p δ X₀ q → ∃ γ : ℝ → ℝ × ℝ, γ 0 = q ∧
        IsIntegralCurveOn γ (aut Q.field) (Icc 0 (chainTimeAff ss))) ∧
    (∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (aut Q.field) (Icc 0 (chainTimeAff ss)) →
        AF.Mem2 p δ X₀ (γ 0) →
        AF.Mem2 p δ (chainLastAff X₀ ss) (γ (chainTimeAff ss)) ∧
        ∀ t ∈ Ioc 0 (chainTimeAff ss), OffW (γ t))
  | [], X₀, _ => by
    refine ⟨fun q hq => ⟨fun _ => q, rfl, fun t ht => ?_⟩, fun γ _ h0 => ⟨?_, ?_⟩⟩
    · have ht0 : Icc (0 : ℝ) (chainTimeAff []) = {0} := by simp [chainTimeAff, chainTime]
      rw [ht0] at ht ⊢
      obtain rfl : t = 0 := ht
      refine HasFDerivWithinAt.of_not_accPt ?_
      rw [accPt_iff_clusterPt, Filter.inf_principal]
      simp [ClusterPt]
    · simpa [chainTimeAff, chainTime, chainLastAff] using h0
    · intro t ht
      simp only [chainTimeAff, List.map_nil, chainTime, mem_Ioc] at ht; linarith [ht.1, ht.2]
  | s :: ss, X₀, hc => by
    simp only [checkChainAff, Bool.and_eq_true] at hc
    obtain ⟨⟨hstep, hav⟩, hrest⟩ := hc
    obtain ⟨ex₁, all₁⟩ := AStep.check_sound hQ hstep hδ
    obtain ⟨exR, allR⟩ := checkChainAff_sound hQ hδ ss s.X₁ hrest
    have hcs : (s.cert X₀).ball.h = s.toSD.h := rfl
    have hh : 0 ≤ s.toSD.h := by unfold StepData.h; positivity
    have hT : 0 ≤ chainTimeAff ss := chainTime_nonneg _
    rw [hcs] at ex₁ all₁
    rw [chainTimeAff_cons]
    constructor
    · intro q hq
      obtain ⟨γ₁, h0₁, hγ₁⟩ := ex₁ q hq
      have hend := (all₁ γ₁ hγ₁ (by rw [h0₁]; exact hq)).2
      obtain ⟨γ₂, h0₂, hγ₂⟩ := exR (γ₁ s.toSD.h) (show AF.Mem2 p δ s.X₁ _ from hend)
      refine ⟨_, ?_, IsIntegralCurveOn.glue hh hT hγ₁ hγ₂ h0₂⟩
      simp [hh, h0₁]
    · intro γ hγ h0
      have hγ₁ : IsIntegralCurveOn γ (aut Q.field) (Icc 0 s.toSD.h) :=
        hγ.mono (Icc_subset_Icc le_rfl (by linarith))
      obtain ⟨inE, hend⟩ := all₁ γ hγ₁ h0
      have hγ₂ := IsIntegralCurveOn.shift hh hγ
      obtain ⟨hlast, havR⟩ := allR _ hγ₂ (by simpa using (show AF.Mem2 p δ s.X₁ _ from hend))
      refine ⟨by simpa [chainLastAff] using hlast, fun t ht => ?_⟩
      by_cases hts : t ≤ s.toSD.h
      · exact StepCert.avoid_of hQ hav (c := (s.cert X₀).ball) hγ₁ (AF.mem_hull2 hδ h0) inE
          (AF.mem_hull2 hδ hend) t ⟨ht.1, hts⟩
      · have := havR (t - s.toSD.h) ⟨by linarith [not_le.mp hts], by linarith [ht.2]⟩
        simpa using this

/-! ### Crossing for an affine box -/

structure ACross where
  step : AStepData
  c : ℕ
  r : ℕ
  Pln : ℤ
  Pld : ℕ
  Phn : ℤ
  Phd : ℕ
  deriving Repr

namespace ACross

def T1 (d : ACross) : B := ⟨false, d.c - d.r, 0⟩
def T2 (d : ACross) : B := ⟨false, d.c + d.r, 0⟩
def Tb (d : ACross) : B := ⟨false, d.c, d.r⟩
noncomputable def t1 (p : ℕ) (d : ACross) : ℝ := ((d.c - d.r : ℕ) : ℝ) / 2 ^ p
noncomputable def t2 (p : ℕ) (d : ACross) : ℝ := ((d.c + d.r : ℕ) : ℝ) / 2 ^ p

def check (p : ℕ) (QB : QF B) (X₀ : AF2) (d : ACross) : Bool :=
  let sc := d.step.cert X₀
  sc.check p QB && (sc.ball.dxE p QB).negB && Nat.ble d.r d.c && Nat.blt 0 d.step.hd &&
  Nat.ble ((d.c + d.r) * d.step.hd) (d.step.hn * 2 ^ p) &&
  (AF.hull (sc.outAt p QB d.T1).1).posB && (AF.hull (sc.outAt p QB d.T2).1).negB &&
  ballInRat p (AF.hull (sc.outAt p QB d.Tb).2) d.Pln d.Pld d.Phn d.Phd

end ACross

theorem ACross.check_sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q)
    {X₀ : AF2} {d : ACross} (hc : d.check p QB X₀ = true) {δ : ℝ} (hδ : |δ| ≤ 1) :
    (∀ q, AF.Mem2 p δ X₀ q → ∃ γ : ℝ → ℝ × ℝ, γ 0 = q ∧
        IsIntegralCurveOn γ (aut Q.field) (Icc 0 d.step.toSD.h)) ∧
    ∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (aut Q.field) (Icc 0 d.step.toSD.h) →
      AF.Mem2 p δ X₀ (γ 0) →
      ∃ τ ∈ Ioo (d.t1 p) (d.t2 p), (γ τ).1 = 0 ∧ (Q.field (γ τ)).1 < 0 ∧
        (∀ s ∈ Ico 0 τ, 0 < (γ s).1) ∧
        (d.Pln : ℝ) / d.Pld ≤ (γ τ).2 ∧ (γ τ).2 ≤ (d.Phn : ℝ) / d.Phd ∧
        d.step.toSD.h ≥ d.t2 p := by
  simp only [ACross.check, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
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
    show _ ≤ (d.step.hn : ℝ) / d.step.hd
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
  have x1 : 0 < (γ (d.t1 p)).1 :=
    B.pos_of_posB p hp1 (AF.mem_hull hδ (AStep.mem_outAt hQ hδ hγ' h0 hE' h1I m1).1)
  have x2 : (γ (d.t2 p)).1 < 0 :=
    B.neg_of_negB p hp2 (AF.mem_hull hδ (AStep.mem_outAt hQ hδ hγ' h0 hE' h2I m2).1)
  have hcont : ContinuousOn (fun t => (γ t).1) (Icc (d.t1 p) (d.t2 p)) := fun t ht =>
    ((x_hasDeriv hγ' (Icc_subset_Icc h1I.1 h2I.2 ht)).continuousWithinAt).mono
      (Icc_subset_Icc h1I.1 h2I.2)
  obtain ⟨τ, hτ, hx0⟩ := intermediate_value_Icc' h12 hcont ⟨x2.le, x1.le⟩
  have hτ1 : d.t1 p < τ := lt_of_le_of_ne hτ.1 (by rintro rfl; simp only at hx0; linarith)
  have hτ2 : τ < d.t2 p := lt_of_le_of_ne hτ.2 (by rintro rfl; simp only at hx0; linarith)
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
  refine ⟨τ, ⟨hτ1, hτ2⟩, hx0, ?_, ?_, Plo, Phi, h2h⟩
  · rw [← rx_one]
    exact B.neg_of_negB p hneg (jets_mem hQ (hE' τ hτI) (sc.N + 1) 1 (by omega)).1
  · intro s hs
    have := hA ⟨hs.1, hs.2.le.trans hτI.2⟩ hτI hs.2
    simp only at this hx0; linarith

/-! ### Returns for a segment of starting points -/

/-- The starting segment `{0} × [(m − r)/2^p, (m + r)/2^p]` as an affine box. -/
def segBox (m r : ℕ) : AF2 :=
  ((⟨false, 0, 0⟩, ⟨false, 0, 0⟩), (⟨false, m, 0⟩, ⟨false, r, 0⟩))

lemma mem_segBox {p m r : ℕ} (hr : 0 < r) {y : ℝ}
    (hy : y ∈ Icc (((m : ℝ) - r) / 2 ^ p) (((m : ℝ) + r) / 2 ^ p)) :
    ∃ δ : ℝ, |δ| ≤ 1 ∧ AF.Mem2 p δ (segBox m r) ((0 : ℝ), y) := by
  have hu : (0 : ℝ) < 2 ^ p := by positivity
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  set ρ : ℝ := (r : ℝ) / 2 ^ p
  have hρ : 0 < ρ := by positivity
  refine ⟨(y - (m : ℝ) / 2 ^ p) / ρ, ?_, ⟨0, B.mem_zero' p, ?_⟩, ⟨ρ, ?_, ?_⟩⟩
  · rw [abs_div, abs_of_pos hρ, div_le_one hρ, abs_le]
    obtain ⟨h1, h2⟩ := hy
    rw [sub_div] at h1; rw [add_div] at h2
    constructor <;> simp only [ρ] <;> linarith
  · simpa [segBox] using B.mem_zero' p
  · simp [B.Mem, segBox, val, zval, ρ]
  · simp only [B.Mem, segBox, val, zval, Int.cast_natCast, Nat.cast_zero, zero_div]
    rw [mul_div_cancel₀ _ hρ.ne']; simp

/-- **Certified returns for every point of a segment.** -/
theorem yz_seg_return {p m r : ℕ} {ss : List AStepData} {d : ACross} (hr : 0 < r)
    (hc : checkChainAff p (yzQB p) (segBox m r) ss = true)
    (hx : d.check p (yzQB p) (chainLastAff (segBox m r) ss) = true)
    (hlo : 0 < (d.Pln : ℝ) / d.Pld) (hhi : (d.Phn : ℝ) / d.Phd < 1) :
    ∀ y ∈ Icc (((m : ℝ) - r) / 2 ^ p) (((m : ℝ) + r) / 2 ^ p),
      ∃ γ : ℝ → ℝ × ℝ, ∃ τ ∈ Ioo (chainTimeAff ss + d.t1 p) (chainTimeAff ss + d.t2 p),
      ∃ P ∈ Icc ((d.Pln : ℝ) / d.Pld) ((d.Phn : ℝ) / d.Phd),
        ReturnAt yuZengSystem.toFun (verticalSection 0) yzWindow y γ τ P := by
  intro y hy
  obtain ⟨δ, hδ, hX⟩ := mem_segBox hr hy
  have hQ := yzQB_encl p
  obtain ⟨exC, allC⟩ := checkChainAff_sound hQ hδ ss _ hc
  obtain ⟨exX, allX⟩ := ACross.check_sound hQ hx hδ
  have hT : 0 ≤ chainTimeAff ss := chainTime_nonneg _
  have hh : 0 ≤ d.step.toSD.h := by unfold StepData.h; positivity
  obtain ⟨γ₁, h0₁, hγ₁⟩ := exC _ hX
  have hend := (allC γ₁ hγ₁ (by rw [h0₁]; exact hX)).1
  obtain ⟨γ₂, h0₂, hγ₂⟩ := exX _ hend
  set γ := fun t => if t ≤ chainTimeAff ss then γ₁ t else γ₂ (t - chainTimeAff ss)
  have hγ : IsIntegralCurveOn γ (aut yzQ.field) (Icc 0 (chainTimeAff ss + d.step.toSD.h)) :=
    IsIntegralCurveOn.glue hT hh hγ₁ hγ₂ h0₂
  have h0 : γ 0 = ((0 : ℝ), y) := by simp [γ, hT, h0₁]
  have hγC : IsIntegralCurveOn γ (aut yzQ.field) (Icc 0 (chainTimeAff ss)) :=
    hγ.mono (Icc_subset_Icc le_rfl (by linarith))
  obtain ⟨hlast, hav⟩ := allC γ hγC (by rw [h0]; exact hX)
  obtain ⟨τ', ⟨hτ1, hτ2⟩, hx0, -, hpos, hPlo, hPhi, ht2h⟩ :=
    allX _ (IsIntegralCurveOn.shift hT hγ) (by simpa using hlast)
  have ht1 : 0 ≤ d.t1 p := by unfold ACross.t1; positivity
  refine ⟨γ, chainTimeAff ss + τ', ⟨by linarith, by linarith⟩, (γ (chainTimeAff ss + τ')).2,
    ⟨hPlo, hPhi⟩, ⟨by linarith, ?_, ?_, ⟨by linarith, by linarith⟩, ?_, ?_⟩⟩
  · rw [← yzQ_field]; exact hγ.mono (Icc_subset_Icc le_rfl (by linarith))
  · rw [h0]; rfl
  · simp only [verticalSection]; exact Prod.ext hx0 rfl
  · intro t ht
    refine offW_not_mem ?_ (fun z hz => hz.1)
    by_cases hts : t ≤ chainTimeAff ss
    · exact hav t ⟨ht.1, hts⟩
    · have := hpos (t - chainTimeAff ss) ⟨by linarith [not_le.mp hts], by linarith [ht.2]⟩
      intro h0'; simp only [add_sub_cancel] at this; exact absurd h0' this.ne'

/-! ### From pointwise returns to a `LocalPoincareMap` -/

/-- **Assembling a local Poincaré map** from certified returns at every point of `[a, b]`. -/
theorem exists_localPoincareMap_of_returns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {σ : ℝ → E} {J : Set ℝ} {a b c : ℝ} (hsub : Icc a b ⊆ J)
    (h : ∀ y ∈ Icc a b, ∃ γ : ℝ → E, ∃ τ P : ℝ, ReturnAt f σ J y γ τ P ∧ c ≤ τ) :
    ∃ Φ : LocalPoincareMap f σ J a b, ∀ y ∈ Icc a b, c ≤ Φ.τ y := by
  choose! γ τ P hR hc using h
  exact ⟨⟨P, τ, γ, hsub, fun y hy => (hR y hy).τ_pos, fun y hy => (hR y hy).solves,
    fun y hy => (hR y hy).init, fun y hy => (hR y hy).ret_mem, fun y hy => (hR y hy).ret,
    fun y hy => (hR y hy).avoid⟩, hc⟩

/-- Every local Poincaré map agrees with certified returns: a uniform lower bound on certified
return times is a lower bound for `Φ.τ`. -/
theorem τ_lb_of_returns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} (hf : LocallyLipschitz f) {σ : ℝ → E} {J : Set ℝ} {a b c : ℝ}
    (hσ : InjOn σ J) (Φ : LocalPoincareMap f σ J a b)
    (h : ∀ y ∈ Icc a b, ∃ γ : ℝ → E, ∃ τ P : ℝ, ReturnAt f σ J y γ τ P ∧ c ≤ τ) :
    ∀ y ∈ Icc a b, c ≤ Φ.τ y := by
  intro y hy
  obtain ⟨γ, τ, P, hR, hc⟩ := h y hy
  obtain ⟨e, -⟩ := LocalPoincareMap.eq_of_return hf Φ hσ hy hR.solves le_rfl hR.τ_pos hR.init
    hR.ret hR.ret_mem hR.avoid
  rw [e]; exact hc

end H16Num
