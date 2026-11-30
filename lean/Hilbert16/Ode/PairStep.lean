/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.PairBasic

/-!
# Certified steps for a *pair* of solutions (milestone M5)

State of a pair `(Γ₁, Γ₂)`, per coordinate: a κ-affine number `(m, D)` (two affine forms in the
segment noise `δ`) enclosing the midpoint `(Γ₁ + Γ₂)/2` and the divided difference
`(Γ₂ − Γ₁)/ε`.  One step:

* positions: both `Γᵢ(0)` lie in `pos2` (`m ± ρ·D`), and the M2 a-priori check gives a box `E`;
* divided difference a-priori box `ED` (**barrier lemma** `barrier_norm`): if `|D'| ≤ L` while `D`
  stays within `A` of `D(0)`, and `L h < A`, then it stays there on `[0, h]`;
* Taylor polynomial in κ-affine arithmetic, remainder from the ball κ-jets on `(E, ED)`.

`PStep.sound`: for every `t ∈ [0, h]` and time ball `T ∋ t`, `outAt T` encloses the pair at `t`.
-/

open Set

namespace H16Num

/-! ### Barrier lemma -/

theorem barrier_norm {Dv Dv' : ℝ → ℝ × ℝ} {h a L : ℝ} (hh : 0 < h)
    (hD : ∀ t ∈ Icc 0 h, HasDerivWithinAt Dv (Dv' t) (Icc 0 h) t) (hL : 0 ≤ L) (hLa : L * h < a)
    (hb : ∀ t ∈ Icc 0 h, ‖Dv t - Dv 0‖ ≤ a → ‖Dv' t‖ ≤ L) :
    ∀ t ∈ Icc 0 h, ‖Dv t - Dv 0‖ ≤ a := by
  have ha : 0 < a := lt_of_le_of_lt (mul_nonneg hL hh.le) hLa
  set lam := a / h with hlam
  have hlamL : L < lam := by rw [hlam, lt_div_iff₀ hh]; exact hLa
  have hcont : ContinuousOn (fun t => Dv t - Dv 0) (Icc 0 h) :=
    fun t ht => ((hD t ht).continuousWithinAt).sub continuousWithinAt_const
  have key := image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f' := Dv') (B := fun t => lam * t)
    (B' := fun _ => lam) hcont
    (fun x hx => ((hD x ⟨hx.1, hx.2.le⟩).sub_const (Dv 0)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)) (by simp) (continuousOn_const.mul continuousOn_id)
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul lam).hasDerivWithinAt)
    (fun x hx he => by
      have hxa : lam * x ≤ a := by
        rw [hlam, div_mul_eq_mul_div, div_le_iff₀ hh]; nlinarith [hx.2.le, hx.1]
      exact lt_of_le_of_lt (hb x ⟨hx.1, hx.2.le⟩ (he ▸ hxa)) hlamL)
  intro t ht
  refine (key ht).trans ?_
  show lam * t ≤ a
  rw [hlam, div_mul_eq_mul_div, div_le_iff₀ hh]; nlinarith [ht.2, ht.1]

/-! ### States -/

abbrev KF := (B × B) × (B × B)
abbrev KF2 := KF × KF

/-- `Z` encloses the pair `(q₁, q₂)` (midpoint and `ε`-divided difference, per coordinate). -/
def PMem (p : ℕ) (δ ε : ℝ) (Z : KF2) (q₁ q₂ : ℝ × ℝ) : Prop :=
  KR (AF.Mem p δ) ε Z.1 (q₁.1, q₂.1) ∧ KR (AF.Mem p δ) ε Z.2 (q₁.2, q₂.2)

/-- A ball containing both points: `m ± ρ·D` (`Rho ∋ ±ε/2`). -/
def posB (p : ℕ) (Rho : B) (z : KF) : B := B.add (AF.hull z.1) (B.mul p Rho (AF.hull z.2))
def pos2 (p : ℕ) (Rho : B) (Z : KF2) : B × B := (posB p Rho Z.1, posB p Rho Z.2)

lemma mem_posB {p : ℕ} {δ ε : ℝ} (hδ : |δ| ≤ 1) (hε : ε ≠ 0) {Rho : B}
    (hR₁ : B.Mem p Rho (-(ε / 2))) (hR₂ : B.Mem p Rho (ε / 2)) {z : KF} {a b : ℝ}
    (h : KR (AF.Mem p δ) ε z (a, b)) : B.Mem p (posB p Rho z) a ∧ B.Mem p (posB p Rho z) b := by
  have hm := AF.mem_hull hδ h.1
  have hd := AF.mem_hull hδ h.2
  have e₁ : a = (a + b) / 2 + -(ε / 2) * ((b - a) / ε) := by field_simp; ring
  have e₂ : b = (a + b) / 2 + ε / 2 * ((b - a) / ε) := by field_simp; ring
  exact ⟨by rw [e₁]; exact B.mem_add p hm (B.mem_mul p hR₁ hd),
    by rw [e₂]; exact B.mem_add p hm (B.mem_mul p hR₂ hd)⟩

/-! ### One coordinate of the Taylor step -/

lemma bnd_of_mem {p : ℕ} {R : B} {x : ℝ} (hm : B.Mem p R x) :
    val p (zval R.s R.m) - (R.r : ℝ) / 2 ^ p ≤ x ∧ x ≤ val p (zval R.s R.m) + (R.r : ℝ) / 2 ^ p := by
  unfold B.Mem at hm; rw [abs_le] at hm; constructor <;> linarith [hm.1, hm.2]

lemma mem_of_bnd {p : ℕ} {R : B} {θ : ℝ}
    (hθ : θ ∈ Icc (val p (zval R.s R.m) - (R.r : ℝ) / 2 ^ p) (val p (zval R.s R.m) + (R.r : ℝ) / 2 ^ p)) :
    B.Mem p R θ := by
  unfold B.Mem; rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]

theorem kr_coord {p : ℕ} {δ ε : ℝ} (hδ : |δ| ≤ 1) (hε : ε ≠ 0) {t : ℝ} (ht : 0 ≤ t) (N : ℕ)
    (r₁ r₂ : ℕ → ℝ → ℝ)
    (hr₁ : ∀ k, ∀ s ∈ Icc 0 t, HasDerivWithinAt (r₁ k) (((k : ℝ) + 1) * r₁ (k + 1) s) (Icc 0 t) s)
    (hr₂ : ∀ k, ∀ s ∈ Icc 0 t, HasDerivWithinAt (r₂ k) (((k : ℝ) + 1) * r₂ (k + 1) s) (Icc 0 t) s)
    {a : KF} (ha : KR (AF.Mem p δ) ε a (∑ k ∈ Finset.range (N + 1), r₁ k 0 * t ^ k,
      ∑ k ∈ Finset.range (N + 1), r₂ k 0 * t ^ k))
    {Hn : B} (hHn : B.Mem p Hn (t ^ (N + 1))) {R : B × B}
    (hR : ∀ s ∈ Icc 0 t, KP.Mem p ε R (r₁ (N + 1) s, r₂ (N + 1) s)) :
    KR (AF.Mem p δ) ε ((affAr p).add a.1 (AF.ofB (B.mul p Hn R.1)),
      (affAr p).add a.2 (AF.ofB (B.mul p Hn R.2))) (r₁ 0 t, r₂ 0 t) := by
  have hS := affAr_sound p hδ
  set cm : ℕ → ℝ → ℝ := fun k s => (r₁ k s + r₂ k s) / 2
  set cd : ℕ → ℝ → ℝ := fun k s => (r₂ k s - r₁ k s) / ε
  have hcm : ∀ k, ∀ s ∈ Icc 0 t, HasDerivWithinAt (cm k) (((k : ℝ) + 1) * cm (k + 1) s) (Icc 0 t) s :=
    fun k s hs => by
      have := ((hr₁ k s hs).add (hr₂ k s hs)).div_const 2
      convert this using 1; simp only [cm]; ring
  have hcd : ∀ k, ∀ s ∈ Icc 0 t, HasDerivWithinAt (cd k) (((k : ℝ) + 1) * cd (k + 1) s) (Icc 0 t) s :=
    fun k s hs => by
      have := ((hr₂ k s hs).sub (hr₁ k s hs)).div_const ε
      convert this using 1; simp only [cd]; ring
  obtain ⟨θm, hθm, em⟩ := taylor_seq_real ht N cm _ _ hcm (fun s hs => bnd_of_mem (hR s hs).1)
  obtain ⟨θd, hθd, ed⟩ := taylor_seq_real ht N cd _ _ hcd (fun s hs => bnd_of_mem (hR s hs).2)
  have sm : ∑ k ∈ Finset.range (N + 1), cm k 0 * t ^ k =
      ((∑ k ∈ Finset.range (N + 1), r₁ k 0 * t ^ k) + ∑ k ∈ Finset.range (N + 1), r₂ k 0 * t ^ k) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by simp only [cm]; ring
  have sd : ∑ k ∈ Finset.range (N + 1), cd k 0 * t ^ k =
      ((∑ k ∈ Finset.range (N + 1), r₂ k 0 * t ^ k) - ∑ k ∈ Finset.range (N + 1), r₁ k 0 * t ^ k) / ε := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by simp only [cd]; ring
  rw [sm] at em; rw [sd] at ed
  refine ⟨?_, ?_⟩
  · change AF.Mem p δ _ ((r₁ 0 t + r₂ 0 t) / 2)
    have : (r₁ 0 t + r₂ 0 t) / 2 = cm 0 t := rfl
    rw [this, em]
    exact hS.add ha.1 (AF.mem_ofB (B.mem_mul p hHn (mem_of_bnd hθm)))
  · change AF.Mem p δ _ ((r₂ 0 t - r₁ 0 t) / ε)
    have : (r₂ 0 t - r₁ 0 t) / ε = cd 0 t := rfl
    rw [this, ed]
    exact hS.add ha.2 (AF.mem_ofB (B.mem_mul p hHn (mem_of_bnd hθd)))

/-- The pair Horner sum is the pair of real Taylor polynomials. -/
lemma pair_horner (Q : QF ℝ) (q₁ q₂ : ℝ × ℝ) (N : ℕ) (t : ℝ) :
    pairAr.horner (pairAr.jets Q.dup (q₁.1, q₂.1) (q₁.2, q₂.2) N).1 (t, t) =
      (∑ k ∈ Finset.range (N + 1), rx Q q₁ k * t ^ k, ∑ k ∈ Finset.range (N + 1), rx Q q₂ k * t ^ k) ∧
    pairAr.horner (pairAr.jets Q.dup (q₁.1, q₂.1) (q₁.2, q₂.2) N).2 (t, t) =
      (∑ k ∈ Finset.range (N + 1), ry Q q₁ k * t ^ k, ∑ k ∈ Finset.range (N + 1), ry Q q₂ k * t ^ k) := by
  obtain ⟨a1, b1⟩ := Ar.jets_rel2 pairAr_fst (QF.dup_fst Q)
    (X := (q₁.1, q₂.1)) (Y := (q₁.2, q₂.2)) (x := q₁.1) (y := q₁.2) rfl rfl N
  obtain ⟨a2, b2⟩ := Ar.jets_rel2 pairAr_snd (QF.dup_snd Q)
    (X := (q₁.1, q₂.1)) (Y := (q₁.2, q₂.2)) (x := q₂.1) (y := q₂.2) rfl rfl N
  obtain ⟨T1, U1⟩ := horner_jets Q q₁ N t
  obtain ⟨T2, U2⟩ := horner_jets Q q₂ N t
  have f1 := Ar.horner_rel2 pairAr_fst (H := (t, t)) (h := t) rfl a1
  have f2 := Ar.horner_rel2 pairAr_snd (H := (t, t)) (h := t) rfl a2
  have g1 := Ar.horner_rel2 pairAr_fst (H := (t, t)) (h := t) rfl b1
  have g2 := Ar.horner_rel2 pairAr_snd (H := (t, t)) (h := t) rfl b2
  exact ⟨Prod.ext (f1.trans T1) (f2.trans T2), Prod.ext (g1.trans U1) (g2.trans U2)⟩

/-! ### The pair step -/

structure PStep where
  N : ℕ
  hn : ℕ
  hd : ℕ
  A : ℕ
  E : B × B
  AD : ℕ
  ED : B × B
  Z₀ : KF2
  Z₁ : KF2
  deriving Repr

namespace PStep

variable (p : ℕ) (QB : QF B) (K Rho : B) (c : PStep)

def ball : StepCert := ⟨c.N, c.hn, c.hd, c.A, pos2 p Rho c.Z₀, c.E, pos2 p Rho c.Z₀⟩

def jEK : List (B × B) × List (B × B) :=
  (kAr p K).jetsF QB.toK (c.E.1, c.ED.1) (c.E.2, c.ED.2) (c.N + 1)

def jXK : List KF × List KF := (kaf p K).jetsF QB.toKA c.Z₀.1 c.Z₀.2 c.N

def dapB : Bool :=
  let G₁ := (c.jEK p QB K).1.getD 1 (kAr p K).zero
  let G₂ := (c.jEK p QB K).2.getD 1 (kAr p K).zero
  inclB (AF.hull c.Z₀.1.2) c.AD c.ED.1 && inclB (AF.hull c.Z₀.2.2) c.AD c.ED.2 &&
  Nat.blt ((G₁.2.m + G₁.2.r) * c.hn) (c.AD * c.hd) &&
  Nat.blt ((G₂.2.m + G₂.2.r) * c.hn) (c.AD * c.hd) && Nat.blt 0 c.hn && Nat.blt 0 c.hd

def outAt (T : B) : KF2 :=
  let H : KF := (AF.ofB T, AF.z)
  let Hn := B.npow p T (c.N + 1)
  let R₁ := (c.jEK p QB K).1.getD (c.N + 1) (kAr p K).zero
  let R₂ := (c.jEK p QB K).2.getD (c.N + 1) (kAr p K).zero
  let o₁ := (kaf p K).horner (c.jXK p QB K).1 H
  let o₂ := (kaf p K).horner (c.jXK p QB K).2 H
  (((affAr p).add o₁.1 (AF.ofB (B.mul p Hn R₁.1)), (affAr p).add o₁.2 (AF.ofB (B.mul p Hn R₁.2))),
   ((affAr p).add o₂.1 (AF.ofB (B.mul p Hn R₂.1)), (affAr p).add o₂.2 (AF.ofB (B.mul p Hn R₂.2))))

def check : Bool :=
  let o := c.outAt p QB K (B.ofRat p c.hn c.hd)
  (c.ball p Rho).aprioriB p QB && c.dapB p QB K &&
  AF.incl o.1.1 c.Z₁.1.1 && AF.incl o.1.2 c.Z₁.1.2 && AF.incl o.2.1 c.Z₁.2.1 &&
  AF.incl o.2.2 c.Z₁.2.2

noncomputable def h : ℝ := (c.hn : ℝ) / c.hd

end PStep

lemma y_hasDeriv {Q : QF ℝ} {γ : ℝ → ℝ × ℝ} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ (aut Q.field) s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun t => (γ t).2) (ry Q (γ t) 1) s t := by
  have := (jet_hasDerivWithinAt Q hγ 0 t ht).2
  simpa [ry_zero] using this

/-- **Soundness of one pair step.** -/
theorem PStep.sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {K Rho : B} {c : PStep}
    (ha : (c.ball p Rho).aprioriB p QB = true) (hdap : c.dapB p QB K = true)
    {δ ε : ℝ} (hδ : |δ| ≤ 1) (hε : 0 < ε) (hK : B.Mem p K (ε ^ 2 / 4))
    (hR₁ : B.Mem p Rho (-(ε / 2))) (hR₂ : B.Mem p Rho (ε / 2))
    {Γ₁ Γ₂ : ℝ → ℝ × ℝ} (h₁ : IsIntegralCurveOn Γ₁ (aut Q.field) (Icc 0 c.h))
    (h₂ : IsIntegralCurveOn Γ₂ (aut Q.field) (Icc 0 c.h)) (h0 : PMem p δ ε c.Z₀ (Γ₁ 0) (Γ₂ 0)) :
    (∀ t ∈ Icc 0 c.h, Mem2 p c.E (Γ₁ t) ∧ Mem2 p c.E (Γ₂ t)) ∧
    ∀ t ∈ Icc 0 c.h, ∀ T : B, B.Mem p T t → PMem p δ ε (c.outAt p QB K T) (Γ₁ t) (Γ₂ t) := by
  have hε0 : ε ≠ 0 := hε.ne'
  have hu : (0 : ℝ) < 2 ^ p := by positivity
  -- positions and a-priori box
  obtain ⟨px₁, px₂⟩ := mem_posB hδ hε0 hR₁ hR₂ h0.1
  obtain ⟨py₁, py₂⟩ := mem_posB hδ hε0 hR₁ hR₂ h0.2
  obtain ⟨-, all⟩ := StepCert.apriori_sound hQ ha
  have hE₁ : ∀ t ∈ Icc 0 c.h, Mem2 p c.E (Γ₁ t) := all Γ₁ h₁ ⟨px₁, py₁⟩
  have hE₂ : ∀ t ∈ Icc 0 c.h, Mem2 p c.E (Γ₂ t) := all Γ₂ h₂ ⟨px₂, py₂⟩
  refine ⟨fun t ht => ⟨hE₁ t ht, hE₂ t ht⟩, ?_⟩
  -- divided-difference a-priori box
  simp only [PStep.dapB, Bool.and_eq_true, Nat.blt_eq] at hdap
  obtain ⟨⟨⟨⟨⟨iD₁, iD₂⟩, L₁⟩, L₂⟩, hn0⟩, hd0⟩ := hdap
  set G₁ := (c.jEK p QB K).1.getD 1 (kAr p K).zero
  set G₂ := (c.jEK p QB K).2.getD 1 (kAr p K).zero
  have hh : 0 < c.h := by unfold PStep.h; have : (0 : ℝ) < c.hn := by exact_mod_cast hn0
                          have : (0 : ℝ) < c.hd := by exact_mod_cast hd0
                          positivity
  set Dv : ℝ → ℝ × ℝ := fun t => (((Γ₂ t).1 - (Γ₁ t).1) / ε, ((Γ₂ t).2 - (Γ₁ t).2) / ε)
  set Dv' : ℝ → ℝ × ℝ := fun t => ((rx Q (Γ₂ t) 1 - rx Q (Γ₁ t) 1) / ε,
    (ry Q (Γ₂ t) 1 - ry Q (Γ₁ t) 1) / ε)
  have hDv : ∀ t ∈ Icc 0 c.h, HasDerivWithinAt Dv (Dv' t) (Icc 0 c.h) t := fun t ht =>
    (((x_hasDeriv h₂ ht).sub (x_hasDeriv h₁ ht)).div_const ε).prodMk
      (((y_hasDeriv h₂ ht).sub (y_hasDeriv h₁ ht)).div_const ε)
  set Lm := max (G₁.2.m + G₁.2.r) (G₂.2.m + G₂.2.r)
  have hLa : ((Lm : ℕ) : ℝ) / 2 ^ p * c.h < (c.AD : ℝ) / 2 ^ p := by
    unfold PStep.h
    have hdR : (0 : ℝ) < c.hd := by exact_mod_cast hd0
    rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) hu]
    have : Lm * c.hn < c.AD * c.hd := by
      rcases le_total (G₁.2.m + G₁.2.r) (G₂.2.m + G₂.2.r) with hle | hle
      · rw [show Lm = _ from max_eq_right hle]; exact L₂
      · rw [show Lm = _ from max_eq_left hle]; exact L₁
    have : ((Lm : ℕ) : ℝ) * c.hn < (c.AD : ℝ) * c.hd := by exact_mod_cast this
    nlinarith
  -- inside the D-box, the derivative is bounded
  have inED : ∀ t ∈ Icc 0 c.h, ‖Dv t - Dv 0‖ ≤ (c.AD : ℝ) / 2 ^ p →
      B.Mem p c.ED.1 (Dv t).1 ∧ B.Mem p c.ED.2 (Dv t).2 := by
    intro t _ hn
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hn
    exact ⟨mem_of_inclB iD₁ (AF.mem_hull hδ h0.1.2) hn.1, mem_of_inclB iD₂ (AF.mem_hull hδ h0.2.2) hn.2⟩
  have hKM : ∀ t ∈ Icc 0 c.h, B.Mem p c.ED.1 (Dv t).1 → B.Mem p c.ED.2 (Dv t).2 →
      KP.Mem p ε (c.E.1, c.ED.1) ((Γ₁ t).1, (Γ₂ t).1) ∧ KP.Mem p ε (c.E.2, c.ED.2) ((Γ₁ t).2, (Γ₂ t).2) :=
    fun t ht d₁ d₂ => ⟨⟨B.mem_mid (hE₁ t ht).1 (hE₂ t ht).1, d₁⟩, ⟨B.mem_mid (hE₁ t ht).2 (hE₂ t ht).2, d₂⟩⟩
  have hDE : ∀ t ∈ Icc 0 c.h, ‖Dv t - Dv 0‖ ≤ (c.AD : ℝ) / 2 ^ p := by
    refine barrier_norm hh hDv (by positivity) hLa fun t ht hn => ?_
    obtain ⟨d₁, d₂⟩ := inED t ht hn
    obtain ⟨k₁, k₂⟩ := hKM t ht d₁ d₂
    obtain ⟨j₁, j₂⟩ := kAr_jetsF_mem (n := c.N + 1) (k := 1) hε0 hK hQ k₁ k₂ (by omega)
    have b₁ := abs_le_of_mem j₁.2
    have b₂ := abs_le_of_mem j₂.2
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    constructor
    · refine b₁.trans (div_le_div_of_nonneg_right ?_ hu.le); exact_mod_cast le_max_left _ _
    · refine b₂.trans (div_le_div_of_nonneg_right ?_ hu.le); exact_mod_cast le_max_right _ _
  -- the Taylor step
  intro t ht T hT
  have hsub : Icc 0 t ⊆ Icc 0 c.h := Icc_subset_Icc le_rfl ht.2
  have h₁' := h₁.mono hsub
  have h₂' := h₂.mono hsub
  have hS := affAr_sound p hδ
  have hSK := kArG_sound hS hε0 (AF.mem_ofB (δ := δ) hK)
  have hRem : ∀ s ∈ Icc 0 t,
      KP.Mem p ε ((c.jEK p QB K).1.getD (c.N + 1) (kAr p K).zero)
        (rx Q (Γ₁ s) (c.N + 1), rx Q (Γ₂ s) (c.N + 1)) ∧
      KP.Mem p ε ((c.jEK p QB K).2.getD (c.N + 1) (kAr p K).zero)
        (ry Q (Γ₁ s) (c.N + 1), ry Q (Γ₂ s) (c.N + 1)) := by
    intro s hs
    obtain ⟨d₁, d₂⟩ := inED s (hsub hs) (hDE s (hsub hs))
    obtain ⟨k₁, k₂⟩ := hKM s (hsub hs) d₁ d₂
    exact kAr_jetsF_mem hε0 hK hQ k₁ k₂ le_rfl
  have hHn := B.mem_npow p hT (c.N + 1)
  have hH : KR (AF.Mem p δ) ε ((AF.ofB T, AF.z) : KF) (t, t) :=
    ⟨by simpa using AF.mem_ofB (δ := δ) hT, by simpa using AF.mem_z p δ⟩
  obtain ⟨j₁, j₂⟩ := Ar.jets_rel2 hSK (QF.toKA_rel (δ := δ) (ε := ε) hQ) h0.1 h0.2 c.N
  have P₁ := Ar.horner_rel2 hSK hH j₁
  have P₂ := Ar.horner_rel2 hSK hH j₂
  obtain ⟨e₁, e₂⟩ := pair_horner Q (Γ₁ 0) (Γ₂ 0) c.N t
  rw [e₁] at P₁; rw [e₂] at P₂
  have jx : (c.jXK p QB K) = (kaf p K).jets QB.toKA c.Z₀.1 c.Z₀.2 c.N := Ar.jetsF_eq _ _ _ _ _
  have dx := jet_hasDerivWithinAt Q h₁'
  have dy := jet_hasDerivWithinAt Q h₂'
  refine ⟨?_, ?_⟩
  · have := kr_coord hδ hε0 ht.1 c.N (fun k s => rx Q (Γ₁ s) k) (fun k s => rx Q (Γ₂ s) k)
      (fun k s hs => (dx k s hs).1) (fun k s hs => (dy k s hs).1) P₁ hHn (fun s hs => (hRem s hs).1)
    simp only [PStep.outAt, jx, kaf]
    simpa [rx_zero] using this
  · have := kr_coord hδ hε0 ht.1 c.N (fun k s => ry Q (Γ₁ s) k) (fun k s => ry Q (Γ₂ s) k)
      (fun k s hs => (dx k s hs).2) (fun k s hs => (dy k s hs).2) P₂ hHn (fun s hs => (hRem s hs).2)
    simp only [PStep.outAt, jx, kaf]
    simpa [ry_zero] using this

/-- **Soundness of a checked pair step** at the end of the step. -/
theorem PStep.check_sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {K Rho : B}
    {c : PStep} (hc : c.check p QB K Rho = true)
    {δ ε : ℝ} (hδ : |δ| ≤ 1) (hε : 0 < ε) (hK : B.Mem p K (ε ^ 2 / 4))
    (hR₁ : B.Mem p Rho (-(ε / 2))) (hR₂ : B.Mem p Rho (ε / 2))
    {Γ₁ Γ₂ : ℝ → ℝ × ℝ} (h₁ : IsIntegralCurveOn Γ₁ (aut Q.field) (Icc 0 c.h))
    (h₂ : IsIntegralCurveOn Γ₂ (aut Q.field) (Icc 0 c.h)) (h0 : PMem p δ ε c.Z₀ (Γ₁ 0) (Γ₂ 0)) :
    PMem p δ ε c.Z₁ (Γ₁ c.h) (Γ₂ c.h) := by
  unfold PStep.check at hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨ha, hd⟩, i1⟩, i2⟩, i3⟩, i4⟩ := hc
  obtain ⟨-, ho⟩ := PStep.sound hQ ha hd hδ hε hK hR₁ hR₂ h₁ h₂ h0
  have hh : 0 ≤ c.h := by unfold PStep.h; positivity
  obtain ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩ := ho c.h ⟨hh, le_rfl⟩ _ (B.mem_ofRat p c.hn c.hd)
  exact ⟨⟨AF.mem_of_incl i1 o1, AF.mem_of_incl i2 o2⟩, ⟨AF.mem_of_incl i3 o3, AF.mem_of_incl i4 o4⟩⟩

end H16Num
