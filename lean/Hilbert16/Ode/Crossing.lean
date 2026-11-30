/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.YuZengStep

/-!
# Section crossing, window avoidance and certified returns (milestone M3)

* `StepCert.outAt T`: the Taylor enclosure of a step evaluated at a *time ball* `T`.
  `StepCert.mem_outAt`: for every `t ∈ [0, h] ∩ T`, `γ t ∈ outAt T`.
* `x_strictAntiOn` / `x_strictMonoOn`: if the ball of `ẋ` on the a-priori box is negative
  (positive), `x ∘ γ` is strictly monotone on the step.
* `StepCert.avoidB`: a Boolean test that the step stays off the window
  `{x = 0, y > 0}` on `(0, h]`; `StepCert.avoid_sound`.
* `CrossData`: a final step in which `x` decreases strictly (`ẋ < 0` on its a-priori box), is
  `> 0` at `t₁` and `< 0` at `t₂`. `CrossData.check_sound`: a unique crossing time
  `τ ∈ (t₁, t₂)` with `x(τ) = 0`, `x > 0` before it, `ẋ(τ) < 0`, and `y(τ)` in a rational
  interval (Taylor enclosure at the time ball `[t₁, t₂]`).
* `return_sound`: a chain with avoidance plus a crossing step: every solution leaves the
  section, avoids the window on `(0, τ)`, and returns at `τ` with the certified data.
* `returnTime_eq_of_avoid`: for **any** `LocalPoincareMap Φ`, the return time and value at
  a point with such a certified return are `τ` and `y(τ)` (first-return uniqueness).
-/

open Set

namespace H16Num

/-! ### Sign helpers -/

/-- The upper end of the ball is `≤ 0`. -/
def nonposB (b : B) : Bool := decide (zval b.s b.m + (b.r : ℤ) ≤ 0)
/-- The lower end of the ball is `≥ 0`. -/
def nonnegB (b : B) : Bool := decide (0 ≤ zval b.s b.m - (b.r : ℤ))

lemma nonpos_of_nonposB {p : ℕ} {b : B} (h : nonposB b = true) {x : ℝ} (hx : B.Mem p b x) :
    x ≤ 0 := by
  simp only [nonposB, decide_eq_true_eq] at h
  unfold B.Mem val at hx
  have hu : (0 : ℝ) < 2 ^ p := by positivity
  have h' : ((zval b.s b.m : ℤ) : ℝ) + (b.r : ℝ) ≤ 0 := by exact_mod_cast h
  have := (abs_le.mp hx).2
  have : x ≤ (((zval b.s b.m : ℤ) : ℝ) + b.r) / 2 ^ p := by rw [add_div]; linarith
  exact this.trans (div_nonpos_of_nonpos_of_nonneg h' hu.le)

lemma nonneg_of_nonnegB {p : ℕ} {b : B} (h : nonnegB b = true) {x : ℝ} (hx : B.Mem p b x) :
    0 ≤ x := by
  simp only [nonnegB, decide_eq_true_eq] at h
  unfold B.Mem val at hx
  have hu : (0 : ℝ) < 2 ^ p := by positivity
  have h' : 0 ≤ ((zval b.s b.m : ℤ) : ℝ) - (b.r : ℝ) := by exact_mod_cast h
  have := (abs_le.mp hx).1
  have : (((zval b.s b.m : ℤ) : ℝ) - b.r) / 2 ^ p ≤ x := by rw [sub_div]; linarith
  exact (div_nonneg h' hu.le).trans this

/-- A point is off the window `{x = 0, y > 0}`. -/
def OffW (q : ℝ × ℝ) : Prop := q.1 = 0 → q.2 ≤ 0

lemma offW_not_mem {q : ℝ × ℝ} (h : OffW q) {J : Set ℝ} (hJ : J ⊆ Ioi 0) :
    q ∉ verticalSection 0 '' J := by
  rintro ⟨y, hy, rfl⟩
  have := h rfl
  simp only [verticalSection] at this
  exact absurd (hJ hy) (not_lt.mpr this)

/-! ### Taylor enclosure at a time ball -/

namespace StepCert

variable (p : ℕ) (QB : QF B) (c : StepCert)

/-- Output enclosure at a time ball `T` (same jets as `out`). -/
def outAt (T : B) : B × B :=
  let jE := c.jE p QB
  let jX := c.jX p QB
  let Hn := B.npow p T (c.N + 1)
  (B.add ((ballAr p).horner jX.1 T) (B.mul p Hn (jE.1.getD (c.N + 1) (ballAr p).zero)),
   B.add ((ballAr p).horner jX.2 T) (B.mul p Hn (jE.2.getD (c.N + 1) (ballAr p).zero)))

/-- The ball of `ẋ` on the a-priori box. -/
def dxE : B := (c.jE p QB).1.getD 1 (ballAr p).zero

end StepCert

/-- **Taylor enclosure at any time of the step.** -/
theorem StepCert.mem_outAt {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {c : StepCert}
    {γ : ℝ → ℝ × ℝ} (hγ : IsIntegralCurveOn γ (aut Q.field) (Icc 0 c.h))
    (h0 : Mem2 p c.X₀ (γ 0)) (hE : ∀ t ∈ Icc 0 c.h, Mem2 p c.E (γ t))
    {t : ℝ} (ht : t ∈ Icc 0 c.h) {T : B} (hT : B.Mem p T t) :
    Mem2 p (c.outAt p QB T) (γ t) := by
  have hsub : Icc 0 t ⊆ Icc 0 c.h := Icc_subset_Icc le_rfl ht.2
  have hR : ∀ s ∈ Icc 0 t,
      B.Mem p ((c.jE p QB).1.getD (c.N + 1) (ballAr p).zero) (rx Q (γ s) (c.N + 1)) ∧
      B.Mem p ((c.jE p QB).2.getD (c.N + 1) (ballAr p).zero) (ry Q (γ s) (c.N + 1)) :=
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
  obtain ⟨j1, j2⟩ := jets_relF hQ h0.1 h0.2 c.N
  have P₁ := horner_rel hT j1
  have P₂ := horner_rel hT j2
  rw [T₁] at P₁; rw [T₂] at P₂
  refine ⟨?_, ?_⟩
  · show B.Mem p (B.add _ _) _
    rw [e₁]; exact B.mem_add p P₁ (B.mem_mul p hHn (mθ hθ₁))
  · show B.Mem p (B.add _ _) _
    rw [e₂]; exact B.mem_add p P₂ (B.mem_mul p hHn (mθ hθ₂))

/-! ### Monotonicity of `x` along a step -/

lemma x_hasDeriv {Q : QF ℝ} {γ : ℝ → ℝ × ℝ} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ (aut Q.field) s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun t => (γ t).1) (rx Q (γ t) 1) s t := by
  have := (jet_hasDerivWithinAt Q hγ 0 t ht).1
  simpa [rx_zero] using this

theorem x_strictAntiOn {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {c : StepCert}
    {γ : ℝ → ℝ × ℝ} (hγ : IsIntegralCurveOn γ (aut Q.field) (Icc 0 c.h))
    (hE : ∀ t ∈ Icc 0 c.h, Mem2 p c.E (γ t)) (hneg : (c.dxE p QB).negB = true) :
    StrictAntiOn (fun t => (γ t).1) (Icc 0 c.h) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 c.h) (f' := fun t => rx Q (γ t) 1)
    (fun t ht => (x_hasDeriv hγ ht).continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
  · exact (x_hasDeriv hγ (interior_subset ht)).mono interior_subset
  · exact B.neg_of_negB p hneg (jets_mem hQ (hE t (interior_subset ht)) (c.N + 1) 1 (by omega)).1

theorem x_strictMonoOn {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {c : StepCert}
    {γ : ℝ → ℝ × ℝ} (hγ : IsIntegralCurveOn γ (aut Q.field) (Icc 0 c.h))
    (hE : ∀ t ∈ Icc 0 c.h, Mem2 p c.E (γ t)) (hpos : (c.dxE p QB).posB = true) :
    StrictMonoOn (fun t => (γ t).1) (Icc 0 c.h) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 c.h) (f' := fun t => rx Q (γ t) 1)
    (fun t ht => (x_hasDeriv hγ ht).continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
  · exact (x_hasDeriv hγ (interior_subset ht)).mono interior_subset
  · exact B.pos_of_posB p hpos (jets_mem hQ (hE t (interior_subset ht)) (c.N + 1) 1 (by omega)).1

/-! ### Window avoidance for one step -/

/-- The step stays off `{x = 0, y > 0}` on `(0, h]`, by one of: `y < 0` on `E`; `x ≠ 0` on `E`;
`x` strictly monotone on the step with the right sign at the start or at the end. -/
def StepCert.avoidB (p : ℕ) (QB : QF B) (c : StepCert) : Bool :=
  let F := c.dxE p QB
  c.E.2.negB || c.E.1.posB || c.E.1.negB ||
  (F.negB && (nonposB c.X₀.1 || c.X₁.1.posB)) ||
  (F.posB && (nonnegB c.X₀.1 || c.X₁.1.negB))

/-- Avoidance from explicit hypotheses (solution stays in `E`, ends in `X₁`). -/
theorem StepCert.avoid_of {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q)
    {c : StepCert} (ha : c.avoidB p QB = true)
    {γ : ℝ → ℝ × ℝ} (hγ : IsIntegralCurveOn γ (aut Q.field) (Icc 0 c.h))
    (h0 : Mem2 p c.X₀ (γ 0)) (hE : ∀ t ∈ Icc 0 c.h, Mem2 p c.E (γ t))
    (hend : Mem2 p c.X₁ (γ c.h)) : ∀ t ∈ Ioc 0 c.h, OffW (γ t) := by
  have hh : 0 ≤ c.h := by unfold StepCert.h; positivity
  have h0I : (0 : ℝ) ∈ Icc 0 c.h := ⟨le_rfl, hh⟩
  have hhI : c.h ∈ Icc 0 c.h := ⟨hh, le_rfl⟩
  intro t ht hx
  have htI : t ∈ Icc 0 c.h := Ioc_subset_Icc_self ht
  simp only [StepCert.avoidB, Bool.or_eq_true, Bool.and_eq_true] at ha
  rcases ha with ((((h | h) | h) | ⟨hf, h | h⟩) | ⟨hf, h | h⟩)
  · exact (B.neg_of_negB p h (hE t htI).2).le
  · exact absurd hx (B.pos_of_posB p h (hE t htI).1).ne'
  · exact absurd hx (B.neg_of_negB p h (hE t htI).1).ne
  · have h1 : (γ t).1 < (γ 0).1 := x_strictAntiOn hQ hγ hE hf h0I htI ht.1
    have := nonpos_of_nonposB h h0.1
    linarith
  · have h1 : (γ c.h).1 ≤ (γ t).1 := (x_strictAntiOn hQ hγ hE hf).antitoneOn htI hhI ht.2
    have := B.pos_of_posB p h hend.1
    linarith
  · have h1 : (γ 0).1 < (γ t).1 := x_strictMonoOn hQ hγ hE hf h0I htI ht.1
    have := nonneg_of_nonnegB h h0.1
    linarith
  · have h1 : (γ t).1 ≤ (γ c.h).1 := (x_strictMonoOn hQ hγ hE hf).monotoneOn htI hhI ht.2
    have := B.neg_of_negB p h hend.1
    linarith

theorem StepCert.avoid_sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q)
    {c : StepCert} (hc : c.check p QB = true) (ha : c.avoidB p QB = true)
    {γ : ℝ → ℝ × ℝ} (hγ : IsIntegralCurveOn γ (aut Q.field) (Icc 0 c.h))
    (h0 : Mem2 p c.X₀ (γ 0)) : ∀ t ∈ Ioc 0 c.h, OffW (γ t) := by
  obtain ⟨hE, hend⟩ := (StepCert.check_sound hQ hc).2 γ hγ h0
  exact StepCert.avoid_of hQ ha hγ h0 hE hend

/-! ### Chains with avoidance -/

/-- Step checks and avoidance checks along a chain. -/
def checkChainA (p : ℕ) (QB : QF B) : B × B → List StepData → Bool
  | _, [] => true
  | X₀, s :: ss => ((s.cert X₀).check p QB && (s.cert X₀).avoidB p QB) && checkChainA p QB s.X₁ ss

lemma checkChainA_append (p : ℕ) (QB : QF B) :
    ∀ (X : B × B) (ss₁ ss₂ : List StepData),
      checkChainA p QB X (ss₁ ++ ss₂) =
        (checkChainA p QB X ss₁ && checkChainA p QB (chainLast X ss₁) ss₂)
  | X, [], ss₂ => by simp [checkChainA, chainLast]
  | X, s :: ss₁, ss₂ => by
    simp only [List.cons_append, checkChainA, chainLast, checkChainA_append p QB s.X₁ ss₁ ss₂,
      Bool.and_assoc]

lemma checkChainA_append_of {p : ℕ} {QB : QF B} {X Y : B × B} {ss₁ ss₂ : List StepData}
    (h₁ : checkChainA p QB X ss₁ = true) (hl : chainLast X ss₁ = Y)
    (h₂ : checkChainA p QB Y ss₂ = true) : checkChainA p QB X (ss₁ ++ ss₂) = true := by
  rw [checkChainA_append, h₁, hl, h₂]; rfl

theorem checkChain_of_checkChainA {p : ℕ} {QB : QF B} :
    ∀ {X : B × B} {ss : List StepData}, checkChainA p QB X ss = true → checkChain p QB X ss = true
  | _, [], _ => rfl
  | X, s :: ss, h => by
    simp only [checkChainA, checkChain, Bool.and_eq_true] at h ⊢
    exact ⟨h.1.1, checkChain_of_checkChainA h.2⟩

/-- **Avoidance along a chain.** Every solution on `[0, T]` starting in `X₀` is off the window
on `(0, T]`. -/
theorem checkChainA_avoid {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) :
    ∀ (ss : List StepData) (X₀ : B × B), checkChainA p QB X₀ ss = true →
    ∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (aut Q.field) (Icc 0 (chainTime ss)) →
      Mem2 p X₀ (γ 0) → ∀ t ∈ Ioc 0 (chainTime ss), OffW (γ t)
  | [], _, _, _, _, _, t, ht => by simp only [chainTime, mem_Ioc] at ht; linarith [ht.1, ht.2]
  | s :: ss, X₀, hc, γ, hγ, h0, t, ht => by
    simp only [checkChainA, Bool.and_eq_true] at hc
    obtain ⟨⟨hstep, hav⟩, hrest⟩ := hc
    have hh : 0 ≤ s.h := by unfold StepData.h; positivity
    have hT := chainTime_nonneg ss
    have hcs : (s.cert X₀).h = s.h := rfl
    have hγ₁ : IsIntegralCurveOn γ (aut Q.field) (Icc 0 (s.cert X₀).h) :=
      hγ.mono (Icc_subset_Icc le_rfl (by rw [hcs]; simp only [chainTime]; linarith))
    by_cases hts : t ≤ s.h
    · exact StepCert.avoid_sound hQ hstep hav hγ₁ h0 t ⟨ht.1, by rw [hcs]; exact hts⟩
    · have hend := ((StepCert.check_sound hQ hstep).2 γ hγ₁ h0).2
      rw [hcs] at hend
      have hγ₂ := IsIntegralCurveOn.shift hh hγ
      have := checkChainA_avoid hQ ss s.X₁ hrest _ hγ₂
        (by simpa using (show Mem2 p s.X₁ (γ s.h) from hend)) (t - s.h)
        ⟨by linarith [not_le.mp hts], by simp [chainTime] at ht; linarith [ht.2]⟩
      simpa using this

/-! ### The crossing step -/

/-- A crossing step: step data, a time ball `⟨c, r⟩` (times `t₁ = (c − r)/2^p`,
`t₂ = (c + r)/2^p`) and rational bounds `[Pl, Ph]` for `y` at the crossing. -/
structure CrossData where
  step : StepData
  c : ℕ
  r : ℕ
  Pln : ℤ
  Pld : ℕ
  Phn : ℤ
  Phd : ℕ
  deriving Repr

namespace CrossData

def T1 (d : CrossData) : B := ⟨false, d.c - d.r, 0⟩
def T2 (d : CrossData) : B := ⟨false, d.c + d.r, 0⟩
def Tb (d : CrossData) : B := ⟨false, d.c, d.r⟩
noncomputable def t1 (p : ℕ) (d : CrossData) : ℝ := ((d.c - d.r : ℕ) : ℝ) / 2 ^ p
noncomputable def t2 (p : ℕ) (d : CrossData) : ℝ := ((d.c + d.r : ℕ) : ℝ) / 2 ^ p

/-- The Boolean crossing checker (input box `X₀`). -/
def check (p : ℕ) (QB : QF B) (X₀ : B × B) (d : CrossData) : Bool :=
  let sc := d.step.cert X₀
  sc.check p QB && (sc.dxE p QB).negB && Nat.ble d.r d.c && Nat.blt 0 d.step.hd &&
  Nat.ble ((d.c + d.r) * d.step.hd) (d.step.hn * 2 ^ p) &&
  (sc.outAt p QB d.T1).1.posB && (sc.outAt p QB d.T2).1.negB &&
  ballInRat p (sc.outAt p QB d.Tb).2 d.Pln d.Pld d.Phn d.Phd

lemma t1_le_t2 (p : ℕ) (d : CrossData) : d.t1 p ≤ d.t2 p := by
  unfold t1 t2
  exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)

end CrossData

/-- **Section crossing.** If the crossing check passes, every solution on `[0, h]` from `X₀` has a
unique zero `τ ∈ (t₁, t₂)` of `x`; `x > 0` on `[0, τ)`, `ẋ(τ) < 0`, and `y(τ) ∈ [Pl, Ph]`. -/
theorem CrossData.check_sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q)
    {X₀ : B × B} {d : CrossData} (hc : d.check p QB X₀ = true) :
    (∀ q, Mem2 p X₀ q → ∃ γ : ℝ → ℝ × ℝ, γ 0 = q ∧
        IsIntegralCurveOn γ (aut Q.field) (Icc 0 d.step.h)) ∧
    ∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (aut Q.field) (Icc 0 d.step.h) → Mem2 p X₀ (γ 0) →
      ∃ τ ∈ Ioo (d.t1 p) (d.t2 p), (γ τ).1 = 0 ∧ (Q.field (γ τ)).1 < 0 ∧
        (∀ s ∈ Ico 0 τ, 0 < (γ s).1) ∧ (∀ s ∈ Icc 0 d.step.h, (γ s).1 = 0 → s = τ) ∧
        (d.Pln : ℝ) / d.Pld ≤ (γ τ).2 ∧ (γ τ).2 ≤ (d.Phn : ℝ) / d.Phd := by
  simp only [CrossData.check, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hstep, hneg⟩, hrc⟩, hd0⟩, ht2⟩, hp1⟩, hp2⟩, hP⟩ := hc
  set sc := d.step.cert X₀ with hsc
  have hcs : sc.h = d.step.h := rfl
  obtain ⟨ex, all⟩ := StepCert.check_sound hQ hstep
  rw [hcs] at ex all
  refine ⟨ex, fun γ hγ h0 => ?_⟩
  have hγ' : IsIntegralCurveOn γ (aut Q.field) (Icc 0 sc.h) := hγ
  obtain ⟨hE, -⟩ := all γ hγ h0
  have hE' : ∀ t ∈ Icc 0 sc.h, Mem2 p sc.E (γ t) := hE
  have hA := x_strictAntiOn hQ hγ' hE' hneg
  have hu : (0 : ℝ) < 2 ^ p := by positivity
  -- the times
  have h1nn : 0 ≤ d.t1 p := by unfold CrossData.t1; positivity
  have h12 := d.t1_le_t2 p
  have h2h : d.t2 p ≤ sc.h := by
    show _ ≤ (d.step.hn : ℝ) / d.step.hd
    unfold CrossData.t2
    have hdR : (0 : ℝ) < d.step.hd := by exact_mod_cast hd0
    rw [div_le_div_iff₀ hu hdR]
    have : (((d.c + d.r) * d.step.hd : ℕ) : ℝ) ≤ ((d.step.hn * 2 ^ p : ℕ) : ℝ) := by
      exact_mod_cast ht2
    push_cast at this ⊢; linarith
  have h1I : d.t1 p ∈ Icc 0 sc.h := ⟨h1nn, h12.trans h2h⟩
  have h2I : d.t2 p ∈ Icc 0 sc.h := ⟨h1nn.trans h12, h2h⟩
  have m1 : B.Mem p d.T1 (d.t1 p) := by
    simp [B.Mem, CrossData.T1, CrossData.t1, val, zval]
  have m2 : B.Mem p d.T2 (d.t2 p) := by
    simp [B.Mem, CrossData.T2, CrossData.t2, val, zval]
  have x1 : 0 < (γ (d.t1 p)).1 :=
    B.pos_of_posB p hp1 (StepCert.mem_outAt hQ hγ' h0 hE' h1I m1).1
  have x2 : (γ (d.t2 p)).1 < 0 :=
    B.neg_of_negB p hp2 (StepCert.mem_outAt hQ hγ' h0 hE' h2I m2).1
  -- intermediate value theorem
  have hcont : ContinuousOn (fun t => (γ t).1) (Icc (d.t1 p) (d.t2 p)) := fun t ht =>
    ((x_hasDeriv hγ' (Icc_subset_Icc h1I.1 h2I.2 ht)).continuousWithinAt).mono
      (Icc_subset_Icc h1I.1 h2I.2)
  obtain ⟨τ, hτ, hx0⟩ := intermediate_value_Icc' h12 hcont ⟨x2.le, x1.le⟩
  have hτ1 : d.t1 p < τ := lt_of_le_of_ne hτ.1 (by rintro rfl; simp only at hx0; linarith)
  have hτ2 : τ < d.t2 p := lt_of_le_of_ne hτ.2 (by rintro rfl; simp only at hx0; linarith)
  have hτI : τ ∈ Icc 0 sc.h := ⟨h1nn.trans hτ.1, hτ.2.trans h2h⟩
  refine ⟨τ, ⟨hτ1, hτ2⟩, hx0, ?_, ?_, ?_, ?_⟩
  · rw [← rx_one]
    exact B.neg_of_negB p hneg (jets_mem hQ (hE' τ hτI) (sc.N + 1) 1 (by omega)).1
  · intro s hs
    have := hA ⟨hs.1, hs.2.le.trans hτI.2⟩ hτI hs.2
    simp only at this hx0; linarith
  · intro s hs hxs
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hA hs hτI hlt; simp only at this hx0; linarith
    · have := hA hτI hs hgt; simp only at this hx0; linarith
  · have mb : B.Mem p d.Tb τ := by
      have hc' : ((d.c - d.r : ℕ) : ℝ) = (d.c : ℝ) - d.r := by push_cast [Nat.cast_sub hrc]; ring
      have a1 := hτ1; have a2 := hτ2
      unfold CrossData.t1 at a1; unfold CrossData.t2 at a2
      rw [hc', sub_div] at a1; push_cast at a2; rw [add_div] at a2
      simp only [B.Mem, CrossData.Tb, val, zval, Int.cast_natCast]
      rw [abs_le]; constructor <;> linarith
    exact ballInRat_sound hP (StepCert.mem_outAt hQ hγ' h0 hE' hτI mb).2

/-! ### A certified return: chain + crossing -/

/-- **Certified return.** -/
theorem return_sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q)
    {X₀ : B × B} {ss : List StepData} {d : CrossData}
    (hc : checkChainA p QB X₀ ss = true) (hx : d.check p QB (chainLast X₀ ss) = true) :
    (∀ q, Mem2 p X₀ q → ∃ γ : ℝ → ℝ × ℝ, γ 0 = q ∧
        IsIntegralCurveOn γ (aut Q.field) (Icc 0 (chainTime ss + d.step.h))) ∧
    ∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (aut Q.field) (Icc 0 (chainTime ss + d.step.h)) →
      Mem2 p X₀ (γ 0) →
      ∃ τ ∈ Ioo (chainTime ss + d.t1 p) (chainTime ss + d.t2 p), (γ τ).1 = 0 ∧
        (Q.field (γ τ)).1 < 0 ∧ (∀ t ∈ Ioo 0 τ, OffW (γ t)) ∧
        (d.Pln : ℝ) / d.Pld ≤ (γ τ).2 ∧ (γ τ).2 ≤ (d.Phn : ℝ) / d.Phd := by
  have hcC := checkChain_of_checkChainA hc
  obtain ⟨exC, allC⟩ := checkChain_sound hQ ss X₀ hcC
  obtain ⟨exX, allX⟩ := CrossData.check_sound hQ hx
  have hT := chainTime_nonneg ss
  have hh : 0 ≤ d.step.h := by unfold StepData.h; positivity
  constructor
  · intro q hq
    obtain ⟨γ₁, h0₁, hγ₁⟩ := exC q hq
    have hend := (allC γ₁ hγ₁ (by rw [h0₁]; exact hq)).2
    obtain ⟨γ₂, h0₂, hγ₂⟩ := exX _ hend
    refine ⟨_, ?_, IsIntegralCurveOn.glue hT hh hγ₁ hγ₂ h0₂⟩
    simp [hT, h0₁]
  · intro γ hγ h0
    have hγ₁ : IsIntegralCurveOn γ (aut Q.field) (Icc 0 (chainTime ss)) :=
      hγ.mono (Icc_subset_Icc le_rfl (by linarith))
    obtain ⟨-, hend⟩ := allC γ hγ₁ h0
    have hγ₂ := IsIntegralCurveOn.shift hT hγ
    obtain ⟨τ', ⟨hτ1, hτ2⟩, hx0, hdx, hpos, -, hlo, hhi⟩ :=
      allX _ hγ₂ (by simpa using hend)
    have hav := checkChainA_avoid hQ ss X₀ hc γ hγ₁ h0
    refine ⟨chainTime ss + τ', ⟨by linarith, by linarith⟩, hx0, hdx, fun t ht => ?_, hlo, hhi⟩
    by_cases hts : t ≤ chainTime ss
    · exact hav t ⟨ht.1, hts⟩
    · have := hpos (t - chainTime ss) ⟨by linarith [not_le.mp hts], by linarith [ht.2]⟩
      intro h0'; simp only [add_sub_cancel] at this; exact absurd h0' this.ne'

/-! ### First-return uniqueness for any local Poincaré map -/

/-- If a solution from `σ y` hits `σ P` at `τ > 0` (with `P ∈ J`) and avoids `σ '' J` on
`(0, τ)`, then **every** local Poincaré map has `τ y = τ` and `P y = P` (for `y` in its
bracket), by uniqueness of solutions and the first-return property. -/
theorem LocalPoincareMap.eq_of_return {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} (hf : LocallyLipschitz f) {σ : ℝ → E} {J : Set ℝ} {a b : ℝ}
    (Φ : LocalPoincareMap f σ J a b) (hσ : InjOn σ J) {y : ℝ} (hy : y ∈ Icc a b)
    {γ : ℝ → E} {τ P T : ℝ} (hγ : IsIntegralCurveOn γ (aut f) (Icc 0 T)) (hτT : τ ≤ T)
    (hτ : 0 < τ) (h0 : γ 0 = σ y) (hret : γ τ = σ P) (hP : P ∈ J)
    (hav : ∀ t ∈ Ioo 0 τ, γ t ∉ σ '' J) : Φ.τ y = τ ∧ Φ.P y = P := by
  set m := min (Φ.τ y) τ
  have hm1 : m ≤ Φ.τ y := min_le_left _ _
  have hm2 : m ≤ τ := min_le_right _ _
  have heq : EqOn (Φ.orbit y) γ (Icc 0 m) :=
    IsIntegralCurveOn.eqOn_Icc_of_locallyLipschitz hf
      ((Φ.solves y hy).mono (Icc_subset_Icc le_rfl hm1))
      (hγ.mono (Icc_subset_Icc le_rfl (hm2.trans hτT))) (by rw [Φ.init y hy, h0])
  have hpos := Φ.τ_pos y hy
  have hmnn : 0 ≤ m := le_min hpos.le hτ.le
  have hτeq : Φ.τ y = τ := by
    rcases lt_trichotomy (Φ.τ y) τ with hlt | heq' | hgt
    · exfalso
      have hm : m = Φ.τ y := min_eq_left hlt.le
      have h1 := heq ⟨hmnn, le_rfl⟩
      rw [hm, Φ.ret y hy] at h1
      exact hav (Φ.τ y) ⟨hpos, hlt⟩ ⟨Φ.P y, Φ.ret_mem y hy, h1⟩
    · exact heq'
    · exfalso
      have hm : m = τ := min_eq_right hgt.le
      have h1 := heq ⟨hmnn, le_rfl⟩
      rw [hm, hret] at h1
      exact Φ.avoid y hy τ ⟨hτ, hgt⟩ ⟨P, hP, h1.symm⟩
  refine ⟨hτeq, ?_⟩
  have hm : m = τ := by simp [m, hτeq]
  have h1 := heq ⟨hmnn, le_rfl⟩
  rw [hm, hret, ← hτeq, Φ.ret y hy] at h1
  exact hσ (Φ.ret_mem y hy) hP h1

end H16Num
