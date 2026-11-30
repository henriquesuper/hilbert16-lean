/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.AffStep

/-!
# Tube certificates: the certified arc lies in the angular region (milestone M7)

The `tube` field of `BracketCert` is discharged by the angular route (see
`Hilbert16.Ode.Angular` and `Hilbert16.Ode.AngularTube`): a periodic orbit inside
`U = {sgn · cross (q − c) (f q) > 0} \ K` must cross the ray from the centre `c`. What remains
on the certificate side is **arc ⊆ U**: the arc of the fixed point's cycle lies where the
angular cross product has the right sign, and it meets `x = 0` only at points that are not
removed. This file proves that from the a-priori boxes `E` that the existing whole-bracket
chains already carry (spec: `notes/afftube_spec.md`, on a private branch).

## Main results (no `sorry`, no `native_decide`)

* Ball checkers: `fieldB` (ball evaluation of `QF.field`), `wcB` (angular cross product
  `wc` about an integer centre), `B.halves` (bisection), `wSignRec` (sign check with up to
  `fuel` levels of 2 × 2 bisection), `x0okB` (where a box may touch `x = 0`), `tubeOK`.
  Soundness: `fieldB_sound`, `wcB_sound`, `B.mem_halves`, `wSignRec_sound`, `x0okB_sound`,
  `tubeOK_sound`.
* Box export from the existing chain checkers (statements unchanged there):
  `checkChainAff_sound_E`, `ACross.check_sound_E`.
* `yz_seg_return_E`: certified returns for a segment together with the boxes of the whole arc.
* `orbit_mem_tubeBoxes`: for **any** `LocalPoincareMap` Φ, the arc of `y` lies in the boxes.
* `arc_W0_of_boxes` (centre `(0,0)`, cycles 1–3) and `arc_W1_of_boxes` (centre `(0,1)`,
  cycle 4): the arc has the angular sign and avoids the removed part of the ray.

The angular idea is from Qin and Sun, *Hierarchical Melnikov Realization*, arXiv:2610.12218;
nothing from their code is used.
-/

open Set

namespace H16Num

/-! ### Ball evaluation of the field and of the angular cross product -/

/-- Ball evaluation of `Q.field`, term order exactly as `QF.field`. -/
def fieldB (p : ℕ) (QB : QF B) (X : B × B) : B × B :=
  (B.add (B.add (B.add (B.add (B.mul p QB.a₁ X.1) (B.mul p QB.a₂ X.2))
      (B.mul p QB.a₃ (B.mul p X.1 X.1))) (B.mul p QB.a₄ (B.mul p X.1 X.2)))
      (B.mul p QB.a₅ (B.mul p X.2 X.2)),
   B.add (B.add (B.add (B.add (B.mul p QB.b₁ X.1) (B.mul p QB.b₂ X.2))
      (B.mul p QB.b₃ (B.mul p X.1 X.1))) (B.mul p QB.b₄ (B.mul p X.1 X.2)))
      (B.mul p QB.b₅ (B.mul p X.2 X.2)))

theorem fieldB_sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {X : B × B}
    {q : ℝ × ℝ} (hX : Mem2 p X q) : Mem2 p (fieldB p QB X) (Q.field q) := by
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅, hb₁, hb₂, hb₃, hb₄, hb₅⟩ := hQ
  obtain ⟨hx, hy⟩ := hX
  have hxx := B.mem_mul p hx hx
  have hxy := B.mem_mul p hx hy
  have hyy := B.mem_mul p hy hy
  exact ⟨B.mem_add p (B.mem_add p (B.mem_add p (B.mem_add p (B.mem_mul p ha₁ hx)
      (B.mem_mul p ha₂ hy)) (B.mem_mul p ha₃ hxx)) (B.mem_mul p ha₄ hxy)) (B.mem_mul p ha₅ hyy),
    B.mem_add p (B.mem_add p (B.mem_add p (B.mem_add p (B.mem_mul p hb₁ hx)
      (B.mem_mul p hb₂ hy)) (B.mem_mul p hb₃ hxx)) (B.mem_mul p hb₄ hxy)) (B.mem_mul p hb₅ hyy)⟩

/-- The angular cross product of the field about the centre `(cx, cy)`:
`(x − cx)·G − (y − cy)·F` with `(F, G) = Q.field q`. -/
noncomputable def wc (Q : QF ℝ) (cx cy : ℤ) (q : ℝ × ℝ) : ℝ :=
  (q.1 - cx) * (Q.field q).2 - (q.2 - cy) * (Q.field q).1

/-- Ball evaluation of `wc`. -/
def wcB (p : ℕ) (QB : QF B) (cx cy : ℤ) (X : B × B) : B :=
  B.sub (B.mul p (B.sub X.1 (B.ofInt p cx)) (fieldB p QB X).2)
        (B.mul p (B.sub X.2 (B.ofInt p cy)) (fieldB p QB X).1)

theorem wcB_sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) (cx cy : ℤ)
    {X : B × B} {q : ℝ × ℝ} (hX : Mem2 p X q) : B.Mem p (wcB p QB cx cy X) (wc Q cx cy q) := by
  have hF := fieldB_sound hQ hX
  exact B.mem_sub p (B.mem_mul p (B.mem_sub p hX.1 (B.mem_ofInt p cx)) hF.2)
    (B.mem_mul p (B.mem_sub p hX.2 (B.mem_ofInt p cy)) hF.1)

/-! ### Bisection -/

/-- Signed-integer ball: centre `z`, radius `r` (mantissas). -/
def B.ofZ (z : ℤ) (r : ℕ) : B := ⟨decide (z < 0), z.natAbs, r⟩

/-- Two halves covering `b`: centres `c ∓ h`, radius `h + 1`, with `h = ⌈r/2⌉`.
This is exactly the split emulated by `notes/afftube_ballcheck.py`. -/
def B.halves (b : B) : B × B :=
  let c := zval b.s b.m
  let h := (b.r + 1) / 2
  (B.ofZ (c - h) (h + 1), B.ofZ (c + h) (h + 1))

theorem B.mem_ofZ_iff {p : ℕ} {z : ℤ} {r : ℕ} {x : ℝ} :
    B.Mem p (B.ofZ z r) x ↔ |x - val p z| ≤ (r : ℝ) / 2 ^ p := by
  simp only [B.Mem, B.ofZ, B.zval_decide]

theorem B.mem_halves {p : ℕ} {b : B} {x : ℝ} (hx : B.Mem p b x) :
    B.Mem p (B.halves b).1 x ∨ B.Mem p (B.halves b).2 x := by
  simp only [B.halves, B.mem_ofZ_iff]
  unfold B.Mem at hx
  set c := zval b.s b.m
  set h := (b.r + 1) / 2
  have hu := B.two_pow_pos p
  have hr : (b.r : ℝ) ≤ 2 * h := by
    have : b.r ≤ 2 * h := by omega
    exact_mod_cast this
  have hr' : (b.r : ℝ) / 2 ^ p ≤ 2 * ((h : ℝ) / 2 ^ p) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hr hu.le
  have h1 : (0 : ℝ) ≤ 1 / 2 ^ p := by positivity
  have eh : ((h : ℝ) + 1) / 2 ^ p = (h : ℝ) / 2 ^ p + 1 / 2 ^ p := add_div _ _ _
  have e1 : ((c : ℝ) - h) / 2 ^ p = (c : ℝ) / 2 ^ p - (h : ℝ) / 2 ^ p := sub_div _ _ _
  have e2 : ((c : ℝ) + h) / 2 ^ p = (c : ℝ) / 2 ^ p + (h : ℝ) / 2 ^ p := add_div _ _ _
  rw [abs_le] at hx
  unfold val at hx ⊢
  push_cast
  rw [abs_le, abs_le]
  rcases le_total x ((c : ℝ) / 2 ^ p) with hxc | hxc
  · left; constructor <;> linarith [hx.1, hx.2]
  · right; constructor <;> linarith [hx.1, hx.2]

/-! ### Sign checker with bisection -/

/-- `pos = true`: check `0 < w`; `pos = false`: check `w < 0`. -/
def sgnB (pos : Bool) (b : B) : Bool := if pos then b.posB else b.negB

/-- The sign condition checked by `sgnB`. -/
def WSign : Bool → ℝ → Prop
  | true, v => 0 < v
  | false, v => v < 0

theorem WSign_of_sgnB {p : ℕ} {pos : Bool} {b : B} {v : ℝ} (h : sgnB pos b = true)
    (hv : B.Mem p b v) : WSign pos v := by
  cases pos
  · exact B.neg_of_negB p h hv
  · exact B.pos_of_posB p h hv

/-- Sign check of `wc` on a box, splitting it 2 × 2 and retrying, up to `fuel` levels. -/
def wSignRec (p : ℕ) (QB : QF B) (cx cy : ℤ) (pos : Bool) : ℕ → B × B → Bool
  | 0, X => sgnB pos (wcB p QB cx cy X)
  | n + 1, X => sgnB pos (wcB p QB cx cy X) ||
      (let hx := B.halves X.1
       let hy := B.halves X.2
       wSignRec p QB cx cy pos n (hx.1, hy.1) && wSignRec p QB cx cy pos n (hx.1, hy.2) &&
       wSignRec p QB cx cy pos n (hx.2, hy.1) && wSignRec p QB cx cy pos n (hx.2, hy.2))

theorem wSignRec_sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) (cx cy : ℤ)
    (pos : Bool) : ∀ n X, wSignRec p QB cx cy pos n X = true →
      ∀ q, Mem2 p X q → WSign pos (wc Q cx cy q)
  | 0, X, h, q, hq => WSign_of_sgnB h (wcB_sound hQ cx cy hq)
  | n + 1, X, h, q, hq => by
    simp only [wSignRec, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨h11, h12⟩, h21⟩, h22⟩
    · exact WSign_of_sgnB h (wcB_sound hQ cx cy hq)
    · rcases B.mem_halves hq.1 with hx | hx <;> rcases B.mem_halves hq.2 with hy | hy
      · exact wSignRec_sound hQ cx cy pos n _ h11 q ⟨hx, hy⟩
      · exact wSignRec_sound hQ cx cy pos n _ h12 q ⟨hx, hy⟩
      · exact wSignRec_sound hQ cx cy pos n _ h21 q ⟨hx, hy⟩
      · exact wSignRec_sound hQ cx cy pos n _ h22 q ⟨hx, hy⟩

/-! ### The `x = 0` condition and the whole-list checker -/

/-- Where a box may touch `x = 0`: cycles 1–3 (`pos = true`) need `y ≤ 1/2` there, cycle 4
(`pos = false`) needs `y > 0`. -/
def x0okB (p : ℕ) (pos : Bool) (X : B × B) : Bool :=
  X.1.posB || X.1.negB || (if pos then X.2.leRatB p 1 2 else X.2.posB)

theorem x0okB_sound {p : ℕ} {pos : Bool} {X : B × B} (h : x0okB p pos X = true) :
    ∀ q, Mem2 p X q → q.1 = 0 → (if pos then q.2 < 1 else 0 < q.2) := by
  intro q hq hq0
  simp only [x0okB, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact absurd hq0 (B.pos_of_posB p h hq.1).ne'
  · exact absurd hq0 (B.neg_of_negB p h hq.1).ne
  · cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact B.pos_of_posB p h hq.2
    · simp only [↓reduceIte] at h ⊢
      have := B.le_of_leRatB p h hq.2
      push_cast at this
      linarith

/-- The tube checker: angular sign (with bisection) and the `x = 0` condition on every box. -/
def tubeOK (p : ℕ) (QB : QF B) (cx cy : ℤ) (pos : Bool) (fuel : ℕ) (es : List (B × B)) :
    Bool :=
  es.all (fun X => wSignRec p QB cx cy pos fuel X && x0okB p pos X)

theorem tubeOK_sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {cx cy : ℤ}
    {pos : Bool} {fuel : ℕ} {es : List (B × B)} (h : tubeOK p QB cx cy pos fuel es = true) :
    ∀ e ∈ es, ∀ q, Mem2 p e q →
      WSign pos (wc Q cx cy q) ∧ (q.1 = 0 → if pos then q.2 < 1 else 0 < q.2) := by
  intro e he q hq
  simp only [tubeOK, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨hw, hx⟩ := h e he
  exact ⟨wSignRec_sound hQ cx cy pos fuel e hw q hq, x0okB_sound hx q hq⟩

/-! ### The a-priori boxes along a chain and on the crossing step -/

/-- **Chain enclosure.** Every point of a solution on `[0, T)` lies in the a-priori box `E` of
some step of the chain. (`Ico`: for `ss = []` the statement is empty; the endpoint is covered
by the crossing box.) -/
theorem checkChainAff_sound_E {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {δ : ℝ}
    (hδ : |δ| ≤ 1) :
    ∀ (ss : List AStepData) (X₀ : AF2), checkChainAff p QB X₀ ss = true →
    ∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (aut Q.field) (Icc 0 (chainTimeAff ss)) →
      AF.Mem2 p δ X₀ (γ 0) →
      ∀ t ∈ Ico 0 (chainTimeAff ss), ∃ s ∈ ss, Mem2 p s.E (γ t)
  | [], _, _ => by
    intro γ _ _ t ht
    simp only [chainTimeAff, List.map_nil, chainTime, mem_Ico] at ht
    linarith [ht.1, ht.2]
  | s :: ss, X₀, hc => by
    intro γ hγ h0 t ht
    simp only [checkChainAff, Bool.and_eq_true] at hc
    obtain ⟨⟨hstep, -⟩, hrest⟩ := hc
    obtain ⟨-, all₁⟩ := AStep.check_sound hQ hstep hδ
    have hcs : (s.cert X₀).ball.h = s.toSD.h := rfl
    have hh : 0 ≤ s.toSD.h := by unfold StepData.h; positivity
    have hT : 0 ≤ chainTimeAff ss := chainTime_nonneg _
    rw [hcs] at all₁
    rw [chainTimeAff_cons] at hγ ht
    have hγ₁ : IsIntegralCurveOn γ (aut Q.field) (Icc 0 s.toSD.h) :=
      hγ.mono (Icc_subset_Icc le_rfl (by linarith))
    obtain ⟨inE, hend⟩ := all₁ γ hγ₁ h0
    by_cases hts : t ≤ s.toSD.h
    · exact ⟨s, by simp, inE t ⟨ht.1, hts⟩⟩
    · obtain ⟨s', hs', hm⟩ := checkChainAff_sound_E hQ hδ ss s.X₁ hrest _
        (IsIntegralCurveOn.shift hh hγ) (by simpa using (show AF.Mem2 p δ s.X₁ _ from hend))
        (t - s.toSD.h) ⟨by linarith [not_le.mp hts], by linarith [ht.2]⟩
      refine ⟨s', List.mem_cons_of_mem _ hs', ?_⟩
      simpa using hm

/-- **Crossing-step enclosure.** On the crossing step the solution stays in `d.step.E` for
all `t ∈ [0, h]`, in particular up to the crossing time `τ' < t2 ≤ h`. -/
theorem ACross.check_sound_E {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q)
    {X₀ : AF2} {d : ACross} (hc : d.check p QB X₀ = true) {δ : ℝ} (hδ : |δ| ≤ 1) :
    ∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (aut Q.field) (Icc 0 d.step.toSD.h) →
      AF.Mem2 p δ X₀ (γ 0) → ∀ t ∈ Icc 0 d.step.toSD.h, Mem2 p d.step.E (γ t) := by
  intro γ hγ h0
  simp only [ACross.check, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hstep, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  exact ((AStep.check_sound hQ hstep hδ).2 γ hγ h0).1

/-! ### Returns for a segment, with the boxes of the whole arc -/

/-- The list of a-priori boxes of a segment run: all chain steps, then the crossing step. -/
def tubeBoxes (ss : List AStepData) (d : ACross) : List (B × B) := ss.map AStepData.E ++ [d.step.E]

/-- **Certified returns for every point of a segment, with the boxes of the arc.** The return
part is the proof of `yz_seg_return` (copied, not changed); the new conjunct says that every
point of the arc on `[0, τ]` lies in one of the `tubeBoxes`. -/
theorem yz_seg_return_E {p m r : ℕ} {ss : List AStepData} {d : ACross} (hr : 0 < r)
    (hc : checkChainAff p (yzQB p) (segBox m r) ss = true)
    (hx : d.check p (yzQB p) (chainLastAff (segBox m r) ss) = true)
    (hlo : 0 < (d.Pln : ℝ) / d.Pld) (hhi : (d.Phn : ℝ) / d.Phd < 1) :
    ∀ y ∈ Icc (((m : ℝ) - r) / 2 ^ p) (((m : ℝ) + r) / 2 ^ p),
      ∃ γ : ℝ → ℝ × ℝ, ∃ τ P : ℝ,
        ReturnAt yuZengSystem.toFun (verticalSection 0) yzWindow y γ τ P ∧
        ∀ t ∈ Icc 0 τ, ∃ e ∈ tubeBoxes ss d, Mem2 p e (γ t) := by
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
  refine ⟨γ, chainTimeAff ss + τ', (γ (chainTimeAff ss + τ')).2,
    ⟨by linarith, ?_, ?_, ⟨by linarith, by linarith⟩, ?_, ?_⟩, ?_⟩
  · rw [← yzQ_field]; exact hγ.mono (Icc_subset_Icc le_rfl (by linarith))
  · rw [h0]; rfl
  · simp only [verticalSection]; exact Prod.ext hx0 rfl
  · intro t ht
    refine offW_not_mem ?_ (fun z hz => hz.1)
    by_cases hts : t ≤ chainTimeAff ss
    · exact hav t ⟨ht.1, hts⟩
    · have := hpos (t - chainTimeAff ss) ⟨by linarith [not_le.mp hts], by linarith [ht.2]⟩
      intro h0'; simp only [add_sub_cancel] at this; exact absurd h0' this.ne'
  · intro t ht
    by_cases htT : t < chainTimeAff ss
    · obtain ⟨s, hs, hm⟩ :=
        checkChainAff_sound_E hQ hδ ss _ hc γ hγC (by rw [h0]; exact hX) t ⟨ht.1, htT⟩
      exact ⟨s.E, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨s, hs, rfl⟩)), hm⟩
    · have hm := ACross.check_sound_E hQ hx hδ _ (IsIntegralCurveOn.shift hT hγ)
        (by simpa using hlast) (t - chainTimeAff ss)
        ⟨by linarith [not_lt.mp htT], by linarith [ht.2]⟩
      refine ⟨d.step.E, List.mem_append.mpr (Or.inr (List.mem_singleton_self _)), ?_⟩
      simpa using hm

/-- **Identification.** For **any** local Poincaré map on `[a, b]`, the arc from `y` lies in
the boxes of a certified segment run containing `y`. -/
theorem orbit_mem_tubeBoxes {p m r : ℕ} {ss : List AStepData} {d : ACross} (hr : 0 < r)
    (hc : checkChainAff p (yzQB p) (segBox m r) ss = true)
    (hx : d.check p (yzQB p) (chainLastAff (segBox m r) ss) = true)
    (hlo : 0 < (d.Pln : ℝ) / d.Pld) (hhi : (d.Phn : ℝ) / d.Phd < 1)
    {a b : ℝ} (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow a b)
    {y : ℝ} (hyab : y ∈ Icc a b)
    (hy : y ∈ Icc (((m : ℝ) - r) / 2 ^ p) (((m : ℝ) + r) / 2 ^ p)) :
    ∀ t ∈ Icc 0 (Φ.τ y), ∃ e ∈ tubeBoxes ss d, Mem2 p e (Φ.orbit y t) := by
  obtain ⟨γ, τ, P, hR, hbox⟩ := yz_seg_return_E hr hc hx hlo hhi y hy
  obtain ⟨e1, -⟩ := LocalPoincareMap.eq_of_return yuZengSystem_locallyLipschitz Φ
    (injOn_verticalSection 0 yzWindow) hyab hR.solves le_rfl hR.τ_pos hR.init hR.ret
    hR.ret_mem hR.avoid
  have heq : EqOn (Φ.orbit y) γ (Icc 0 τ) :=
    IsIntegralCurveOn.eqOn_Icc_of_locallyLipschitz yuZengSystem_locallyLipschitz
      (e1 ▸ Φ.solves y hyab) hR.solves (by rw [Φ.init y hyab, hR.init])
  intro t ht
  rw [e1] at ht
  rw [heq ht]
  exact hbox t ht

/-! ### From the boxes to "the arc lies in the angular region" -/

/-- `wc` vanishes at its own centre. -/
theorem wc_center (Q : QF ℝ) (cx cy : ℤ) (q : ℝ × ℝ) (h1 : q.1 = cx) (h2 : q.2 = cy) :
    wc Q cx cy q = 0 := by
  simp [wc, h1, h2]

/-- **Arc in the angular region, cycles 1–3 (centre `(0,0)`, counter-clockwise).** If the arc of
a fixed point `y ∈ (a, b)` lies in boxes on which `wc > 0` and which meet `x = 0` only below
`y = 1`, then along the arc `wc > 0`, and the arc meets `x = 0` only outside
`Icc 0 a ∪ Ici b` (the removed set `K₀` of `Hilbert16.Ode.AngularTube`). -/
theorem arc_W0_of_boxes {a b : ℝ}
    (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow a b)
    {y : ℝ} (hy : y ∈ Ioo a b) (hfix : Φ.P y = y) {p : ℕ} {es : List (B × B)}
    (hmem : ∀ t ∈ Icc 0 (Φ.τ y), ∃ e ∈ es, Mem2 p e (Φ.orbit y t))
    (hW : ∀ e ∈ es, ∀ q, Mem2 p e q → 0 < wc yzQ 0 0 q)
    (hX0 : ∀ e ∈ es, ∀ q, Mem2 p e q → q.1 = 0 → q.2 < 1) :
    ∀ t ∈ Icc 0 (Φ.τ y), 0 < wc yzQ 0 0 (Φ.orbit y t) ∧
      ((Φ.orbit y t).1 = 0 → (Φ.orbit y t).2 ∉ Icc 0 a ∪ Ici b) := by
  have hyI : y ∈ Icc a b := Ioo_subset_Icc_self hy
  have ha : 0 < a := (Φ.subset ⟨le_rfl, (hy.1.trans hy.2).le⟩).1
  have hyout : y ∉ Icc 0 a ∪ Ici b := by
    rintro (h | h)
    · exact absurd h.2 (not_le.mpr hy.1)
    · exact absurd (show b ≤ y from h) (not_le.mpr hy.2)
  intro t ht
  obtain ⟨e, he, hm⟩ := hmem t ht
  have hw := hW e he _ hm
  refine ⟨hw, fun hx0 => ?_⟩
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst h0
    rw [Φ.init y hyI]
    simpa [verticalSection] using hyout
  rcases eq_or_lt_of_le ht.2 with hT | hlt
  · subst hT
    rw [Φ.ret y hyI, hfix]
    simpa [verticalSection] using hyout
  have hnot : (Φ.orbit y t).2 ∉ Ioo (0 : ℝ) 1 := fun h =>
    Φ.avoid y hyI t ⟨hpos, hlt⟩ ⟨(Φ.orbit y t).2, h, Prod.ext hx0.symm rfl⟩
  have h1 : (Φ.orbit y t).2 < 1 := hX0 e he _ hm hx0
  have hle : (Φ.orbit y t).2 ≤ 0 := by
    by_contra h
    exact hnot ⟨lt_of_not_ge h, h1⟩
  have hne : (Φ.orbit y t).2 ≠ 0 := by
    intro h
    have := wc_center yzQ 0 0 (Φ.orbit y t) (by simpa using hx0) (by simpa using h)
    linarith
  have hlt0 : (Φ.orbit y t).2 < 0 := lt_of_le_of_ne hle hne
  rintro (h | h)
  · exact absurd h.1 (not_le.mpr hlt0)
  · have : b ≤ (Φ.orbit y t).2 := h
    linarith [hy.1, hy.2]

/-- **Arc in the angular region, cycle 4 (centre `(0,1)`, clockwise).** As `arc_W0_of_boxes`
with `wc < 0` about `(0, 1)` and boxes meeting `x = 0` only above `y = 0`; the arc then meets
`x = 0` only outside `Iic a ∪ Icc b 1` (the removed set `K₁`). This uses only Φ and the
boxes, not the shape of the cycle-4 chain. -/
theorem arc_W1_of_boxes {a b : ℝ}
    (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow a b)
    {y : ℝ} (hy : y ∈ Ioo a b) (hfix : Φ.P y = y) {p : ℕ} {es : List (B × B)}
    (hmem : ∀ t ∈ Icc 0 (Φ.τ y), ∃ e ∈ es, Mem2 p e (Φ.orbit y t))
    (hW : ∀ e ∈ es, ∀ q, Mem2 p e q → wc yzQ 0 1 q < 0)
    (hX0 : ∀ e ∈ es, ∀ q, Mem2 p e q → q.1 = 0 → 0 < q.2) :
    ∀ t ∈ Icc 0 (Φ.τ y), wc yzQ 0 1 (Φ.orbit y t) < 0 ∧
      ((Φ.orbit y t).1 = 0 → (Φ.orbit y t).2 ∉ Iic a ∪ Icc b 1) := by
  have hyI : y ∈ Icc a b := Ioo_subset_Icc_self hy
  have ha1 : a < 1 := (Φ.subset ⟨le_rfl, (hy.1.trans hy.2).le⟩).2
  have hyout : y ∉ Iic a ∪ Icc b 1 := by
    rintro (h | h)
    · exact absurd (show y ≤ a from h) (not_le.mpr hy.1)
    · exact absurd h.1 (not_le.mpr hy.2)
  intro t ht
  obtain ⟨e, he, hm⟩ := hmem t ht
  have hw := hW e he _ hm
  refine ⟨hw, fun hx0 => ?_⟩
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst h0
    rw [Φ.init y hyI]
    simpa [verticalSection] using hyout
  rcases eq_or_lt_of_le ht.2 with hT | hlt
  · subst hT
    rw [Φ.ret y hyI, hfix]
    simpa [verticalSection] using hyout
  have hnot : (Φ.orbit y t).2 ∉ Ioo (0 : ℝ) 1 := fun h =>
    Φ.avoid y hyI t ⟨hpos, hlt⟩ ⟨(Φ.orbit y t).2, h, Prod.ext hx0.symm rfl⟩
  have h0' : 0 < (Φ.orbit y t).2 := hX0 e he _ hm hx0
  have hge : 1 ≤ (Φ.orbit y t).2 := by
    by_contra h
    exact hnot ⟨h0', lt_of_not_ge h⟩
  have hne : (Φ.orbit y t).2 ≠ 1 := by
    intro h
    have := wc_center yzQ 0 1 (Φ.orbit y t) (by simpa using hx0) (by simpa using h)
    linarith
  have hgt : 1 < (Φ.orbit y t).2 := lt_of_le_of_ne hge (Ne.symm hne)
  rintro (h | h)
  · have : (Φ.orbit y t).2 ≤ a := h
    linarith
  · exact absurd h.2 (not_le.mpr hgt)

/-- `arc_W0_of_boxes` with the box conditions discharged by a kernel-checked `tubeOK`. -/
theorem arc_W0_of_tubeOK {a b : ℝ}
    (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow a b)
    {y : ℝ} (hy : y ∈ Ioo a b) (hfix : Φ.P y = y) {p fuel : ℕ} {es : List (B × B)}
    (hmem : ∀ t ∈ Icc 0 (Φ.τ y), ∃ e ∈ es, Mem2 p e (Φ.orbit y t))
    (hok : tubeOK p (yzQB p) 0 0 true fuel es = true) :
    ∀ t ∈ Icc 0 (Φ.τ y), 0 < wc yzQ 0 0 (Φ.orbit y t) ∧
      ((Φ.orbit y t).1 = 0 → (Φ.orbit y t).2 ∉ Icc 0 a ∪ Ici b) :=
  arc_W0_of_boxes Φ hy hfix hmem (fun e he q hq => (tubeOK_sound (yzQB_encl p) hok e he q hq).1)
    (fun e he q hq h => by simpa using (tubeOK_sound (yzQB_encl p) hok e he q hq).2 h)

/-- `arc_W1_of_boxes` with the box conditions discharged by a kernel-checked `tubeOK`. -/
theorem arc_W1_of_tubeOK {a b : ℝ}
    (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow a b)
    {y : ℝ} (hy : y ∈ Ioo a b) (hfix : Φ.P y = y) {p fuel : ℕ} {es : List (B × B)}
    (hmem : ∀ t ∈ Icc 0 (Φ.τ y), ∃ e ∈ es, Mem2 p e (Φ.orbit y t))
    (hok : tubeOK p (yzQB p) 0 1 false fuel es = true) :
    ∀ t ∈ Icc 0 (Φ.τ y), wc yzQ 0 1 (Φ.orbit y t) < 0 ∧
      ((Φ.orbit y t).1 = 0 → (Φ.orbit y t).2 ∉ Iic a ∪ Icc b 1) :=
  arc_W1_of_boxes Φ hy hfix hmem (fun e he q hq => (tubeOK_sound (yzQB_encl p) hok e he q hq).1)
    (fun e he q hq h => by simpa using (tubeOK_sound (yzQB_encl p) hok e he q hq).2 h)

end H16Num
