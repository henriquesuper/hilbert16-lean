/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.Pair2Leg
import Hilbert16.Ode.LegMap
import Hilbert16.Ode.TimeScale
import Hilbert16.Ode.EndAvoid

/-!
# From the certificates of one leg to a `LegMap` with divided-difference bounds (M6, cycle 4)

For a leg integrated in `u = σ23 z = (−y, x)` with the field `(yzQ.scale κ).conj σ23`, from the
start level `u₁ = w₁` (the section `y = −w₁`) to the first crossing of `u₁ = w₂` (`y = −w₂`):

* `firstHit_bound_of_run`: a certified run from a point `y` bounds the crossing value of **every**
  solution from `(w₁, y)` that stays above `w₂` before its crossing (`firstHit_unique`). This is
  how the endpoint runs (other step grids) give the image interval.
* `legMap_of_certs`: the whole-input C0 run, the pair run and the endpoint bounds give a `LegMap`
  of `yuZengSystem.toFun` between `sec v₁` and `sec v₂` (`vᵢ = −wᵢ`), in original coordinates
  and time
  (`orbit y t = σ23⁻¹ (γ_y (t κ))`, `τ = τ_u/κ`), that avoids the window `{0} × (0, 1)`
  (`legWinOK`), together with `DDOn L.P m M` on the input interval.
-/

open Set

namespace H16Num

theorem ACrossL.check_r_le {p : ℕ} {QB : QF B} {w : ℤ} {X₀ : AF2} {d : ACross}
    (hc : ACrossL.check p QB w X₀ d = true) : d.r ≤ d.c := by
  simp only [ACrossL.check, Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, h⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  exact h

/-- **Endpoint bounds from a certified run.** -/
theorem firstHit_bound_of_run {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q)
    {w₁ w₂ : ℤ} {cneg : Bool} {m r : ℕ} {ss : List AStepData} {d : ACross} (hr : 0 < r)
    (hc : checkChainAff p QB (segBoxL p w₁ cneg m r) ss = true)
    (hx : ACrossL.check p QB w₂ (chainLastAff (segBoxL p w₁ cneg m r) ss) d = true)
    (hab : aboveLevelB p w₂ ss = true) {y : ℝ}
    (hy : y ∈ Icc (((zval cneg m : ℤ) : ℝ) / 2 ^ p - (r : ℝ) / 2 ^ p)
      (((zval cneg m : ℤ) : ℝ) / 2 ^ p + (r : ℝ) / 2 ^ p))
    {γ' : ℝ → ℝ × ℝ} {A' τ' : ℝ} (hγ' : IsIntegralCurveOn γ' (aut Q.field) (Icc 0 A'))
    (h0 : γ' 0 = ((w₁ : ℝ), y)) (hτ' : τ' ∈ Icc 0 A') (hw : (γ' τ').1 = w₂)
    (hab' : ∀ t ∈ Ico 0 τ', (w₂ : ℝ) < (γ' t).1) :
    (d.Pln : ℝ) / d.Pld ≤ (γ' τ').2 ∧ (γ' τ').2 ≤ (d.Phn : ℝ) / d.Phd := by
  obtain ⟨γ, τ, hγ, h0γ, hτ, hxw, habγ, hPlo, hPhi, ht2h, -⟩ :=
    yz_leg_return_E hQ hr hc hx hab y hy
  have ht1 : 0 ≤ d.t1 p := by unfold ACross.t1; positivity
  have hT : 0 ≤ chainTimeAff ss := chainTime_nonneg _
  obtain ⟨-, e⟩ := firstHit_unique (QF.field_locallyLipschitz Q) hγ hγ' (h0γ.trans h0'.symm)
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ hτ' hxw hw habγ hab'
  rw [← e]
  exact ⟨hPlo, hPhi⟩
where h0' := h0

theorem ACrossL.check_t2_le {p : ℕ} {QB : QF B} {w : ℤ} {X₀ : AF2} {d : ACross}
    (hc : ACrossL.check p QB w X₀ d = true) : d.t2 p ≤ d.step.toSD.h := by
  simp only [ACrossL.check, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hd0⟩, ht2⟩, -⟩, -⟩, -⟩ := hc
  have hu : (0 : ℝ) < 2 ^ p := by positivity
  change _ ≤ (d.step.hn : ℝ) / d.step.hd
  unfold ACross.t2
  have hdR : (0 : ℝ) < d.step.hd := by exact_mod_cast hd0
  rw [div_le_div_iff₀ hu hdR]
  have : (((d.c + d.r) * d.step.hd : ℕ) : ℝ) ≤ ((d.step.hn * 2 ^ p : ℕ) : ℝ) := by
    exact_mod_cast ht2
  push_cast at this ⊢; linarith

/-- **The arc of any certified run lies in its boxes.** -/
theorem arc_mem_tubeBoxes_G {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q)
    {w₂ : ℤ} {X₀ : AF2} {ss : List AStepData} {d : ACross}
    (hc : checkChainAff p QB X₀ ss = true)
    (hx : ACrossL.check p QB w₂ (chainLastAff X₀ ss) d = true) {γ : ℝ → ℝ × ℝ}
    (hγ : IsIntegralCurveOn γ (aut Q.field) (Icc 0 (chainTimeAff ss + d.step.toSD.h)))
    {δ : ℝ} (hδ : |δ| ≤ 1) (h0 : AF.Mem2 p δ X₀ (γ 0)) :
    ∀ t ∈ Icc 0 (chainTimeAff ss + d.step.toSD.h), ∃ e ∈ tubeBoxes ss d, Mem2 p e (γ t) := by
  have hT : 0 ≤ chainTimeAff ss := chainTime_nonneg _
  have hh : 0 ≤ d.step.toSD.h := by unfold StepData.h; positivity
  have hγC : IsIntegralCurveOn γ (aut Q.field) (Icc 0 (chainTimeAff ss)) :=
    hγ.mono (Icc_subset_Icc le_rfl (by linarith))
  obtain ⟨-, allC⟩ := checkChainAff_sound hQ hδ ss _ hc
  obtain ⟨hlast, -⟩ := allC γ hγC h0
  intro t ht
  by_cases htT : t < chainTimeAff ss
  · obtain ⟨s, hs, hm⟩ := checkChainAff_sound_E hQ hδ ss _ hc γ hγC h0 t ⟨ht.1, htT⟩
    exact ⟨s.E, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨s, hs, rfl⟩)), hm⟩
  · have hm := ACrossL.check_sound_E hQ hx hδ _ (IsIntegralCurveOn.shift hT hγ)
      (by simpa using hlast) (t - chainTimeAff ss)
      ⟨by linarith [not_lt.mp htT], by linarith [ht.2]⟩
    refine ⟨d.step.E, List.mem_append.mpr (Or.inr (List.mem_singleton_self _)), ?_⟩
    simpa using hm

/-- Window avoidance of a certified leg run, read in original coordinates: the property each
leg must provide (by `legWinOK` for legs 2–8, `legAvoid_final` for leg 9, `legAvoid_chain` for
leg 1). -/
def LegAvoid (p : ℕ) (Q : QF ℝ) (σ : SPerm) (w₂ : ℤ) (X₀ : AF2) (ss : List AStepData)
    (d : ACross) : Prop :=
  ∀ (γ : ℝ → ℝ × ℝ) (δ τ : ℝ), |δ| ≤ 1 →
    IsIntegralCurveOn γ (aut Q.field) (Icc 0 (chainTimeAff ss + d.step.toSD.h)) →
    AF.Mem2 p δ X₀ (γ 0) → τ ∈ Ioo (chainTimeAff ss + d.t1 p) (chainTimeAff ss + d.t2 p) →
    (∀ t ∈ Ico 0 τ, (w₂ : ℝ) < (γ t).1) →
    ∀ t ∈ Ioo 0 τ, σ.inv.app (γ t) ∉ verticalSection 0 '' yzWindow

/-- Legs 2–8: no box of the run touches the window. -/
theorem legAvoid_of_legWinOK {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {σ : SPerm}
    {w₂ : ℤ} {X₀ : AF2} {ss : List AStepData} {d : ACross}
    (hc : checkChainAff p QB X₀ ss = true)
    (hx : ACrossL.check p QB w₂ (chainLastAff X₀ ss) d = true)
    (hwin : legWinOK p σ (tubeBoxes ss d) = true) : LegAvoid p Q σ w₂ X₀ ss d := by
  intro γ δ τ hδ hγ h0 hτ _ t ht
  have := ACrossL.check_t2_le hx
  obtain ⟨e, he, hm⟩ := arc_mem_tubeBoxes_G hQ hc hx hγ hδ h0 t
    ⟨ht.1.le, by linarith [ht.2, hτ.2]⟩
  exact legWinOK_sound hwin e he _ hm

/-- Leg 9 (ends on the window): the chain boxes miss it, and on the crossing step `u₁ > w₂`
before the crossing keeps the orbit off it (`hfin`). -/
theorem legAvoid_final {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {σ : SPerm}
    {w₂ : ℤ} {X₀ : AF2} {ss : List AStepData} {d : ACross}
    (hc : checkChainAff p QB X₀ ss = true)
    (hwin : legWinOK p σ (ss.map AStepData.E) = true)
    (hfin : ∀ u : ℝ × ℝ, (w₂ : ℝ) < u.1 → σ.inv.app u ∉ verticalSection 0 '' yzWindow) :
    LegAvoid p Q σ w₂ X₀ ss d := by
  intro γ δ τ hδ hγ h0 hτ habv t ht
  by_cases htT : t < chainTimeAff ss
  · have hT : 0 ≤ chainTimeAff ss := chainTime_nonneg _
    have hh : 0 ≤ d.step.toSD.h := by unfold StepData.h; positivity
    obtain ⟨s, hs, hm⟩ := checkChainAff_sound_E hQ hδ ss _ hc γ
      (hγ.mono (Icc_subset_Icc le_rfl (by linarith))) h0 t ⟨ht.1.le, htT⟩
    exact legWinOK_sound hwin s.E (List.mem_map.mpr ⟨s, hs, rfl⟩) _ hm
  · exact hfin _ (habv t ⟨ht.1.le, ht.2⟩)

/-- Leg 1 (starts on the window): `chainWinOK` on the chain, and the crossing box misses it. -/
theorem legAvoid_chain {p : ℕ} {QB₀ : QF B} {Q₀ : QF ℝ} (hQ₀ : QF.Encl p QB₀ Q₀) {σ : SPerm}
    {QB : QF B} (hQ : QF.Encl p QB (Q₀.conj σ)) {w₂ : ℤ} {X₀ : AF2} {ss : List AStepData}
    {d : ACross} (hc : checkChainAff p QB X₀ ss = true)
    (hx : ACrossL.check p QB w₂ (chainLastAff X₀ ss) d = true)
    (hw : chainWinOK p QB₀ σ X₀ ss = true) (hwx : winMissB p σ d.step.E = true) :
    LegAvoid p (Q₀.conj σ) σ w₂ X₀ ss d := by
  intro γ δ τ hδ hγ h0 hτ _ t ht
  have hT : 0 ≤ chainTimeAff ss := chainTime_nonneg _
  have hh : 0 ≤ d.step.toSD.h := by unfold StepData.h; positivity
  have hγC := hγ.mono (Icc_subset_Icc le_rfl (show chainTimeAff ss ≤ _ by linarith))
  by_cases htT : t ≤ chainTimeAff ss
  · exact chainWinOK_sound hQ₀ hQ hδ ss X₀ hc hw γ hγC h0 t ⟨ht.1, htT⟩
  · have := ACrossL.check_t2_le hx
    obtain ⟨-, allC⟩ := checkChainAff_sound hQ hδ ss _ hc
    obtain ⟨hlast, -⟩ := allC γ hγC h0
    have hm := ACrossL.check_sound_E hQ hx hδ _ (IsIntegralCurveOn.shift hT hγ)
      (by simpa using hlast) (t - chainTimeAff ss)
      ⟨by linarith [not_le.mp htT], by linarith [ht.2, hτ.2]⟩
    exact winMissB_sound hwx (by simpa using hm)

/-- **Endpoint bounds from a certified run, any start box.** -/
theorem firstHit_bound_of_run_G {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q)
    {w₂ : ℤ} {X₀ : AF2} {ss : List AStepData} {d : ACross}
    (hc : checkChainAff p QB X₀ ss = true)
    (hx : ACrossL.check p QB w₂ (chainLastAff X₀ ss) d = true)
    (hab : aboveLevelB p w₂ ss = true) {q : ℝ × ℝ} {δ : ℝ} (hδ : |δ| ≤ 1)
    (hX : AF.Mem2 p δ X₀ q)
    {γ' : ℝ → ℝ × ℝ} {A' τ' : ℝ} (hγ' : IsIntegralCurveOn γ' (aut Q.field) (Icc 0 A'))
    (h0 : γ' 0 = q) (hτ' : τ' ∈ Icc 0 A') (hw : (γ' τ').1 = w₂)
    (hab' : ∀ t ∈ Ico 0 τ', (w₂ : ℝ) < (γ' t).1) :
    (d.Pln : ℝ) / d.Pld ≤ (γ' τ').2 ∧ (γ' τ').2 ≤ (d.Phn : ℝ) / d.Phd := by
  obtain ⟨γ, τ, hγ, h0γ, hτ, hxw, habγ, hPlo, hPhi, ht2h, -⟩ :=
    yz_leg_return_G hQ hc hx hab hδ hX
  have ht1 : 0 ≤ d.t1 p := by unfold ACross.t1; positivity
  have hT : 0 ≤ chainTimeAff ss := chainTime_nonneg _
  obtain ⟨-, e⟩ := firstHit_unique (QF.field_locallyLipschitz Q) hγ hγ' (h0γ.trans h0.symm)
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ hτ' hxw hw habγ hab'
  rw [← e]
  exact ⟨hPlo, hPhi⟩

/-- **A leg map from the certificates of one leg, generic form.** Any signed permutation `σ`,
any start box `X₀` / pair start `Z₀` with start points `st y` (in `u`), sections given by
`σ⁻¹ ∘ st = S₁` and `σ⁻¹ (w₂, ·) = S₂`, and window avoidance as a hypothesis (`LegAvoid`).
Besides the `LegMap` and its `DDOn` bound, it gives a uniform lower bound on `τ` and the arc in
the run's boxes taken back to original coordinates (for `τ_lb` and the tube). -/
theorem legMap_of_certs_G {p : ℕ} {QB : QF B} {κ : ℝ} (hκ : 0 < κ) {σ : SPerm}
    (hQ : QF.Encl p QB ((yzQ.scale κ).conj σ))
    {w₂ : ℤ} {X₀ : AF2} {r kk : ℕ} {ss : List AStepData} {d : ACross} (hr : 0 < r)
    (hc : checkChainAff p QB X₀ ss = true)
    (hx : ACrossL.check p QB w₂ (chainLastAff X₀ ss) d = true)
    (hab : aboveLevelB p w₂ ss = true)
    (hav : LegAvoid p ((yzQ.scale κ).conj σ) σ w₂ X₀ ss d)
    (hkk : r * r ≤ 2 * kk * 2 ^ p) {Z₀ : KQ2} {ps : List PStepDataQ} {cs : PStepDataQ}
    (hpc : checkChainQ p QB ⟨false, kk, kk⟩ ⟨false, 0, r⟩ Z₀ ps = true)
    (hcs : (cs.cert (chainLastQ Z₀ ps)).check p QB ⟨false, kk, kk⟩ ⟨false, 0, r⟩ = true)
    {o : KQ2} {D1 D2 : B} {X : B × B}
    (ho : (cs.cert (chainLastQ Z₀ ps)).outAt p QB ⟨false, kk, kk⟩ ⟨false, d.c, d.r⟩ = o)
    (hwd : (Q2.hull o.1.2, Q2.hull o.2.2, posBQ p ⟨false, 0, r⟩ o.1, posBQ p ⟨false, 0, r⟩ o.2) =
      (D1, D2, X.1, X.2))
    {Rln Rhn mn Mn : ℤ} {Rld Rhd md Md : ℕ}
    (hwg : winGenB p QB D1 D2 X Rln Rhn Rld Rhd mn Mn md Md = true)
    (hT : chainTimeQ ps = chainTimeAff ss) (hH : cs.hn = d.step.hn ∧ cs.hd = d.step.hd)
    {st : ℝ → ℝ × ℝ} {lo hi lo' hi' : ℝ} (hlohi : lo ≤ hi)
    (hXs : ∀ y ∈ Icc lo hi, ∃ δ : ℝ, |δ| ≤ 1 ∧ AF.Mem2 p δ X₀ (st y))
    (hZs : ∀ y₁ ∈ Icc lo hi, ∀ y₂ ∈ Icc lo hi, y₁ < y₂ →
      ∃ δ : ℝ, |δ| ≤ 1 ∧ ∀ η : ℝ, PMemQ p δ η (y₂ - y₁) Z₀ (st y₁) (st y₂))
    (hwid : ∀ y₁ ∈ Icc lo hi, ∀ y₂ ∈ Icc lo hi, (y₂ - y₁) / 2 ≤ (r : ℝ) / 2 ^ p)
    (hlo' : ∀ (γ' : ℝ → ℝ × ℝ) (A' τ' : ℝ),
      IsIntegralCurveOn γ' (aut ((yzQ.scale κ).conj σ).field) (Icc 0 A') →
      γ' 0 = st lo → τ' ∈ Icc 0 A' → (γ' τ').1 = w₂ →
      (∀ t ∈ Ico 0 τ', (w₂ : ℝ) < (γ' t).1) → lo' ≤ (γ' τ').2)
    (hhi' : ∀ (γ' : ℝ → ℝ × ℝ) (A' τ' : ℝ),
      IsIntegralCurveOn γ' (aut ((yzQ.scale κ).conj σ).field) (Icc 0 A') →
      γ' 0 = st hi → τ' ∈ Icc 0 A' → (γ' τ').1 = w₂ →
      (∀ t ∈ Ico 0 τ', (w₂ : ℝ) < (γ' t).1) → (γ' τ').2 ≤ hi')
    (hm : 0 < (mn : ℝ) / md) {S₁ S₂ : ℝ → ℝ × ℝ}
    (hS₁ : ∀ s, σ.inv.app (st s) = S₁ s) (hS₂ : ∀ s, σ.inv.app ((w₂ : ℝ), s) = S₂ s) :
    ∃ L : LegMap yuZengSystem.toFun S₁ S₂ (Icc lo hi) (Icc lo' hi')
      (verticalSection 0 '' yzWindow),
      DDOn L.P ((mn : ℝ) / md) ((Mn : ℝ) / Md) lo hi ∧
      (∀ y ∈ Icc lo hi, (chainTimeAff ss + d.t1 p) / κ ≤ L.τ y) ∧
      (∀ y ∈ Icc lo hi, ∀ t ∈ Icc 0 (L.τ y),
        ∃ e ∈ (tubeBoxes ss d).map σ.inv.appB, Mem2 p e (L.orbit y t)) := by
  have hret : ∀ y ∈ Icc lo hi, ∃ δ : ℝ, |δ| ≤ 1 ∧ AF.Mem2 p δ X₀ (st y) ∧
      ∃ γ : ℝ → ℝ × ℝ, ∃ τ : ℝ,
        IsIntegralCurveOn γ (aut ((yzQ.scale κ).conj σ).field)
          (Icc 0 (chainTimeAff ss + d.step.toSD.h)) ∧
        γ 0 = st y ∧ τ ∈ Ioo (chainTimeAff ss + d.t1 p) (chainTimeAff ss + d.t2 p) ∧
        (γ τ).1 = w₂ ∧ (∀ t ∈ Ico 0 τ, (w₂ : ℝ) < (γ t).1) ∧
        chainTimeAff ss + d.t2 p ≤ chainTimeAff ss + d.step.toSD.h ∧
        ∀ t ∈ Icc 0 τ, ∃ e ∈ tubeBoxes ss d, Mem2 p e (γ t) := by
    intro y hy
    obtain ⟨δ, hδ, hX⟩ := hXs y hy
    obtain ⟨γ, τ, hγ, h0, hτ, hxw, habv, -, -, ht2h, hbox⟩ := yz_leg_return_G hQ hc hx hab hδ hX
    exact ⟨δ, hδ, hX, γ, τ, hγ, h0, hτ, hxw, habv, ht2h, hbox⟩
  choose! δf hδf hXf γ τ hγ h0 hτ hxw habv ht2h hbox using hret
  set P : ℝ → ℝ := fun y => (γ y (τ y)).2 with hPdef
  have hrc : d.r ≤ d.c := ACrossL.check_r_le hx
  have hT0 : 0 ≤ chainTimeAff ss := chainTime_nonneg _
  have ht1 : 0 ≤ d.t1 p := by unfold ACross.t1; positivity
  have hh : (cs.hn : ℝ) / cs.hd = d.step.toSD.h := by
    simp only [StepData.h, AStepData.toSD, hH.1, hH.2]
  -- divided differences of P (pair run, windowGen)
  have hDD : DDOn P ((mn : ℝ) / md) ((Mn : ℝ) / Md) lo hi := by
    intro y₁ hy₁ y₂ hy₂ hlt
    have hwin' : ∀ y (hy : y ∈ Icc lo hi),
        τ y ∈ Icc (chainTimeQ ps + ((d.c - d.r : ℕ) : ℝ) / 2 ^ p)
          (chainTimeQ ps + ((d.c + d.r : ℕ) : ℝ) / 2 ^ p) := fun y hy => by
      rw [hT]; exact ⟨(hτ y hy).1.le, (hτ y hy).2.le⟩
    have hdom : ∀ y (hy : y ∈ Icc lo hi),
        IsIntegralCurveOn (γ y) (aut ((yzQ.scale κ).conj σ).field)
          (Icc 0 (chainTimeQ ps + (cs.hn : ℝ) / cs.hd)) := fun y hy => by
      rw [hT, hh]; exact hγ y hy
    have ht2 : ((d.c + d.r : ℕ) : ℝ) / 2 ^ p ≤ (cs.hn : ℝ) / cs.hd := by
      rw [hh]; have := ht2h y₁ hy₁; unfold ACross.t2 at this; linarith
    obtain ⟨δ, hδ, hZδ⟩ := hZs y₁ hy₁ y₂ hy₂ hlt
    exact yz_leg_divDiffQ_G hQ hr hkk hpc hcs ho hwd hwg ht2 hlt (hwid y₁ hy₁ y₂ hy₂)
      (hdom y₁ hy₁) (hdom y₂ hy₂) ⟨δ, hδ, fun η => by rw [h0 y₁ hy₁, h0 y₂ hy₂]; exact hZδ η⟩
      (hwin' y₁ hy₁) (hwin' y₂ hy₂) (hxw y₁ hy₁) (hxw y₂ hy₂) hrc
  -- the image interval
  have hloI : lo ∈ Icc lo hi := ⟨le_rfl, hlohi⟩
  have hhiI : hi ∈ Icc lo hi := ⟨hlohi, le_rfl⟩
  have hτI : ∀ y (hy : y ∈ Icc lo hi), τ y ∈ Icc 0 (chainTimeAff ss + d.step.toSD.h) :=
    fun y hy => ⟨by linarith [(hτ y hy).1], by linarith [(hτ y hy).2, ht2h y hy]⟩
  have hPlo : lo' ≤ P lo := hlo' _ _ _ (hγ lo hloI) (h0 lo hloI) (hτI lo hloI) (hxw lo hloI)
    (habv lo hloI)
  have hPhi : P hi ≤ hi' := hhi' _ _ _ (hγ hi hhiI) (h0 hi hhiI) (hτI hi hhiI) (hxw hi hhiI)
    (habv hi hhiI)
  have hmaps := hDD.mapsTo hm hPlo hPhi
  -- the leg map in original coordinates and time
  have hτpos : ∀ y (hy : y ∈ Icc lo hi), 0 < τ y := fun y hy => by linarith [(hτ y hy).1]
  have htk : ∀ y (hy : y ∈ Icc lo hi), ∀ t ∈ Icc 0 (τ y / κ), t * κ ∈ Icc 0 (τ y) :=
    fun y hy t ht => ⟨mul_nonneg ht.1 hκ.le, by have := ht.2; rw [le_div_iff₀ hκ] at this; linarith⟩
  refine ⟨⟨P, fun y => τ y / κ, fun y t => σ.inv.app (γ y (t * κ)), ?_, ?_, ?_, hmaps, ?_, ?_⟩,
    hDD, ?_, ?_⟩
  · intro y hy; exact div_pos (hτpos y hy) hκ
  · intro y hy
    have := IsIntegralCurveOn.of_conj_scale hκ
      ((hγ y hy).mono (Icc_subset_Icc le_rfl (hτI y hy).2))
    rw [yzQ_field] at this
    exact this
  · intro y hy
    simp only [zero_mul, h0 y hy, hS₁]
  · intro y hy
    simp only [div_mul_cancel₀ _ hκ.ne']
    have e : γ y (τ y) = ((γ y (τ y)).1, (γ y (τ y)).2) := rfl
    rw [e, hxw y hy, hS₂]
  · intro y hy t ht
    have htk' : t * κ ∈ Ioo 0 (τ y) := by
      refine ⟨mul_pos ht.1 hκ, ?_⟩
      have := ht.2; rw [lt_div_iff₀ hκ] at this; linarith
    exact hav (γ y) (δf y) (τ y) (hδf y hy) (hγ y hy) (by rw [h0 y hy]; exact hXf y hy)
      (hτ y hy) (habv y hy) _ htk'
  · intro y hy
    exact div_le_div_of_nonneg_right (hτ y hy).1.le hκ.le
  · intro y hy t ht
    obtain ⟨e, he, hm'⟩ := hbox y hy (t * κ) (htk y hy t ht)
    exact ⟨σ.inv.appB e, List.mem_map.mpr ⟨e, he, rfl⟩, mem2_appB hm' σ.inv⟩

/-- **A leg map with divided-difference bounds, from the certificates of one leg.** -/
theorem legMap_of_certs {p : ℕ} {QB : QF B} {κ : ℝ} (hκ : 0 < κ)
    (hQ : QF.Encl p QB ((yzQ.scale κ).conj σ23))
    {w₁ w₂ : ℤ} {cneg : Bool} {m r kk : ℕ} {ss : List AStepData} {d : ACross} (hr : 0 < r)
    (hc : checkChainAff p QB (segBoxL p w₁ cneg m r) ss = true)
    (hx : ACrossL.check p QB w₂ (chainLastAff (segBoxL p w₁ cneg m r) ss) d = true)
    (hab : aboveLevelB p w₂ ss = true) (hwin : legWinOK p σ23 (tubeBoxes ss d) = true)
    (hkk : r * r ≤ 2 * kk * 2 ^ p) {ps : List PStepDataQ} {cs : PStepDataQ}
    (hpc : checkChainQ p QB ⟨false, kk, kk⟩ ⟨false, 0, r⟩ (pairSegQL p w₁ cneg m r) ps = true)
    (hcs : (cs.cert (chainLastQ (pairSegQL p w₁ cneg m r) ps)).check p QB ⟨false, kk, kk⟩
      ⟨false, 0, r⟩ = true)
    {o : KQ2} {D1 D2 : B} {X : B × B}
    (ho : (cs.cert (chainLastQ (pairSegQL p w₁ cneg m r) ps)).outAt p QB ⟨false, kk, kk⟩
      ⟨false, d.c, d.r⟩ = o)
    (hwd : (Q2.hull o.1.2, Q2.hull o.2.2, posBQ p ⟨false, 0, r⟩ o.1, posBQ p ⟨false, 0, r⟩ o.2) =
      (D1, D2, X.1, X.2))
    {Rln Rhn mn Mn : ℤ} {Rld Rhd md Md : ℕ}
    (hwg : winGenB p QB D1 D2 X Rln Rhn Rld Rhd mn Mn md Md = true)
    (hT : chainTimeQ ps = chainTimeAff ss) (hH : cs.hn = d.step.hn ∧ cs.hd = d.step.hd)
    {lo hi lo' hi' : ℝ}
    (hsub : Icc lo hi ⊆ Icc (((zval cneg m : ℤ) : ℝ) / 2 ^ p - (r : ℝ) / 2 ^ p)
      (((zval cneg m : ℤ) : ℝ) / 2 ^ p + (r : ℝ) / 2 ^ p)) (hlohi : lo ≤ hi)
    (hlo' : ∀ (γ' : ℝ → ℝ × ℝ) (A' τ' : ℝ),
      IsIntegralCurveOn γ' (aut ((yzQ.scale κ).conj σ23).field) (Icc 0 A') →
      γ' 0 = ((w₁ : ℝ), lo) → τ' ∈ Icc 0 A' → (γ' τ').1 = w₂ →
      (∀ t ∈ Ico 0 τ', (w₂ : ℝ) < (γ' t).1) → lo' ≤ (γ' τ').2)
    (hhi' : ∀ (γ' : ℝ → ℝ × ℝ) (A' τ' : ℝ),
      IsIntegralCurveOn γ' (aut ((yzQ.scale κ).conj σ23).field) (Icc 0 A') →
      γ' 0 = ((w₁ : ℝ), hi) → τ' ∈ Icc 0 A' → (γ' τ').1 = w₂ →
      (∀ t ∈ Ico 0 τ', (w₂ : ℝ) < (γ' t).1) → (γ' τ').2 ≤ hi')
    (hm : 0 < (mn : ℝ) / md) {v₁ v₂ : ℝ} (hv₁ : v₁ = -(w₁ : ℝ)) (hv₂ : v₂ = -(w₂ : ℝ)) :
    ∃ L : LegMap yuZengSystem.toFun (sec v₁) (sec v₂) (Icc lo hi) (Icc lo' hi')
      (verticalSection 0 '' yzWindow), DDOn L.P ((mn : ℝ) / md) ((Mn : ℝ) / Md) lo hi := by
  subst hv₁ hv₂
  obtain ⟨L, hL, -, -⟩ := legMap_of_certs_G hκ hQ hr hc hx hab
    (legAvoid_of_legWinOK hQ hc hx hwin) hkk hpc hcs ho hwd hwg hT hH (st := fun y => ((w₁ : ℝ), y))
    hlohi (fun y hy => mem_segBoxL hr (hsub hy))
    (fun y₁ hy₁ y₂ hy₂ hlt => by
      obtain ⟨δ, hδ, hXm⟩ := mem_segBoxL (p := p) (w := w₁) (cneg := cneg) (m := m) hr
        (v := (y₁ + y₂) / 2) ⟨by linarith [(hsub hy₁).1, (hsub hy₂).1],
          by linarith [(hsub hy₁).2, (hsub hy₂).2]⟩
      exact ⟨δ, hδ, fun η => pmem_pairSegQL rfl (by linarith) hXm⟩)
    (fun y₁ hy₁ y₂ hy₂ => by linarith [(hsub hy₁).1, (hsub hy₂).2]) hlo' hhi' hm
    (fun s => by show σ23.inv.app ((w₁ : ℝ), s) = _; rw [σ23_inv_app])
    (fun s => by rw [σ23_inv_app])
  exact ⟨L, hL⟩

end H16Num
