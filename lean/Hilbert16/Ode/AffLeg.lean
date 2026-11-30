/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.AvoidWin
import Hilbert16.Ode.SegLine

/-!
# C0 leg theorem between two level lines (milestone M6, cycle 4)

A leg of cycle 4, in its coordinates `u`, starts on the level line `u₁ = w₁` and ends at the first
crossing of the level `u₁ = w₂ < w₁`. This file is the leg analogue of `yz_seg_return_E`
(`AffTube`): a certified affine chain from `segBoxL` plus a level crossing (`ACrossL`) give, for
every start point of the segment, a solution, its crossing time and value, and the boxes of the
whole arc.

**First hit.** The crossing certificate only says `u₁ > w₂` on the crossing step before the
crossing. `aboveLevelB` adds `u₁ > w₂` on every a-priori box of the chain, so the certified
crossing is the **first** time `u₁ = w₂`. By uniqueness of solutions (`firstHit_unique`), two
certified runs from the same start point (for example the whole-segment run and an endpoint run,
which use different step grids) give the same crossing time and value.

## Main results (no `sorry`)

* `aboveLevelB`, `aboveLevelB_sound`.
* `firstHit_unique`.
* `yz_leg_return_E`.
-/

open Set

namespace H16Num

/-- Every a-priori box of the chain lies strictly above the level `u₁ = w`. -/
def aboveLevelB (p : ℕ) (w : ℤ) (ss : List AStepData) : Bool :=
  ss.all (fun s => (B.sub s.E.1 (B.ofInt p w)).posB)

theorem aboveLevelB_sound {p : ℕ} {w : ℤ} {ss : List AStepData} (h : aboveLevelB p w ss = true) :
    ∀ s ∈ ss, ∀ q, Mem2 p s.E q → (w : ℝ) < q.1 := by
  intro s hs q hq
  simp only [aboveLevelB, List.all_eq_true] at h
  have := B.pos_of_posB p (h s hs) (B.mem_sub p hq.1 (B.mem_ofInt p w))
  linarith

/-- **First hit determines the crossing.** Two solutions from the same point, each staying
above the level `u₁ = w` before its crossing time, cross at the same time and point. -/
theorem firstHit_unique {f : ℝ × ℝ → ℝ × ℝ} (hf : LocallyLipschitz f) {γ γ' : ℝ → ℝ × ℝ}
    {A A' τ τ' w : ℝ} (hγ : IsIntegralCurveOn γ (aut f) (Icc 0 A))
    (hγ' : IsIntegralCurveOn γ' (aut f) (Icc 0 A')) (h0 : γ 0 = γ' 0)
    (hτ : τ ∈ Icc 0 A) (hτ' : τ' ∈ Icc 0 A') (hw : (γ τ).1 = w) (hw' : (γ' τ').1 = w)
    (hab : ∀ t ∈ Ico 0 τ, w < (γ t).1) (hab' : ∀ t ∈ Ico 0 τ', w < (γ' t).1) :
    τ = τ' ∧ γ τ = γ' τ' := by
  have key : ∀ {g g' : ℝ → ℝ × ℝ} {B B' s s' : ℝ},
      IsIntegralCurveOn g (aut f) (Icc 0 B) → IsIntegralCurveOn g' (aut f) (Icc 0 B') →
      g 0 = g' 0 → s ∈ Icc 0 B → s' ∈ Icc 0 B' → s ≤ s' → (g s).1 = w →
      (∀ t ∈ Ico 0 s', w < (g' t).1) → s = s' ∧ g s = g' s := by
    intro g g' B B' s s' hg hg' hg0 hs hs' hle hgw hab'
    have heq : EqOn g g' (Icc 0 s) :=
      IsIntegralCurveOn.eqOn_Icc_of_locallyLipschitz hf
        (hg.mono (Icc_subset_Icc le_rfl hs.2)) (hg'.mono (Icc_subset_Icc le_rfl (hle.trans hs'.2)))
        hg0
    have hgs : g s = g' s := heq ⟨hs.1, le_rfl⟩
    refine ⟨?_, hgs⟩
    by_contra hne
    have := hab' s ⟨hs.1, lt_of_le_of_ne hle hne⟩
    rw [← hgs, hgw] at this
    exact lt_irrefl _ this
  rcases le_total τ τ' with h | h
  · obtain ⟨e, he⟩ := key hγ hγ' h0 hτ hτ' h hw hab'
    subst e; exact ⟨rfl, he⟩
  · obtain ⟨e, he⟩ := key hγ' hγ h0.symm hτ' hτ h hw' hab
    subst e; exact ⟨rfl, he.symm⟩

/-- **C0 leg theorem, any start box.** From a certified chain from the affine box `X₀` and a level
crossing at `u₁ = w₂`, with every chain box above `w₂`: for every start point `q` of `X₀` (noise
`δ`) there is a solution, a first crossing time `τ` of `u₁ = w₂` in the certified window, bounds on
the crossing value, and boxes for the whole arc. -/
theorem yz_leg_return_G {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q)
    {w₂ : ℤ} {X₀ : AF2} {ss : List AStepData} {d : ACross}
    (hc : checkChainAff p QB X₀ ss = true)
    (hx : ACrossL.check p QB w₂ (chainLastAff X₀ ss) d = true)
    (hab : aboveLevelB p w₂ ss = true) {q : ℝ × ℝ} {δ : ℝ} (hδ : |δ| ≤ 1)
    (hX : AF.Mem2 p δ X₀ q) :
      ∃ γ : ℝ → ℝ × ℝ, ∃ τ : ℝ,
        IsIntegralCurveOn γ (aut Q.field) (Icc 0 (chainTimeAff ss + d.step.toSD.h)) ∧
        γ 0 = q ∧
        τ ∈ Ioo (chainTimeAff ss + d.t1 p) (chainTimeAff ss + d.t2 p) ∧
        (γ τ).1 = w₂ ∧ (∀ t ∈ Ico 0 τ, (w₂ : ℝ) < (γ t).1) ∧
        (d.Pln : ℝ) / d.Pld ≤ (γ τ).2 ∧ (γ τ).2 ≤ (d.Phn : ℝ) / d.Phd ∧
        chainTimeAff ss + d.t2 p ≤ chainTimeAff ss + d.step.toSD.h ∧
        ∀ t ∈ Icc 0 τ, ∃ e ∈ tubeBoxes ss d, Mem2 p e (γ t) := by
  obtain ⟨exC, allC⟩ := checkChainAff_sound hQ hδ ss _ hc
  obtain ⟨exX, allX⟩ := ACrossL.check_sound hQ hx hδ
  have hT : 0 ≤ chainTimeAff ss := chainTime_nonneg _
  have hh : 0 ≤ d.step.toSD.h := by unfold StepData.h; positivity
  obtain ⟨γ₁, h0₁, hγ₁⟩ := exC _ hX
  have hend := (allC γ₁ hγ₁ (by rw [h0₁]; exact hX)).1
  obtain ⟨γ₂, h0₂, hγ₂⟩ := exX _ hend
  set γ := fun t => if t ≤ chainTimeAff ss then γ₁ t else γ₂ (t - chainTimeAff ss)
  have hγ : IsIntegralCurveOn γ (aut Q.field) (Icc 0 (chainTimeAff ss + d.step.toSD.h)) :=
    IsIntegralCurveOn.glue hT hh hγ₁ hγ₂ h0₂
  have h0 : γ 0 = q := by simp [γ, hT, h0₁]
  have hγC : IsIntegralCurveOn γ (aut Q.field) (Icc 0 (chainTimeAff ss)) :=
    hγ.mono (Icc_subset_Icc le_rfl (by linarith))
  obtain ⟨hlast, -⟩ := allC γ hγC (by rw [h0]; exact hX)
  obtain ⟨τ', ⟨hτ1, hτ2⟩, hxw, -, hpos, hPlo, hPhi, ht2h⟩ :=
    allX _ (IsIntegralCurveOn.shift hT hγ) (by simpa using hlast)
  have ht1 : 0 ≤ d.t1 p := by unfold ACross.t1; positivity
  refine ⟨γ, chainTimeAff ss + τ', hγ, h0, ⟨by linarith, by linarith⟩, hxw, ?_, hPlo, hPhi,
    by linarith, ?_⟩
  · intro t ht
    by_cases htT : t < chainTimeAff ss
    · obtain ⟨s, hs, hm⟩ :=
        checkChainAff_sound_E hQ hδ ss _ hc γ hγC (by rw [h0]; exact hX) t ⟨ht.1, htT⟩
      exact aboveLevelB_sound hab s hs _ hm
    · have := hpos (t - chainTimeAff ss) ⟨by linarith [not_lt.mp htT], by linarith [ht.2]⟩
      simpa using this
  · intro t ht
    by_cases htT : t < chainTimeAff ss
    · obtain ⟨s, hs, hm⟩ :=
        checkChainAff_sound_E hQ hδ ss _ hc γ hγC (by rw [h0]; exact hX) t ⟨ht.1, htT⟩
      exact ⟨s.E, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨s, hs, rfl⟩)), hm⟩
    · have hm := ACrossL.check_sound_E hQ hx hδ _ (IsIntegralCurveOn.shift hT hγ)
        (by simpa using hlast) (t - chainTimeAff ss)
        ⟨by linarith [not_lt.mp htT], by linarith [ht.2]⟩
      refine ⟨d.step.E, List.mem_append.mpr (Or.inr (List.mem_singleton_self _)), ?_⟩
      simpa using hm

/-- **C0 leg theorem** (start on the level line `u₁ = w₁`, `segBoxL`). -/
theorem yz_leg_return_E {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q)
    {w₁ w₂ : ℤ} {cneg : Bool} {m r : ℕ} {ss : List AStepData} {d : ACross} (hr : 0 < r)
    (hc : checkChainAff p QB (segBoxL p w₁ cneg m r) ss = true)
    (hx : ACrossL.check p QB w₂ (chainLastAff (segBoxL p w₁ cneg m r) ss) d = true)
    (hab : aboveLevelB p w₂ ss = true) :
    ∀ y ∈ Icc (((zval cneg m : ℤ) : ℝ) / 2 ^ p - (r : ℝ) / 2 ^ p)
      (((zval cneg m : ℤ) : ℝ) / 2 ^ p + (r : ℝ) / 2 ^ p),
      ∃ γ : ℝ → ℝ × ℝ, ∃ τ : ℝ,
        IsIntegralCurveOn γ (aut Q.field) (Icc 0 (chainTimeAff ss + d.step.toSD.h)) ∧
        γ 0 = ((w₁ : ℝ), y) ∧
        τ ∈ Ioo (chainTimeAff ss + d.t1 p) (chainTimeAff ss + d.t2 p) ∧
        (γ τ).1 = w₂ ∧ (∀ t ∈ Ico 0 τ, (w₂ : ℝ) < (γ t).1) ∧
        (d.Pln : ℝ) / d.Pld ≤ (γ τ).2 ∧ (γ τ).2 ≤ (d.Phn : ℝ) / d.Phd ∧
        chainTimeAff ss + d.t2 p ≤ chainTimeAff ss + d.step.toSD.h ∧
        ∀ t ∈ Icc 0 τ, ∃ e ∈ tubeBoxes ss d, Mem2 p e (γ t) := by
  intro y hy
  obtain ⟨δ, hδ, hX⟩ := mem_segBoxL (w := w₁) hr hy
  exact yz_leg_return_G hQ hc hx hab hδ hX

end H16Num
