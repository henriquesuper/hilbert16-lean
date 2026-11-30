/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.AvoidWin

/-!
# Avoiding the window at the start of the cycle (milestone M6, cycle 4, leg 1)

Leg 1 of cycle 4 starts **on** the window `W = {0} × (0, 1)`: its first a-priori boxes contain
points of `W`, so the box test `winMissB` fails there. As in cycles 1–3, the way out is the
"x decreasing" clause of `StepCert.avoidB`: if `x ≤ 0` at the start of a step and `ẋ < 0` on its
box, then `x < 0` on `(0, h]`, so `OffW` holds and the orbit is not in `W` (`offW_not_mem`).

The leg is integrated in coordinates `u = σ z`, so the step is first taken back to the original
coordinates (`σ⁻¹` on its balls, exact) and the clause is evaluated there, with the field in
original coordinates `Q₀` (for cycle 4: `yzQ.scale κ`, ball coefficients `yzQBs`).

* `endAvoidB p QB₀ σ c`: `winMissB` on the box, or `avoidB` of the step in original coordinates.
* `chainWinOK p QB₀ σ X₀ ss`: `endAvoidB` on every step of the chain (recursively, so each step's
  input `X₀` is known).
* `chainWinOK_sound`: along a certified chain, `σ⁻¹ (γ t) ∉ W` for every `t ∈ (0, T]`.
-/

open Set

namespace H16Num

/-- A step certificate (ball data) taken back to original coordinates by `σ⁻¹`. -/
def StepCert.unconj (σ : SPerm) (c : StepCert) : StepCert :=
  ⟨c.N, c.hn, c.hd, c.A, σ.inv.appB c.X₀, σ.inv.appB c.E, σ.inv.appB c.X₁⟩

/-- The step misses `W` box-wise, or satisfies `avoidB` in original coordinates. -/
def endAvoidB (p : ℕ) (QB₀ : QF B) (σ : SPerm) (c : StepCert) : Bool :=
  winMissB p σ c.E || (c.unconj σ).avoidB p QB₀

/-- `endAvoidB` on every step of an affine chain. -/
def chainWinOK (p : ℕ) (QB₀ : QF B) (σ : SPerm) : AF2 → List AStepData → Bool
  | _, [] => true
  | X₀, s :: ss => endAvoidB p QB₀ σ (s.cert X₀).ball && chainWinOK p QB₀ σ s.X₁ ss

theorem yzWindow_subset_Ioi : yzWindow ⊆ Ioi 0 := fun _ h => h.1

/-- **Soundness of `chainWinOK`.** Along a certified chain in the coordinates `u = σ z` (field
`Q₀.conj σ`), the orbit read in original coordinates avoids `W` on `(0, T]`. -/
theorem chainWinOK_sound {p : ℕ} {QB₀ : QF B} {Q₀ : QF ℝ} (hQ₀ : QF.Encl p QB₀ Q₀) {σ : SPerm}
    {QB : QF B} (hQ : QF.Encl p QB (Q₀.conj σ)) {δ : ℝ} (hδ : |δ| ≤ 1) :
    ∀ (ss : List AStepData) (X₀ : AF2), checkChainAff p QB X₀ ss = true →
    chainWinOK p QB₀ σ X₀ ss = true →
    ∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (aut (Q₀.conj σ).field) (Icc 0 (chainTimeAff ss)) →
      AF.Mem2 p δ X₀ (γ 0) →
      ∀ t ∈ Ioc 0 (chainTimeAff ss), σ.inv.app (γ t) ∉ verticalSection 0 '' yzWindow
  | [], _, _, _ => by
    intro γ _ _ t ht
    simp only [chainTimeAff, List.map_nil, chainTime, mem_Ioc] at ht
    linarith [ht.1, ht.2]
  | s :: ss, X₀, hc, hw => by
    intro γ hγ h0 t ht
    simp only [checkChainAff, Bool.and_eq_true] at hc
    obtain ⟨⟨hstep, -⟩, hrest⟩ := hc
    simp only [chainWinOK, Bool.and_eq_true] at hw
    obtain ⟨hend, hwrest⟩ := hw
    obtain ⟨-, all₁⟩ := AStep.check_sound hQ hstep hδ
    have hcs : (s.cert X₀).ball.h = s.toSD.h := rfl
    have hh : 0 ≤ s.toSD.h := by unfold StepData.h; positivity
    have hT : 0 ≤ chainTimeAff ss := chainTime_nonneg _
    rw [hcs] at all₁
    rw [chainTimeAff_cons] at hγ ht
    have hγ₁ : IsIntegralCurveOn γ (aut (Q₀.conj σ).field) (Icc 0 s.toSD.h) :=
      hγ.mono (Icc_subset_Icc le_rfl (by linarith))
    obtain ⟨inE, hend₁⟩ := all₁ γ hγ₁ h0
    by_cases hts : t ≤ s.toSD.h
    · simp only [endAvoidB, Bool.or_eq_true] at hend
      rcases hend with hm | hav
      · exact winMissB_sound hm (inE t ⟨ht.1.le, hts⟩)
      · -- the step in original coordinates
        set c := (s.cert X₀).ball with hcdef
        have hγo : IsIntegralCurveOn (fun t => σ.inv.app (γ t)) (aut Q₀.field)
            (Icc 0 (c.unconj σ).h) := IsIntegralCurveOn.of_conj hγ₁
        have h0o : Mem2 p (c.unconj σ).X₀ (σ.inv.app (γ 0)) :=
          mem2_appB (AF.mem_hull2 hδ h0) σ.inv
        have hEo : ∀ t ∈ Icc 0 (c.unconj σ).h, Mem2 p (c.unconj σ).E (σ.inv.app (γ t)) :=
          fun t ht => mem2_appB (inE t ht) σ.inv
        have hendo : Mem2 p (c.unconj σ).X₁ (σ.inv.app (γ (c.unconj σ).h)) :=
          mem2_appB (AF.mem_hull2 hδ hend₁) σ.inv
        have := StepCert.avoid_of hQ₀ hav hγo h0o hEo hendo t ⟨ht.1, hts⟩
        exact offW_not_mem this yzWindow_subset_Ioi
    · have := chainWinOK_sound hQ₀ hQ hδ ss s.X₁ hrest hwrest _ (IsIntegralCurveOn.shift hh hγ)
        (by simpa using (show AF.Mem2 p δ s.X₁ _ from hend₁))
        (t - s.toSD.h) ⟨by linarith [not_le.mp hts], by linarith [ht.2]⟩
      simpa using this

end H16Num
