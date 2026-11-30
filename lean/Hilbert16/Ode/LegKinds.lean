/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.LegCert

/-!
# Leg maps from the certificates, by start kind (cycle 4, closure item 2)

`legMap_of_certs_G` takes the start of a leg as a family of start points `st` with membership
hypotheses. The two start kinds of `notes/c4_formats.md` §2 provide them:

* kind A, `legMap_A`: start box `segBoxL p w₁ cneg m r`, pair start `pairSegQL`, start points
  `st y = (w₁, y)` (parameter `s = u₂`);
* kind B, `legMap_B`: start box `segBoxL2 p w₁ cneg m r`, pair start `pairSegQL2`, start points
  `st y = (−y, w₁)` (parameter `s = −u₁`).

Both are for any signed permutation `σ` and any window-avoidance proof (`LegAvoid`), and keep the
four conclusions of `legMap_of_certs_G` (leg map, divided differences, `τ` lower bound, arc in the
run's boxes in original coordinates). The only start hypothesis is that `[lo, hi]` lies in the
parameter segment of the start box.
-/

open Set

namespace H16Num

/-- **Kind A** (start on `u₁ = w₁`, parameter `u₂`). -/
theorem legMap_A {p : ℕ} {QB : QF B} {κ : ℝ} (hκ : 0 < κ) {σ : SPerm}
    (hQ : QF.Encl p QB ((yzQ.scale κ).conj σ))
    {w₁ w₂ : ℤ} {cneg : Bool} {m r kk : ℕ} {ss : List AStepData} {d : ACross} (hr : 0 < r)
    (hc : checkChainAff p QB (segBoxL p w₁ cneg m r) ss = true)
    (hx : ACrossL.check p QB w₂ (chainLastAff (segBoxL p w₁ cneg m r) ss) d = true)
    (hab : aboveLevelB p w₂ ss = true)
    (hav : LegAvoid p ((yzQ.scale κ).conj σ) σ w₂ (segBoxL p w₁ cneg m r) ss d)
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
      IsIntegralCurveOn γ' (aut ((yzQ.scale κ).conj σ).field) (Icc 0 A') →
      γ' 0 = ((w₁ : ℝ), lo) → τ' ∈ Icc 0 A' → (γ' τ').1 = w₂ →
      (∀ t ∈ Ico 0 τ', (w₂ : ℝ) < (γ' t).1) → lo' ≤ (γ' τ').2)
    (hhi' : ∀ (γ' : ℝ → ℝ × ℝ) (A' τ' : ℝ),
      IsIntegralCurveOn γ' (aut ((yzQ.scale κ).conj σ).field) (Icc 0 A') →
      γ' 0 = ((w₁ : ℝ), hi) → τ' ∈ Icc 0 A' → (γ' τ').1 = w₂ →
      (∀ t ∈ Ico 0 τ', (w₂ : ℝ) < (γ' t).1) → (γ' τ').2 ≤ hi')
    (hm : 0 < (mn : ℝ) / md) {S₁ S₂ : ℝ → ℝ × ℝ}
    (hS₁ : ∀ s, σ.inv.app ((w₁ : ℝ), s) = S₁ s) (hS₂ : ∀ s, σ.inv.app ((w₂ : ℝ), s) = S₂ s) :
    ∃ L : LegMap yuZengSystem.toFun S₁ S₂ (Icc lo hi) (Icc lo' hi')
      (verticalSection 0 '' yzWindow),
      DDOn L.P ((mn : ℝ) / md) ((Mn : ℝ) / Md) lo hi ∧
      (∀ y ∈ Icc lo hi, (chainTimeAff ss + d.t1 p) / κ ≤ L.τ y) ∧
      (∀ y ∈ Icc lo hi, ∀ t ∈ Icc 0 (L.τ y),
        ∃ e ∈ (tubeBoxes ss d).map σ.inv.appB, Mem2 p e (L.orbit y t)) :=
  legMap_of_certs_G hκ hQ hr hc hx hab hav hkk hpc hcs ho hwd hwg hT hH
    (st := fun y => ((w₁ : ℝ), y)) hlohi (fun y hy => mem_segBoxL hr (hsub hy))
    (fun y₁ hy₁ y₂ hy₂ hlt => by
      obtain ⟨δ, hδ, hXm⟩ := mem_segBoxL (p := p) (w := w₁) (cneg := cneg) (m := m) hr
        (v := (y₁ + y₂) / 2) ⟨by linarith [(hsub hy₁).1, (hsub hy₂).1],
          by linarith [(hsub hy₁).2, (hsub hy₂).2]⟩
      exact ⟨δ, hδ, fun η => pmem_pairSegQL rfl (by linarith) hXm⟩)
    (fun y₁ hy₁ y₂ hy₂ => by linarith [(hsub hy₁).1, (hsub hy₂).2]) hlo' hhi' hm hS₁ hS₂

/-- **Kind B** (start on `u₂ = w₁`, parameter `−u₁`). -/
theorem legMap_B {p : ℕ} {QB : QF B} {κ : ℝ} (hκ : 0 < κ) {σ : SPerm}
    (hQ : QF.Encl p QB ((yzQ.scale κ).conj σ))
    {w₁ w₂ : ℤ} {cneg : Bool} {m r kk : ℕ} {ss : List AStepData} {d : ACross} (hr : 0 < r)
    (hc : checkChainAff p QB (segBoxL2 p w₁ cneg m r) ss = true)
    (hx : ACrossL.check p QB w₂ (chainLastAff (segBoxL2 p w₁ cneg m r) ss) d = true)
    (hab : aboveLevelB p w₂ ss = true)
    (hav : LegAvoid p ((yzQ.scale κ).conj σ) σ w₂ (segBoxL2 p w₁ cneg m r) ss d)
    (hkk : r * r ≤ 2 * kk * 2 ^ p) {ps : List PStepDataQ} {cs : PStepDataQ}
    (hpc : checkChainQ p QB ⟨false, kk, kk⟩ ⟨false, 0, r⟩ (pairSegQL2 p w₁ cneg m r) ps = true)
    (hcs : (cs.cert (chainLastQ (pairSegQL2 p w₁ cneg m r) ps)).check p QB ⟨false, kk, kk⟩
      ⟨false, 0, r⟩ = true)
    {o : KQ2} {D1 D2 : B} {X : B × B}
    (ho : (cs.cert (chainLastQ (pairSegQL2 p w₁ cneg m r) ps)).outAt p QB ⟨false, kk, kk⟩
      ⟨false, d.c, d.r⟩ = o)
    (hwd : (Q2.hull o.1.2, Q2.hull o.2.2, posBQ p ⟨false, 0, r⟩ o.1, posBQ p ⟨false, 0, r⟩ o.2) =
      (D1, D2, X.1, X.2))
    {Rln Rhn mn Mn : ℤ} {Rld Rhd md Md : ℕ}
    (hwg : winGenB p QB D1 D2 X Rln Rhn Rld Rhd mn Mn md Md = true)
    (hT : chainTimeQ ps = chainTimeAff ss) (hH : cs.hn = d.step.hn ∧ cs.hd = d.step.hd)
    {lo hi lo' hi' : ℝ}
    (hsub : Icc lo hi ⊆ Icc (-(((zval cneg m : ℤ) : ℝ) / 2 ^ p) - (r : ℝ) / 2 ^ p)
      (-(((zval cneg m : ℤ) : ℝ) / 2 ^ p) + (r : ℝ) / 2 ^ p)) (hlohi : lo ≤ hi)
    (hlo' : ∀ (γ' : ℝ → ℝ × ℝ) (A' τ' : ℝ),
      IsIntegralCurveOn γ' (aut ((yzQ.scale κ).conj σ).field) (Icc 0 A') →
      γ' 0 = (-lo, (w₁ : ℝ)) → τ' ∈ Icc 0 A' → (γ' τ').1 = w₂ →
      (∀ t ∈ Ico 0 τ', (w₂ : ℝ) < (γ' t).1) → lo' ≤ (γ' τ').2)
    (hhi' : ∀ (γ' : ℝ → ℝ × ℝ) (A' τ' : ℝ),
      IsIntegralCurveOn γ' (aut ((yzQ.scale κ).conj σ).field) (Icc 0 A') →
      γ' 0 = (-hi, (w₁ : ℝ)) → τ' ∈ Icc 0 A' → (γ' τ').1 = w₂ →
      (∀ t ∈ Ico 0 τ', (w₂ : ℝ) < (γ' t).1) → (γ' τ').2 ≤ hi')
    (hm : 0 < (mn : ℝ) / md) {S₁ S₂ : ℝ → ℝ × ℝ}
    (hS₁ : ∀ s, σ.inv.app (-s, (w₁ : ℝ)) = S₁ s) (hS₂ : ∀ s, σ.inv.app ((w₂ : ℝ), s) = S₂ s) :
    ∃ L : LegMap yuZengSystem.toFun S₁ S₂ (Icc lo hi) (Icc lo' hi')
      (verticalSection 0 '' yzWindow),
      DDOn L.P ((mn : ℝ) / md) ((Mn : ℝ) / Md) lo hi ∧
      (∀ y ∈ Icc lo hi, (chainTimeAff ss + d.t1 p) / κ ≤ L.τ y) ∧
      (∀ y ∈ Icc lo hi, ∀ t ∈ Icc 0 (L.τ y),
        ∃ e ∈ (tubeBoxes ss d).map σ.inv.appB, Mem2 p e (L.orbit y t)) :=
  legMap_of_certs_G hκ hQ hr hc hx hab hav hkk hpc hcs ho hwd hwg hT hH
    (st := fun y => (-y, (w₁ : ℝ))) hlohi (fun y hy => mem_segBoxL2 hr (hsub hy))
    (fun y₁ hy₁ y₂ hy₂ hlt => by
      obtain ⟨δ, hδ, hXm⟩ := mem_segBoxL2 (p := p) (w := w₁) (cneg := cneg) (m := m) hr
        (y := (y₁ + y₂) / 2) ⟨by linarith [(hsub hy₁).1, (hsub hy₂).1],
          by linarith [(hsub hy₁).2, (hsub hy₂).2]⟩
      exact ⟨δ, hδ, fun η => pmem_pairSegQL2 rfl (by linarith) hXm⟩)
    (fun y₁ hy₁ y₂ hy₂ => by linarith [(hsub hy₁).1, (hsub hy₂).2]) hlo' hhi' hm hS₁ hS₂

end H16Num
