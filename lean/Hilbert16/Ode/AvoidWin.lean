/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.CrossLevel
import Hilbert16.Ode.QFConj

/-!
# Avoiding the window `W = {0} × (0, 1)` in original coordinates (milestone M6, cycle 4)

A leg of cycle 4 is integrated in coordinates `u = σ z`. The `avoidB` test built into
`checkChainAff` is about `{u₁ = 0, u₂ > 0}` in those coordinates, which is **not** the window. Here
the real window is checked in the original coordinates, box by box: every a-priori box `E` of the
leg (they enclose the whole arc, `checkChainAff_sound_E`, `ACrossL.check_sound_E`) is mapped back
by `σ⁻¹` (exactly: only signs and a swap) and must miss `{0} × (0, 1)`, i.e. have `x > 0`, `x < 0`,
`y ≥ 1` or `y ≤ 0`.

This is enough for legs 2–8. Legs 1 and 9 start or end **on** the window (the `avoid` field of a
`LocalPoincareMap` only asks for `t ∈ (0, τ)`); they need the treatment of cycles 1–3 (`OffW`, and
`x > 0` on `[0, τ')` of the crossing step) and are not covered by `legWinOK`.

## Main results (no `sorry`)

* `SPerm.appB` (a signed permutation on a box of balls) and `mem2_appB`.
* `winMissB`, `winMissB_sound`: a box whose image misses the window.
* `legWinOK`, `legWinOK_sound`: all boxes of a list.
-/

open Set

namespace H16Num

/-- A signed permutation applied to a box of balls (exact). -/
def SPerm.appB (σ : SPerm) (X : B × B) : B × B :=
  cond σ.swap (sgnA B.neg σ.n₁ X.2, sgnA B.neg σ.n₂ X.1) (sgnA B.neg σ.n₁ X.1, sgnA B.neg σ.n₂ X.2)

theorem mem2_appB {p : ℕ} {X : B × B} {z : ℝ × ℝ} (h : Mem2 p X z) (σ : SPerm) :
    Mem2 p (σ.appB X) (σ.app z) := by
  have e : ∀ (n : Bool) (x : ℝ), sg n * x = sgnA Neg.neg n x := fun n x => (sgnA_neg n x).symm
  rcases σ with ⟨_ | _, n₁, n₂⟩ <;>
    simp only [SPerm.appB, SPerm.app, Bool.cond_true, Bool.cond_false, Bool.false_eq_true,
      ↓reduceIte, e]
  · exact ⟨B.mem_sgnA n₁ h.1, B.mem_sgnA n₂ h.2⟩
  · exact ⟨B.mem_sgnA n₁ h.2, B.mem_sgnA n₂ h.1⟩

/-- The box `σ⁻¹ E` (original coordinates) misses `{0} × (0, 1)`. -/
def winMissB (p : ℕ) (σ : SPerm) (E : B × B) : Bool :=
  let Z := σ.inv.appB E
  Z.1.posB || Z.1.negB || Z.2.geRatB p 1 1 || Z.2.leRatB p 0 1

theorem winMissB_sound {p : ℕ} {σ : SPerm} {E : B × B} (h : winMissB p σ E = true)
    {u : ℝ × ℝ} (hu : Mem2 p E u) : σ.inv.app u ∉ verticalSection 0 '' yzWindow := by
  rintro ⟨y, hy, hyu⟩
  have hZ := mem2_appB hu σ.inv
  rw [← hyu] at hZ
  simp only [verticalSection] at hZ
  simp only [winMissB, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact absurd (B.pos_of_posB p h hZ.1) (lt_irrefl 0)
  · exact absurd (B.neg_of_negB p h hZ.1) (lt_irrefl 0)
  · have := B.ge_of_geRatB p h hZ.2
    norm_num at this
    exact absurd hy.2 (not_lt.mpr this)
  · have := B.le_of_leRatB p h hZ.2
    norm_num at this
    exact absurd hy.1 (not_lt.mpr this)

/-- Every box of the list misses the window (in original coordinates). -/
def legWinOK (p : ℕ) (σ : SPerm) (es : List (B × B)) : Bool := es.all (winMissB p σ)

theorem legWinOK_sound {p : ℕ} {σ : SPerm} {es : List (B × B)} (h : legWinOK p σ es = true) :
    ∀ e ∈ es, ∀ u, Mem2 p e u → σ.inv.app u ∉ verticalSection 0 '' yzWindow := by
  intro e he u hu
  simp only [legWinOK, List.all_eq_true] at h
  exact winMissB_sound (h e he) hu

end H16Num
