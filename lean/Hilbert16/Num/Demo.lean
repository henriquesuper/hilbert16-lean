/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Num.BallExpr
import Hilbert16.ShiFamily

/-!
# M1 demonstrations: kernel-checked real inequalities by reflection

Every theorem here is a statement about **all** real points of a box. It is
proved by one `decide +kernel` call on a `Bool` checker plus the
once-and-for-all soundness theorem. No `native_decide` is used, and no axioms
beyond the standard three appear.
-/

namespace H16Num

open IExpr

/-- Working precision: 128 fractional bits. -/
abbrev prec : ℕ := 128

/-! ### The Yu–Zeng field -/

/-- `ẋ = λx − y − 10x² + (5+δ)xy + y²` with `λ = −1/50000000`, `5+δ = 49/10`. -/
def yzFx : IExpr :=
  add (add (sub (sub (mul (rat (-1) 50000000) (var 0)) (var 1))
    (mul (int 10) (mul (var 0) (var 0)))) (mul (rat 49 10) (mul (var 0) (var 1))))
    (mul (var 1) (var 1))

/-- `ẏ = x + x² + (−25 + 8ε − 9δ)xy`, with `−25 + 8ε − 9δ = −6027/250`. -/
def yzFy : IExpr :=
  add (add (var 0) (mul (var 0) (var 0))) (mul (rat (-6027) 250) (mul (var 0) (var 1)))

theorem yzFx_eval (x y : ℝ) : yzFx.evalR [x, y] = (yuZengSystem.toFun (x, y)).1 := by
  simp only [yuZengSystem, shiFamily_toFun, yzFx, evalR, yzδ, yzLam, List.getD_cons_zero,
    List.getD_cons_succ]
  push_cast; ring

theorem yzFy_eval (x y : ℝ) : yzFy.evalR [x, y] = (yuZengSystem.toFun (x, y)).2 := by
  simp only [yuZengSystem, shiFamily_toFun, yzFy, evalR, yzδ, yzε, List.getD_cons_zero,
    List.getD_cons_succ]
  push_cast; ring

/-- The box of `yuZeng_box_341`: `x ∈ [−1/1000, 1/10⁹]`, `y ∈ [3/1000, 4/1000]`. -/
def box341 : List FI :=
  [FI.ofRatBox prec (-1) 1000 1 1000000000, FI.ofRatBox prec 3 1000 4 1000]

theorem inBox341 {x y : ℝ} (hx1 : -1 / 1000 ≤ x) (hx2 : x ≤ 1 / 1000000000)
    (hy1 : 3 / 1000 ≤ y) (hy2 : y ≤ 4 / 1000) : InBoxes prec box341 [x, y] := by
  refine .cons (FI.mem_ofRatBox ?_ ?_) (.cons (FI.mem_ofRatBox ?_ ?_) .nil) <;>
    push_cast <;> linarith

/-- **Kernel-checked.** On the whole box, `ẋ < 0`. -/
theorem yuZeng_fx_neg_on_box341 {x y : ℝ} (hx1 : -1 / 1000 ≤ x) (hx2 : x ≤ 1 / 1000000000)
    (hy1 : 3 / 1000 ≤ y) (hy2 : y ≤ 4 / 1000) : (yuZengSystem.toFun (x, y)).1 < 0 := by
  rw [← yzFx_eval]
  exact checkNeg_sound (by decide +kernel) (inBox341 hx1 hx2 hy1 hy2)

/-- **Kernel-checked.** On the whole box, `−0.0041 ≤ ẋ ≤ −0.0029` and
`−0.0011 ≤ ẏ ≤ 0.0001`. -/
theorem yuZeng_field_bounds_box341 {x y : ℝ} (hx1 : -1 / 1000 ≤ x) (hx2 : x ≤ 1 / 1000000000)
    (hy1 : 3 / 1000 ≤ y) (hy2 : y ≤ 4 / 1000) :
    -41 / 10000 ≤ (yuZengSystem.toFun (x, y)).1 ∧ (yuZengSystem.toFun (x, y)).1 ≤ -29 / 10000 ∧
    -11 / 10000 ≤ (yuZengSystem.toFun (x, y)).2 ∧ (yuZengSystem.toFun (x, y)).2 ≤ 1 / 10000 := by
  have hb := inBox341 hx1 hx2 hy1 hy2
  rw [← yzFx_eval, ← yzFy_eval]
  have h1 := checkGeRat_sound (n := -41) (d := 10000) (by decide +kernel) hb (e := yzFx)
  have h2 := checkLeRat_sound (n := -29) (d := 10000) (by decide +kernel) hb (e := yzFx)
  have h3 := checkGeRat_sound (n := -11) (d := 10000) (by decide +kernel) hb (e := yzFy)
  have h4 := checkLeRat_sound (n := 1) (d := 10000) (by decide +kernel) hb (e := yzFy)
  push_cast at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-! ### A degree-16 polynomial: the order-16 Taylor polynomial of `exp` -/

/-- Coefficients `1/k!`, `k = 0..16`. -/
def expCoeffs : List IExpr := (List.range 17).map fun k => rat 1 k.factorial

/-- `∑_{k ≤ 16} t^k / k!` in Horner form. -/
def expPoly16 : IExpr := horner (var 0) expCoeffs

theorem expPoly16_eval (t : ℝ) :
    expPoly16.evalR [t] = ∑ k ∈ Finset.range 17, t ^ k / (k.factorial : ℝ) := by
  rw [expPoly16, evalR_horner]
  simp only [expCoeffs, List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < 17 := Finset.mem_range.mp hk
  rw [List.getD_eq_getElem _ _ (by simpa using hk')]
  simp [evalR, div_eq_mul_inv, mul_comm]

/-- **Kernel-checked.** For every `t ∈ [0, 1/20]`,
`1 ≤ ∑_{k ≤ 16} t^k/k! ≤ 1.0512711` (`e^{1/20} = 1.05127109…`). -/
theorem expPoly16_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 20) :
    1 ≤ ∑ k ∈ Finset.range 17, t ^ k / (k.factorial : ℝ) ∧
      ∑ k ∈ Finset.range 17, t ^ k / (k.factorial : ℝ) ≤ 10512711 / 10000000 := by
  have hb : InBoxes prec [FI.ofRatBox prec 0 1 1 20] [t] :=
    .cons (FI.mem_ofRatBox (by simpa using h0) (by push_cast; linarith)) .nil
  rw [← expPoly16_eval]
  have hlo := checkGeRat_sound (n := 1) (d := 1) (by decide +kernel) hb (e := expPoly16)
  have hhi := checkLeRat_sound (n := 10512711) (d := 10000000) (by decide +kernel) hb
    (e := expPoly16)
  push_cast at hlo hhi
  exact ⟨by simpa using hlo, hhi⟩

/-! ### The same statements through the fast ball layer -/

/-- `box341` converted to balls. -/
def box341B : List B := box341.map B.ofFI

/-- **Kernel-checked (ball layer).** Same bounds as `yuZeng_field_bounds_box341`. -/
theorem yuZeng_field_bounds_box341_ball {x y : ℝ} (hx1 : -1 / 1000 ≤ x)
    (hx2 : x ≤ 1 / 1000000000) (hy1 : 3 / 1000 ≤ y) (hy2 : y ≤ 4 / 1000) :
    (yuZengSystem.toFun (x, y)).1 < 0 ∧
    -41 / 10000 ≤ (yuZengSystem.toFun (x, y)).1 ∧ (yuZengSystem.toFun (x, y)).1 ≤ -29 / 10000 ∧
    -11 / 10000 ≤ (yuZengSystem.toFun (x, y)).2 ∧ (yuZengSystem.toFun (x, y)).2 ≤ 1 / 10000 := by
  have hb : InBoxesB prec box341B [x, y] := inBoxesB_ofFI (inBox341 hx1 hx2 hy1 hy2)
  rw [← yzFx_eval, ← yzFy_eval]
  have h0 := checkNegB_sound (by decide +kernel) hb (e := yzFx)
  have h1 := checkGeRatB_sound (n := -41) (d := 10000) (by decide +kernel) hb (e := yzFx)
  have h2 := checkLeRatB_sound (n := -29) (d := 10000) (by decide +kernel) hb (e := yzFx)
  have h3 := checkGeRatB_sound (n := -11) (d := 10000) (by decide +kernel) hb (e := yzFy)
  have h4 := checkLeRatB_sound (n := 1) (d := 10000) (by decide +kernel) hb (e := yzFy)
  push_cast at h1 h2 h3 h4
  exact ⟨h0, h1, h2, h3, h4⟩

/-- **Kernel-checked (ball layer).** Upper bound as in `expPoly16_bounds`; the
lower bound is only `0.99`: on a wide input ball, midpoint–radius arithmetic
bounds `P(t) ≥ P(c) − (P(c + r) − P(c))`, which loses the exact lower
endpoint of a monotone function (the classical dependency effect). Fixed in
practice by narrow boxes, or by monotonicity/derivative checks. -/
theorem expPoly16_bounds_ball {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 20) :
    99 / 100 ≤ ∑ k ∈ Finset.range 17, t ^ k / (k.factorial : ℝ) ∧
      ∑ k ∈ Finset.range 17, t ^ k / (k.factorial : ℝ) ≤ 10512711 / 10000000 := by
  have hb : InBoxesB prec ([FI.ofRatBox prec 0 1 1 20].map B.ofFI) [t] :=
    inBoxesB_ofFI (.cons (FI.mem_ofRatBox (by simpa using h0) (by push_cast; linarith)) .nil)
  rw [← expPoly16_eval]
  have hlo := checkGeRatB_sound (n := 99) (d := 100) (by decide +kernel) hb (e := expPoly16)
  have hhi := checkLeRatB_sound (n := 10512711) (d := 10000000) (by decide +kernel) hb
    (e := expPoly16)
  push_cast at hlo hhi
  exact ⟨hlo, hhi⟩

end H16Num
