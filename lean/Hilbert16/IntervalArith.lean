/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Rational interval arithmetic with real soundness

A minimal, kernel-checkable interval arithmetic over `ℚ`. An interval
`I : QI` is a pair of rational endpoints; a real number `x` *belongs* to
`I` when `I.lo ≤ x ≤ I.hi` (after casting). Every operation comes with a
soundness lemma: if the inputs belong to the input intervals, the real
result belongs to the output interval.

The operations are computable on `ℚ`, so concrete inequalities about the
output endpoints can be closed by `decide` or `norm_num`, with no
floating point and no `native_decide`. This is the arithmetic layer of a
Lean-checked interval integrator.
-/

set_option linter.unusedSimpArgs false

/-- A closed interval with rational endpoints. -/
structure QI where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

namespace QI

/-- Real membership in a rational interval. -/
def Mem (x : ℝ) (I : QI) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

/-- The degenerate interval `[q, q]`. -/
def pt (q : ℚ) : QI := ⟨q, q⟩

instance : Add QI := ⟨fun I J => ⟨I.lo + J.lo, I.hi + J.hi⟩⟩
instance : Neg QI := ⟨fun I => ⟨-I.hi, -I.lo⟩⟩
instance : Sub QI := ⟨fun I J => ⟨I.lo - J.hi, I.hi - J.lo⟩⟩
instance : Mul QI :=
  ⟨fun I J =>
    ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)),
     max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))⟩⟩

@[simp] lemma add_lo (I J : QI) : (I + J).lo = I.lo + J.lo := rfl
@[simp] lemma add_hi (I J : QI) : (I + J).hi = I.hi + J.hi := rfl
@[simp] lemma sub_lo (I J : QI) : (I - J).lo = I.lo - J.hi := rfl
@[simp] lemma sub_hi (I J : QI) : (I - J).hi = I.hi - J.lo := rfl
@[simp] lemma neg_lo (I : QI) : (-I).lo = -I.hi := rfl
@[simp] lemma neg_hi (I : QI) : (-I).hi = -I.lo := rfl
@[simp] lemma pt_lo (q : ℚ) : (pt q).lo = q := rfl
@[simp] lemma pt_hi (q : ℚ) : (pt q).hi = q := rfl
@[simp] lemma mul_lo (I J : QI) : (I * J).lo =
    min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) := rfl
@[simp] lemma mul_hi (I J : QI) : (I * J).hi =
    max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) := rfl

theorem mem_pt (q : ℚ) : Mem (q : ℝ) (pt q) := ⟨le_rfl, le_rfl⟩

theorem mem_add {x y : ℝ} {I J : QI} (hx : Mem x I) (hy : Mem y J) : Mem (x + y) (I + J) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  refine ⟨?_, ?_⟩ <;>
    simp only [add_lo, add_hi, sub_lo, sub_hi, neg_lo, neg_hi, Rat.cast_add, Rat.cast_sub,
      Rat.cast_neg] <;> linarith

theorem mem_sub {x y : ℝ} {I J : QI} (hx : Mem x I) (hy : Mem y J) : Mem (x - y) (I - J) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  refine ⟨?_, ?_⟩ <;>
    simp only [add_lo, add_hi, sub_lo, sub_hi, neg_lo, neg_hi, Rat.cast_add, Rat.cast_sub,
      Rat.cast_neg] <;> linarith

theorem mem_neg {x : ℝ} {I : QI} (hx : Mem x I) : Mem (-x) (-I) := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨?_, ?_⟩ <;>
    simp only [add_lo, add_hi, sub_lo, sub_hi, neg_lo, neg_hi, Rat.cast_add, Rat.cast_sub,
      Rat.cast_neg] <;> linarith

/-- For `x ∈ [a, b]`, the product `x * y` lies between `a * y` and `b * y`. -/
lemma mul_between {a b x y : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  rcases le_total 0 y with hy | hy
  · have : a * y ≤ x * y := mul_le_mul_of_nonneg_right h1 hy
    have : x * y ≤ b * y := mul_le_mul_of_nonneg_right h2 hy
    exact ⟨(min_le_left _ _).trans (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
  · have : x * y ≤ a * y := mul_le_mul_of_nonpos_right h1 hy
    have : b * y ≤ x * y := mul_le_mul_of_nonpos_right h2 hy
    exact ⟨(min_le_right _ _).trans (by linarith), le_trans (by linarith) (le_max_left _ _)⟩

theorem mem_mul {x y : ℝ} {I J : QI} (hx : Mem x I) (hy : Mem y J) : Mem (x * y) (I * J) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  have hxy := mul_between (y := y) h1 h2
  -- `a * y` and `b * y` are in turn between the corner products
  have ha := mul_between (y := (I.lo : ℝ)) h3 h4
  have hb := mul_between (y := (I.hi : ℝ)) h3 h4
  rw [mul_comm y, mul_comm (J.lo : ℝ), mul_comm (J.hi : ℝ)] at ha
  rw [mul_comm y (I.hi : ℝ), mul_comm (J.lo : ℝ) (I.hi : ℝ), mul_comm (J.hi : ℝ) (I.hi : ℝ)] at hb
  have hlo : ((I * J).lo : ℝ) = min (min ((I.lo : ℝ) * J.lo) ((I.lo : ℝ) * J.hi))
      (min ((I.hi : ℝ) * J.lo) ((I.hi : ℝ) * J.hi)) := by
    show ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℚ) : ℝ) = _
    push_cast; rfl
  have hhi : ((I * J).hi : ℝ) = max (max ((I.lo : ℝ) * J.lo) ((I.lo : ℝ) * J.hi))
      (max ((I.hi : ℝ) * J.lo) ((I.hi : ℝ) * J.hi)) := by
    show ((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℚ) : ℝ) = _
    push_cast; rfl
  refine ⟨?_, ?_⟩
  · rw [hlo]
    refine le_trans ?_ hxy.1
    refine le_min ?_ ?_
    · exact (min_le_left _ _).trans ha.1
    · exact (min_le_right _ _).trans hb.1
  · rw [hhi]
    refine hxy.2.trans ?_
    refine max_le ?_ ?_
    · exact ha.2.trans (le_max_left _ _)
    · exact hb.2.trans (le_max_right _ _)

end QI
