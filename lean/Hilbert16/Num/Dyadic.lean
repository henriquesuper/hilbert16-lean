/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Int.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fixed-precision dyadic intervals for kernel evaluation (milestone M1)

An interval `I : FI` is a pair of integer mantissas `lo ≤ hi` (not enforced).
At precision `p` it denotes the real interval `[lo / 2^p, hi / 2^p]`.

**Design for the kernel.**
* Only `Int` `+ - *`, comparisons, and `>>>` (which reduces to the
  GMP-accelerated `Nat.shiftRight`) and `/` by a natural number (reducing to
  `Nat.div`) are used.
* Every function is non-recursive, or structurally recursive on `ℕ`.
* Outward rounding: products are rounded down with `m >>> p` (floor
  division by `2^p`) for the lower end, and up with `-((-m) >>> p)` for the
  upper end.

**Soundness.** `FI.Mem p I x` means `lo/2^p ≤ x ≤ hi/2^p`. Every operation
has a membership-preserving lemma `mem_*`.
-/

namespace H16Num

/-- A dyadic interval: integer mantissas of the endpoints. -/
structure FI where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

/-- Real value of a mantissa at precision `p`. -/
noncomputable def val (p : ℕ) (m : ℤ) : ℝ := (m : ℝ) / 2 ^ p

/-- Real membership. -/
def FI.Mem (p : ℕ) (I : FI) (x : ℝ) : Prop := val p I.lo ≤ x ∧ x ≤ val p I.hi

/-- `⌊m / 2^p⌋`. -/
def rdn (p : ℕ) (m : ℤ) : ℤ := m >>> p
/-- `⌈m / 2^p⌉`. -/
def rup (p : ℕ) (m : ℤ) : ℤ := -((-m) >>> p)

namespace FI

variable (p : ℕ)

def add (I J : FI) : FI := ⟨I.lo + J.lo, I.hi + J.hi⟩
def neg (I : FI) : FI := ⟨-I.hi, -I.lo⟩
def sub (I J : FI) : FI := ⟨I.lo - J.hi, I.hi - J.lo⟩
/-- Outward-rounded product. -/
def mul (I J : FI) : FI :=
  let a := I.lo * J.lo
  let b := I.lo * J.hi
  let c := I.hi * J.lo
  let d := I.hi * J.hi
  ⟨rdn p (min (min a b) (min c d)), rup p (max (max a b) (max c d))⟩
/-- Exact multiplication by an integer. -/
def mulInt (c : ℤ) (I : FI) : FI :=
  if 0 ≤ c then ⟨c * I.lo, c * I.hi⟩ else ⟨c * I.hi, c * I.lo⟩
/-- Outward-rounded division by a natural number (`/ 0` gives `[0, 0]`,
matching `x / 0 = 0` in `ℝ`). -/
def divNat (I : FI) (d : ℕ) : FI := ⟨I.lo / (d : ℤ), -((-I.hi) / (d : ℤ))⟩
/-- The exact integer `n`. -/
def ofInt (n : ℤ) : FI := ⟨n * ((2 ^ p : ℕ) : ℤ), n * ((2 ^ p : ℕ) : ℤ)⟩
/-- Outward enclosure of the rational `n / d`. -/
def ofRat (n : ℤ) (d : ℕ) : FI :=
  ⟨(n * ((2 ^ p : ℕ) : ℤ)) / (d : ℤ), -((-(n * ((2 ^ p : ℕ) : ℤ))) / (d : ℤ))⟩
/-- Interval enclosing `[n₁/d₁, n₂/d₂]`. -/
def ofRatBox (n₁ : ℤ) (d₁ : ℕ) (n₂ : ℤ) (d₂ : ℕ) : FI := ⟨(ofRat p n₁ d₁).lo, (ofRat p n₂ d₂).hi⟩
/-- Powers by repeated multiplication (structural recursion on `ℕ`). -/
def npow (I : FI) : ℕ → FI
  | 0 => ofInt p 1
  | k + 1 => mul p (npow I k) I
/-- Convex hull. -/
def hull (I J : FI) : FI := ⟨min I.lo J.lo, max I.hi J.hi⟩

/-! Boolean checks. -/
/-- `I ⊆ J`. -/
def subsetB (I J : FI) : Bool := decide (J.lo ≤ I.lo) && decide (I.hi ≤ J.hi)
/-- every point of `I` is `< 0`. -/
def negB (I : FI) : Bool := decide (I.hi < 0)
/-- every point of `I` is `> 0`. -/
def posB (I : FI) : Bool := decide (0 < I.lo)
/-- every point of `I` is `≤ m / 2^p`. -/
def leB (I : FI) (m : ℤ) : Bool := decide (I.hi ≤ m)
/-- every point of `I` is `≥ m / 2^p`. -/
def geB (I : FI) (m : ℤ) : Bool := decide (m ≤ I.lo)

/-- every point of `I` is `≤ n / d` (exact comparison, `d > 0` checked). -/
def leRatB (I : FI) (n : ℤ) (d : ℕ) : Bool :=
  decide (0 < d) && decide (I.hi * (d : ℤ) ≤ n * ((2 ^ p : ℕ) : ℤ))
/-- every point of `I` is `≥ n / d` (exact comparison, `d > 0` checked). -/
def geRatB (I : FI) (n : ℤ) (d : ℕ) : Bool :=
  decide (0 < d) && decide (n * ((2 ^ p : ℕ) : ℤ) ≤ I.lo * (d : ℤ))

end FI

/-! ### Soundness -/

section Sound

variable {p : ℕ}

lemma two_pow_pos' (p : ℕ) : (0 : ℝ) < 2 ^ p := by positivity

lemma val_add (a b : ℤ) : val p (a + b) = val p a + val p b := by
  simp [val, add_div]
lemma val_sub (a b : ℤ) : val p (a - b) = val p a - val p b := by
  simp [val, sub_div]
lemma val_neg (a : ℤ) : val p (-a) = -val p a := by
  simp [val, neg_div]
lemma val_le_val {a b : ℤ} (h : a ≤ b) : val p a ≤ val p b := by
  unfold val
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (two_pow_pos' p).le
lemma val_lt_zero {a : ℤ} (h : a < 0) : val p a < 0 := by
  unfold val
  exact div_neg_of_neg_of_pos (by exact_mod_cast h) (two_pow_pos' p)
lemma val_pos {a : ℤ} (h : 0 < a) : 0 < val p a := by
  unfold val
  exact div_pos (by exact_mod_cast h) (two_pow_pos' p)

lemma cast_two_pow (p : ℕ) : (((2 ^ p : ℕ) : ℤ) : ℝ) = (2 : ℝ) ^ p := by push_cast; ring

lemma rdn_eq (m : ℤ) : rdn p m = m / ((2 ^ p : ℕ) : ℤ) := Int.shiftRight_eq_div_pow m p

lemma val_rdn_le (m : ℤ) : val p (rdn p m) ≤ (m : ℝ) / (2 ^ p * 2 ^ p) := by
  have hD : (0 : ℤ) < ((2 ^ p : ℕ) : ℤ) := by positivity
  have h := Int.ediv_mul_le m hD.ne'
  rw [← rdn_eq] at h
  have h' : ((rdn p m : ℤ) : ℝ) * 2 ^ p ≤ m := by
    have := (Int.cast_le (R := ℝ)).mpr h
    rwa [Int.cast_mul, cast_two_pow] at this
  have hpos := two_pow_pos' p
  unfold val
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith

lemma le_val_rup (m : ℤ) : (m : ℝ) / (2 ^ p * 2 ^ p) ≤ val p (rup p m) := by
  have h := val_rdn_le (p := p) (-m)
  unfold rup
  rw [val_neg]
  unfold rdn at h
  push_cast at h
  have : -(m : ℝ) / (2 ^ p * 2 ^ p) = -((m : ℝ) / (2 ^ p * 2 ^ p)) := neg_div _ _
  linarith

/-- Products of points of two intervals lie between the extreme corner
products. -/
lemma mul_mem_corners {a b c d x y : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) (h3 : c ≤ y) (h4 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have between : ∀ {u v w z : ℝ}, u ≤ w → w ≤ v →
      min (u * z) (v * z) ≤ w * z ∧ w * z ≤ max (u * z) (v * z) := by
    intro u v w z h1 h2
    rcases le_total 0 z with hz | hz
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 hz),
        (mul_le_mul_of_nonneg_right h2 hz).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 hz),
        (mul_le_mul_of_nonpos_right h1 hz).trans (le_max_left _ _)⟩
  have hxy := between (z := y) h1 h2
  have ha := between (z := a) h3 h4
  have hb := between (z := b) h3 h4
  rw [mul_comm c a, mul_comm d a, mul_comm y a] at ha
  rw [mul_comm c b, mul_comm d b, mul_comm y b] at hb
  exact ⟨le_trans (le_min ((min_le_left _ _).trans ha.1) ((min_le_right _ _).trans hb.1)) hxy.1,
    hxy.2.trans (max_le (ha.2.trans (le_max_left _ _)) (hb.2.trans (le_max_right _ _)))⟩

namespace FI

theorem mem_add {I J : FI} {x y : ℝ} (hx : I.Mem p x) (hy : J.Mem p y) :
    (add I J).Mem p (x + y) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  simp only [Mem, add, val_add]; constructor <;> linarith

theorem mem_neg {I : FI} {x : ℝ} (hx : I.Mem p x) : (neg I).Mem p (-x) := by
  obtain ⟨h1, h2⟩ := hx
  simp only [Mem, neg, val_neg]; constructor <;> linarith

theorem mem_sub {I J : FI} {x y : ℝ} (hx : I.Mem p x) (hy : J.Mem p y) :
    (sub I J).Mem p (x - y) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  simp only [Mem, sub, val_sub]; constructor <;> linarith

lemma val_mul_val (a b : ℤ) : val p a * val p b = ((a * b : ℤ) : ℝ) / (2 ^ p * 2 ^ p) := by
  unfold val; push_cast; field_simp

theorem mem_mul {I J : FI} {x y : ℝ} (hx : I.Mem p x) (hy : J.Mem p y) :
    (mul p I J).Mem p (x * y) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  have hc := mul_mem_corners h1 h2 h3 h4
  simp only [val_mul_val] at hc
  have hD : (0 : ℝ) ≤ 2 ^ p * 2 ^ p := by positivity
  rw [min_div_div_right hD, min_div_div_right hD, min_div_div_right hD,
    max_div_div_right hD, max_div_div_right hD, max_div_div_right hD] at hc
  simp only [← Int.cast_min, ← Int.cast_max] at hc
  exact ⟨(val_rdn_le _).trans hc.1, hc.2.trans (le_val_rup _)⟩

theorem mem_mulInt (c : ℤ) {I : FI} {x : ℝ} (hx : I.Mem p x) :
    (mulInt c I).Mem p ((c : ℝ) * x) := by
  obtain ⟨h1, h2⟩ := hx
  have e : ∀ m : ℤ, val p (c * m) = (c : ℝ) * val p m := by
    intro m; simp [val, mul_div_assoc]
  unfold mulInt
  split_ifs with hc
  · have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
    simp only [Mem, e]
    exact ⟨mul_le_mul_of_nonneg_left h1 hc', mul_le_mul_of_nonneg_left h2 hc'⟩
  · have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp hc))
    simp only [Mem, e]
    exact ⟨mul_le_mul_of_nonpos_left h2 hc', mul_le_mul_of_nonpos_left h1 hc'⟩

/-- `⌊m / d⌋ / 2^p ≤ (m / 2^p) / d` and the matching upper bound. -/
lemma val_ediv_le (m : ℤ) (d : ℕ) : val p (m / (d : ℤ)) ≤ val p m / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [val]
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have h := Int.ediv_mul_le m hd'.ne'
  have h' : ((m / (d : ℤ) : ℤ) : ℝ) * d ≤ m := by exact_mod_cast h
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold val
  rw [div_div, div_le_div_iff₀ (two_pow_pos' p) (by positivity)]
  nlinarith [two_pow_pos' p]

theorem mem_divNat {I : FI} {x : ℝ} (d : ℕ) (hx : I.Mem p x) :
    (divNat I d).Mem p (x / d) := by
  obtain ⟨h1, h2⟩ := hx
  have hdR : (0 : ℝ) ≤ d := by positivity
  refine ⟨(val_ediv_le _ d).trans (div_le_div_of_nonneg_right h1 hdR), ?_⟩
  have := val_ediv_le (p := p) (-I.hi) d
  simp only [divNat, val_neg] at this ⊢
  have h2' : x / d ≤ val p I.hi / d := div_le_div_of_nonneg_right h2 hdR
  rw [neg_div] at this
  linarith

theorem mem_ofInt (n : ℤ) : (ofInt p n).Mem p (n : ℝ) := by
  have : val p (n * ((2 ^ p : ℕ) : ℤ)) = n := by
    unfold val; push_cast; field_simp
  simp only [Mem, ofInt, this]; exact ⟨le_rfl, le_rfl⟩

theorem mem_ofRat (n : ℤ) (d : ℕ) : (ofRat p n d).Mem p ((n : ℝ) / d) := by
  have e : val p (n * ((2 ^ p : ℕ) : ℤ)) = n := by
    unfold val; push_cast; field_simp
  refine ⟨?_, ?_⟩
  · have := val_ediv_le (p := p) (n * ((2 ^ p : ℕ) : ℤ)) d
    rwa [e] at this
  · have := val_ediv_le (p := p) (-(n * ((2 ^ p : ℕ) : ℤ))) d
    rw [val_neg, e, neg_div] at this
    simp only [ofRat, val_neg]
    linarith

theorem mem_ofRatBox {n₁ : ℤ} {d₁ : ℕ} {n₂ : ℤ} {d₂ : ℕ} {x : ℝ}
    (h₁ : (n₁ : ℝ) / d₁ ≤ x) (h₂ : x ≤ (n₂ : ℝ) / d₂) : (ofRatBox p n₁ d₁ n₂ d₂).Mem p x :=
  ⟨(mem_ofRat n₁ d₁).1.trans h₁, h₂.trans (mem_ofRat n₂ d₂).2⟩

theorem mem_npow {I : FI} {x : ℝ} (hx : I.Mem p x) (k : ℕ) : (npow p I k).Mem p (x ^ k) := by
  induction k with
  | zero => simpa [npow] using mem_ofInt (p := p) 1
  | succ k ih => rw [pow_succ]; exact mem_mul ih hx

theorem mem_hull_left {I J : FI} {x : ℝ} (hx : I.Mem p x) : (hull I J).Mem p x :=
  ⟨(val_le_val (min_le_left _ _)).trans hx.1, hx.2.trans (val_le_val (le_max_left _ _))⟩

theorem mem_of_subsetB {I J : FI} {x : ℝ} (h : subsetB I J = true) (hx : I.Mem p x) :
    J.Mem p x := by
  simp only [subsetB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(val_le_val h.1).trans hx.1, hx.2.trans (val_le_val h.2)⟩

theorem neg_of_negB {I : FI} {x : ℝ} (h : negB I = true) (hx : I.Mem p x) : x < 0 := by
  simp only [negB, decide_eq_true_eq] at h
  exact lt_of_le_of_lt hx.2 (val_lt_zero h)

theorem pos_of_posB {I : FI} {x : ℝ} (h : posB I = true) (hx : I.Mem p x) : 0 < x := by
  simp only [posB, decide_eq_true_eq] at h
  exact lt_of_lt_of_le (val_pos h) hx.1

theorem le_of_leB {I : FI} {x : ℝ} {m : ℤ} (h : leB I m = true) (hx : I.Mem p x) :
    x ≤ val p m := by
  simp only [leB, decide_eq_true_eq] at h
  exact hx.2.trans (val_le_val h)

theorem ge_of_geB {I : FI} {x : ℝ} {m : ℤ} (h : geB I m = true) (hx : I.Mem p x) :
    val p m ≤ x := by
  simp only [geB, decide_eq_true_eq] at h
  exact (val_le_val h).trans hx.1

theorem le_of_leRatB {I : FI} {x : ℝ} {n : ℤ} {d : ℕ} (h : leRatB p I n d = true)
    (hx : I.Mem p x) : x ≤ (n : ℝ) / d := by
  simp only [leRatB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, h⟩ := h
  refine hx.2.trans ?_
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h' : (I.hi : ℝ) * d ≤ n * 2 ^ p := by
    have := (Int.cast_le (R := ℝ)).mpr h; push_cast at this; exact this
  unfold val
  rw [div_le_div_iff₀ (two_pow_pos' p) hdR]
  exact h'

theorem ge_of_geRatB {I : FI} {x : ℝ} {n : ℤ} {d : ℕ} (h : geRatB p I n d = true)
    (hx : I.Mem p x) : (n : ℝ) / d ≤ x := by
  simp only [geRatB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, h⟩ := h
  refine le_trans ?_ hx.1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h' : (n : ℝ) * 2 ^ p ≤ I.lo * d := by
    have := (Int.cast_le (R := ℝ)).mpr h; push_cast at this; exact this
  unfold val
  rw [div_le_div_iff₀ hdR (two_pow_pos' p)]
  exact h'

end FI

end Sound

end H16Num
