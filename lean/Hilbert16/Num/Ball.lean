/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Num.Dyadic

/-!
# Fast midpoint–radius ("ball") arithmetic on natural numbers (milestone M1)

The `Int`-based `FI` of `Hilbert16.Num.Dyadic` is the *reference* interval
type, but in the kernel every `Int` operation unfolds through instances and
`match`es, while `Nat` literal operations (`Nat.add`, `Nat.sub`, `Nat.mul`,
`Nat.div`, `Nat.shiftRight`, `Nat.ble`, …) are GMP-accelerated primitives.
A ball `⟨s, m, r⟩ : B` stores the sign `s : Bool`, the magnitude `m : ℕ` of
the centre and the radius `r : ℕ`; at precision `p` it denotes

  `{x : ℝ | |x - zval s m / 2^p| ≤ r / 2^p}`,

where `zval false m = m`, `zval true m = -m`.

Every operation uses only `Nat` primitives and `Bool` case splits, so the
kernel never has to unfold `Int`. Measured cost (see `cert/README.md`): about
5–10× fewer kernel seconds per operation than `FI` at 128 bits.

**Soundness.** `B.Mem p b x` is the real statement above; every operation
has a lemma `B.mem_*`, and `B.mem_toFI` transfers a ball enclosure to the
reference `FI` enclosure (used for the final comparisons).
-/

namespace H16Num

/-- Signed integer from sign and magnitude. -/
def zval : Bool → ℕ → ℤ
  | false, m => m
  | true, m => -(m : ℤ)

/-- A ball: sign and magnitude of the centre, radius (all mantissas). -/
structure B where
  s : Bool
  m : ℕ
  r : ℕ
  deriving DecidableEq, Repr

namespace B

variable (p : ℕ)

/-- Real membership: `|x - c| ≤ r` with `c = zval s m / 2^p`, `r = r / 2^p`. -/
def Mem (b : B) (x : ℝ) : Prop := |x - val p (zval b.s b.m)| ≤ (b.r : ℝ) / 2 ^ p

/-- Exact sum of centres; radii add. -/
def add (a b : B) : B :=
  bif a.s == b.s then ⟨a.s, Nat.add a.m b.m, Nat.add a.r b.r⟩
  else bif Nat.ble b.m a.m then ⟨a.s, Nat.sub a.m b.m, Nat.add a.r b.r⟩
       else ⟨b.s, Nat.sub b.m a.m, Nat.add a.r b.r⟩

def neg (a : B) : B := ⟨!a.s, a.m, a.r⟩

def sub (a b : B) : B := add a (neg b)

/-- Product: centre `⌊m₁m₂/2^p⌋`, radius `⌊(m₁r₂+r₁m₂+r₁r₂)/2^p⌋ + 2`
(one unit for the centre truncation, one for the radius truncation). -/
def mul (a b : B) : B :=
  ⟨xor a.s b.s, Nat.shiftRight (Nat.mul a.m b.m) p,
   Nat.add (Nat.shiftRight (Nat.add (Nat.add (Nat.mul a.m b.r) (Nat.mul a.r b.m))
     (Nat.mul a.r b.r)) p) 2⟩

/-- Division by a natural number. -/
def divNat (a : B) (k : ℕ) : B := ⟨a.s, Nat.div a.m k, Nat.add (Nat.div a.r k) 2⟩

/-- The integer `n` (exact). -/
def ofInt (n : ℤ) : B := ⟨decide (n < 0), Nat.shiftLeft n.natAbs p, 0⟩

/-- The rational `n / d`, radius one unit. -/
def ofRat (n : ℤ) (d : ℕ) : B := ⟨decide (n < 0), Nat.div (Nat.shiftLeft n.natAbs p) d, 1⟩

/-- Powers by repeated multiplication (structural on `k`). -/
def npow (a : B) : ℕ → B
  | 0 => ofInt p 1
  | k + 1 => mul p (npow a k) a

/-- Ball enclosing a reference interval. -/
def ofFI (I : FI) : B :=
  let c := (I.lo + I.hi) / 2
  ⟨decide (c < 0), c.natAbs, max (I.hi - c).toNat (c - I.lo).toNat⟩

/-- Reference interval of a ball. -/
def toFI (b : B) : FI := ⟨zval b.s b.m - b.r, zval b.s b.m + b.r⟩

/-! ### Boolean checks (all `Nat`/`Bool`, except the rational ones which go
through `toFI` once per check). -/

def posB (b : B) : Bool := !b.s && Nat.blt b.r b.m
def negB (b : B) : Bool := b.s && Nat.blt b.r b.m
def leRatB (b : B) (n : ℤ) (d : ℕ) : Bool := (toFI b).leRatB p n d
def geRatB (b : B) (n : ℤ) (d : ℕ) : Bool := (toFI b).geRatB p n d

/-! ### Soundness -/

lemma nsr (m p : ℕ) : Nat.shiftRight m p = m / 2 ^ p := Nat.shiftRight_eq_div_pow m p
lemma nsl (m p : ℕ) : Nat.shiftLeft m p = m * 2 ^ p := Nat.shiftLeft_eq m p
lemma ndiv (m k : ℕ) : Nat.div m k = m / k := rfl

lemma zval_cast_abs (s : Bool) (m : ℕ) : |((zval s m : ℤ) : ℝ)| = m := by
  cases s <;> simp [zval]

lemma zval_xor_mul (s t : Bool) (m n : ℕ) :
    zval (xor s t) (m * n) = zval s m * zval t n := by
  cases s <;> cases t <;> simp [zval]

lemma zval_neg (s : Bool) (m : ℕ) : zval (!s) m = -zval s m := by
  cases s <;> simp [zval]

lemma zval_decide (c : ℤ) : zval (decide (c < 0)) c.natAbs = c := by
  by_cases h : c < 0
  · simp only [h, decide_true, zval]; omega
  · simp only [h, decide_false, zval]; omega

/-- Centre of the sum is the exact sum of the centres. -/
lemma zval_add (a b : B) : zval (add a b).s (add a b).m = zval a.s a.m + zval b.s b.m := by
  rcases a with ⟨s, m, r⟩
  rcases b with ⟨t, n, q⟩
  cases s <;> cases t <;> by_cases h : n ≤ m <;>
    simp [add, zval, Nat.ble_eq, h] <;> omega

lemma r_add (a b : B) : (add a b).r = a.r + b.r := by
  unfold add; cases a.s == b.s <;> cases Nat.ble b.m a.m <;> rfl

lemma two_pow_pos (p : ℕ) : (0 : ℝ) < 2 ^ p := by positivity

theorem mem_add {a b : B} {x y : ℝ} (hx : a.Mem p x) (hy : b.Mem p y) :
    (add a b).Mem p (x + y) := by
  unfold Mem at *
  rw [zval_add, r_add, val_add]
  push_cast
  calc |x + y - (val p (zval a.s a.m) + val p (zval b.s b.m))|
      = |(x - val p (zval a.s a.m)) + (y - val p (zval b.s b.m))| := by ring_nf
    _ ≤ |x - val p (zval a.s a.m)| + |y - val p (zval b.s b.m)| := abs_add_le _ _
    _ ≤ (a.r : ℝ) / 2 ^ p + (b.r : ℝ) / 2 ^ p := add_le_add hx hy
    _ = ((a.r : ℝ) + b.r) / 2 ^ p := by ring

theorem mem_neg {a : B} {x : ℝ} (hx : a.Mem p x) : (neg a).Mem p (-x) := by
  unfold Mem neg at *
  simp only [zval_neg, val_neg]
  rw [show -x - -val p (zval a.s a.m) = -(x - val p (zval a.s a.m)) by ring, abs_neg]
  exact hx

theorem mem_sub {a b : B} {x y : ℝ} (hx : a.Mem p x) (hy : b.Mem p y) :
    (sub a b).Mem p (x - y) := by
  rw [sub_eq_add_neg]; exact mem_add p hx (mem_neg p hy)

/-- Real-number core of the product bound. -/
lemma mul_core {u z₁ z₂ m₁ m₂ r₁ r₂ x y : ℝ} (hu : 0 < u)
    (h1 : |z₁| = m₁) (h2 : |z₂| = m₂)
    (hx : |x - z₁ / u| ≤ r₁ / u) (hy : |y - z₂ / u| ≤ r₂ / u) :
    |x * y - z₁ * z₂ / (u * u)| ≤ (m₁ * r₂ + r₁ * m₂ + r₁ * r₂) / (u * u) := by
  set e₁ := x - z₁ / u
  set e₂ := y - z₂ / u
  have hx' : x = z₁ / u + e₁ := by simp [e₁]
  have hy' : y = z₂ / u + e₂ := by simp [e₂]
  have key : x * y - z₁ * z₂ / (u * u) = z₁ / u * e₂ + z₂ / u * e₁ + e₁ * e₂ := by
    rw [hx', hy']; field_simp; ring
  rw [key]
  have hr₁ : 0 ≤ r₁ / u := le_trans (abs_nonneg _) hx
  have hr₂ : 0 ≤ r₂ / u := le_trans (abs_nonneg _) hy
  have a1 : |z₁ / u * e₂| ≤ m₁ / u * (r₂ / u) := by
    rw [abs_mul, abs_div, h1, abs_of_pos hu]
    exact mul_le_mul_of_nonneg_left hy (by rw [← h1]; positivity)
  have a2 : |z₂ / u * e₁| ≤ m₂ / u * (r₁ / u) := by
    rw [abs_mul, abs_div, h2, abs_of_pos hu]
    exact mul_le_mul_of_nonneg_left hx (by rw [← h2]; positivity)
  have a3 : |e₁ * e₂| ≤ r₁ / u * (r₂ / u) := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hr₁
  calc |z₁ / u * e₂ + z₂ / u * e₁ + e₁ * e₂|
      ≤ |z₁ / u * e₂| + |z₂ / u * e₁| + |e₁ * e₂| := abs_add_three _ _ _
    _ ≤ m₁ / u * (r₂ / u) + m₂ / u * (r₁ / u) + r₁ / u * (r₂ / u) := by linarith
    _ = (m₁ * r₂ + r₁ * m₂ + r₁ * r₂) / (u * u) := by field_simp

/-- Truncation of a natural numerator: `n / u² ≤ (⌊n/u⌋ + 1) / u`. -/
lemma nat_div_bound (n : ℕ) {u : ℕ} (hu : 0 < u) :
    (n : ℝ) / ((u : ℝ) * u) ≤ ((n / u : ℕ) + 1 : ℝ) / u := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hlt : n < u * (n / u + 1) := by
    have := Nat.lt_div_mul_add (a := n) hu; nlinarith [Nat.div_add_mod n u, Nat.mod_lt n hu]
  have hle : (n : ℝ) ≤ u * ((n / u : ℕ) + 1) := by exact_mod_cast hlt.le
  rw [div_le_div_iff₀ (by positivity) hu']
  nlinarith

lemma pow_two_cast (p : ℕ) : ((2 ^ p : ℕ) : ℝ) = (2 : ℝ) ^ p := by push_cast; ring

theorem mem_mul {a b : B} {x y : ℝ} (hx : a.Mem p x) (hy : b.Mem p y) :
    (mul p a b).Mem p (x * y) := by
  unfold Mem at *
  simp only [mul, nsr, Nat.mul_eq, Nat.add_eq]
  set u : ℕ := 2 ^ p with hu_def
  have hu : 0 < u := by positivity
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hU : (2 : ℝ) ^ p = u := by rw [hu_def, pow_two_cast]
  rw [hU] at hx hy ⊢
  unfold val at *
  rw [hU] at hx hy ⊢
  have core := mul_core huR (zval_cast_abs a.s a.m) (zval_cast_abs b.s b.m) hx hy
  -- centre truncation
  set q := a.m * b.m / u
  set t := a.m * b.m % u
  have hqt : a.m * b.m = u * q + t := (Nat.div_add_mod _ _).symm
  have ht : t < u := Nat.mod_lt _ hu
  have hz : ((zval a.s a.m : ℤ) : ℝ) * (zval b.s b.m : ℤ) =
      u * (zval (xor a.s b.s) q : ℤ) + (zval (xor a.s b.s) t : ℤ) := by
    have h := zval_xor_mul a.s b.s a.m b.m
    rw [hqt] at h
    have : zval (xor a.s b.s) (u * q + t) = u * zval (xor a.s b.s) q + zval (xor a.s b.s) t := by
      cases xor a.s b.s
      · simp [zval]
      · simp [zval]; ring
    rw [this] at h
    exact_mod_cast h.symm
  have htR : |((zval (xor a.s b.s) t : ℤ) : ℝ)| / (u * u) ≤ 1 / u := by
    rw [zval_cast_abs, div_le_div_iff₀ (by positivity) huR]
    have : (t : ℝ) ≤ u := by exact_mod_cast ht.le
    nlinarith
  set S := a.m * b.r + a.r * b.m + a.r * b.r
  have hS := nat_div_bound S hu
  have hSc : ((S : ℕ) : ℝ) = (a.m : ℝ) * b.r + a.r * b.m + a.r * b.r := by
    simp [S]
  rw [hSc] at hS
  have split : x * y - ((zval (xor a.s b.s) q : ℤ) : ℝ) / u =
      (x * y - ((zval a.s a.m : ℤ) : ℝ) * (zval b.s b.m : ℤ) / (u * u)) +
        ((zval (xor a.s b.s) t : ℤ) : ℝ) / (u * u) := by
    rw [hz]; field_simp; ring
  rw [split]
  calc _ ≤ |x * y - ((zval a.s a.m : ℤ) : ℝ) * (zval b.s b.m : ℤ) / (u * u)| +
        |((zval (xor a.s b.s) t : ℤ) : ℝ) / (u * u)| := abs_add_le _ _
    _ ≤ ((a.m : ℝ) * b.r + a.r * b.m + a.r * b.r) / (u * u) + 1 / u := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < u * u)]; linarith
    _ ≤ (((S / u : ℕ) : ℝ) + 1) / u + 1 / u := by linarith
    _ = (((S / u + 2 : ℕ)) : ℝ) / u := by push_cast; ring

theorem mem_divNat {a : B} {x : ℝ} (k : ℕ) (hx : a.Mem p x) :
    (divNat a k).Mem p (x / k) := by
  unfold Mem divNat val at *
  simp only [Nat.add_eq, ndiv]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.div_zero, Nat.cast_zero, div_zero, zero_add]
    cases a.s <;> simp [zval] <;> positivity
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hu := two_pow_pos p
  set u : ℝ := 2 ^ p
  have hqt : a.m = k * (a.m / k) + a.m % k := (Nat.div_add_mod _ _).symm
  have ht : a.m % k < k := Nat.mod_lt _ hk
  have hz : ((zval a.s a.m : ℤ) : ℝ) = k * (zval a.s (a.m / k) : ℤ) + (zval a.s (a.m % k) : ℤ) := by
    have : zval a.s a.m = k * zval a.s (a.m / k) + zval a.s (a.m % k) := by
      conv_lhs => rw [hqt]
      cases a.s
      · simp [zval]
      · simp [zval]; ring
    exact_mod_cast this
  have split : x / k - ((zval a.s (a.m / k) : ℤ) : ℝ) / u =
      (x - ((zval a.s a.m : ℤ) : ℝ) / u) / k + ((zval a.s (a.m % k) : ℤ) : ℝ) / (k * u) := by
    rw [hz]; field_simp; ring
  rw [split]
  have h1 : |(x - ((zval a.s a.m : ℤ) : ℝ) / u) / k| ≤ (a.r : ℝ) / u / k := by
    rw [abs_div, abs_of_pos hkR]; exact div_le_div_of_nonneg_right hx hkR.le
  have h2 : |((zval a.s (a.m % k) : ℤ) : ℝ) / (k * u)| ≤ 1 / u := by
    rw [abs_div, zval_cast_abs, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) hu]
    have : ((a.m % k : ℕ) : ℝ) ≤ k := by exact_mod_cast ht.le
    nlinarith
  have h3 : (a.r : ℝ) / u / k ≤ (((a.r / k : ℕ) : ℝ) + 1) / u := by
    have hlt : a.r < k * (a.r / k + 1) := by
      nlinarith [Nat.div_add_mod a.r k, Nat.mod_lt a.r hk]
    have hle : (a.r : ℝ) ≤ k * ((a.r / k : ℕ) + 1) := by exact_mod_cast hlt.le
    rw [div_div, div_le_div_iff₀ (by positivity) hu]
    nlinarith
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (((a.r / k : ℕ) : ℝ) + 1) / u + 1 / u := by linarith
    _ = (((a.r / k + 2 : ℕ)) : ℝ) / u := by push_cast; ring

theorem mem_ofInt (n : ℤ) : (ofInt p n).Mem p (n : ℝ) := by
  unfold Mem ofInt val
  simp only [nsl]
  have : zval (decide (n < 0)) (n.natAbs * 2 ^ p) = n * ((2 ^ p : ℕ) : ℤ) := by
    have h := zval_xor_mul (decide (n < 0)) false n.natAbs (2 ^ p)
    simp only [Bool.xor_false] at h
    rw [h, zval_decide]; simp [zval]
  rw [this]; push_cast
  field_simp; simp

theorem mem_ofRat (n : ℤ) (d : ℕ) : (ofRat p n d).Mem p ((n : ℝ) / d) := by
  unfold Mem ofRat val
  simp only [nsl, ndiv]
  have hu := two_pow_pos p
  set u : ℝ := 2 ^ p
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp; cases decide (n < 0) <;> simp [zval] <;> positivity
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set N := n.natAbs * 2 ^ p
  have hqt : N = d * (N / d) + N % d := (Nat.div_add_mod _ _).symm
  have ht : N % d < d := Nat.mod_lt _ hd
  have hN : (n : ℝ) * u = ((zval (decide (n < 0)) N : ℤ) : ℝ) := by
    have h := zval_xor_mul (decide (n < 0)) false n.natAbs (2 ^ p)
    simp only [Bool.xor_false, zval_decide] at h
    rw [h]; simp [zval, u]
  have hz : ((zval (decide (n < 0)) N : ℤ) : ℝ) =
      d * (zval (decide (n < 0)) (N / d) : ℤ) + (zval (decide (n < 0)) (N % d) : ℤ) := by
    have : zval (decide (n < 0)) N =
        d * zval (decide (n < 0)) (N / d) + zval (decide (n < 0)) (N % d) := by
      conv_lhs => rw [hqt]
      cases decide (n < 0)
      · simp [zval]
      · simp [zval]; ring
    exact_mod_cast this
  have split : (n : ℝ) / d - ((zval (decide (n < 0)) (N / d) : ℤ) : ℝ) / u =
      ((zval (decide (n < 0)) (N % d) : ℤ) : ℝ) / (d * u) := by
    have : (n : ℝ) = ((zval (decide (n < 0)) N : ℤ) : ℝ) / u := by rw [← hN]; field_simp
    rw [this, hz]; field_simp; ring
  rw [split, abs_div, zval_cast_abs, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) hu]
  have : ((N % d : ℕ) : ℝ) ≤ d := by exact_mod_cast ht.le
  push_cast; nlinarith

theorem mem_npow {a : B} {x : ℝ} (hx : a.Mem p x) : ∀ k, (npow p a k).Mem p (x ^ k)
  | 0 => by simpa [npow] using mem_ofInt p 1
  | k + 1 => by rw [pow_succ]; exact mem_mul p (mem_npow hx k) hx

theorem mem_ofFI {I : FI} {x : ℝ} (hx : I.Mem p x) : (ofFI I).Mem p x := by
  unfold Mem ofFI
  simp only [zval_decide]
  unfold FI.Mem val at hx
  unfold val
  have hu := two_pow_pos p
  set c := (I.lo + I.hi) / 2
  have h1 : ((I.hi - c : ℤ) : ℝ) ≤ ((I.hi - c).toNat : ℝ) := by exact_mod_cast Int.self_le_toNat _
  have h2 : ((c - I.lo : ℤ) : ℝ) ≤ ((c - I.lo).toNat : ℝ) := by exact_mod_cast Int.self_le_toNat _
  have h3 : (((I.hi - c).toNat : ℕ) : ℝ) ≤ ((max (I.hi - c).toNat (c - I.lo).toNat : ℕ) : ℝ) := by
    exact_mod_cast le_max_left _ _
  have h4 : (((c - I.lo).toNat : ℕ) : ℝ) ≤ ((max (I.hi - c).toNat (c - I.lo).toNat : ℕ) : ℝ) := by
    exact_mod_cast le_max_right _ _
  set R : ℝ := ((max (I.hi - c).toNat (c - I.lo).toNat : ℕ) : ℝ)
  push_cast at h1 h2
  rw [abs_le]
  constructor
  · have : (c : ℝ) / 2 ^ p - x ≤ ((c : ℝ) - I.lo) / 2 ^ p := by
      rw [sub_div]; linarith [hx.1]
    have : ((c : ℝ) - I.lo) / 2 ^ p ≤ R / 2 ^ p :=
      div_le_div_of_nonneg_right (by linarith) hu.le
    linarith
  · have : x - (c : ℝ) / 2 ^ p ≤ ((I.hi : ℝ) - c) / 2 ^ p := by
      rw [sub_div]; linarith [hx.2]
    have : ((I.hi : ℝ) - c) / 2 ^ p ≤ R / 2 ^ p :=
      div_le_div_of_nonneg_right (by linarith) hu.le
    linarith

theorem mem_toFI {b : B} {x : ℝ} (hx : b.Mem p x) : (toFI b).Mem p x := by
  unfold Mem at hx
  unfold toFI FI.Mem
  rw [abs_le] at hx
  simp only [val] at *
  push_cast
  constructor
  · rw [sub_div]; linarith [hx.1]
  · rw [add_div]; linarith [hx.2]

theorem pos_of_posB {b : B} {x : ℝ} (h : posB b = true) (hx : b.Mem p x) : 0 < x := by
  rcases b with ⟨s, m, r⟩
  simp only [posB, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
  obtain ⟨rfl, hrm⟩ := h
  unfold Mem val zval at hx
  rw [abs_le] at hx
  have hu := two_pow_pos p
  have : ((r : ℝ)) < m := by exact_mod_cast hrm
  have : (r : ℝ) / 2 ^ p < (m : ℝ) / 2 ^ p := div_lt_div_of_pos_right this hu
  simp at hx; linarith [hx.1]

theorem neg_of_negB {b : B} {x : ℝ} (h : negB b = true) (hx : b.Mem p x) : x < 0 := by
  rcases b with ⟨s, m, r⟩
  simp only [negB, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨rfl, hrm⟩ := h
  unfold Mem val zval at hx
  rw [abs_le] at hx
  have hu := two_pow_pos p
  have : ((r : ℝ)) < m := by exact_mod_cast hrm
  have : (r : ℝ) / 2 ^ p < (m : ℝ) / 2 ^ p := div_lt_div_of_pos_right this hu
  push_cast at hx; rw [neg_div] at hx; linarith [hx.2]

theorem le_of_leRatB {b : B} {x : ℝ} {n : ℤ} {d : ℕ} (h : leRatB p b n d = true)
    (hx : b.Mem p x) : x ≤ (n : ℝ) / d :=
  FI.le_of_leRatB h (mem_toFI p hx)

theorem ge_of_geRatB {b : B} {x : ℝ} {n : ℤ} {d : ℕ} (h : geRatB p b n d = true)
    (hx : b.Mem p x) : (n : ℝ) / d ≤ x :=
  FI.ge_of_geRatB h (mem_toFI p hx)

end B

end H16Num
