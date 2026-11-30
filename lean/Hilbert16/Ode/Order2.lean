/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.PairBasic

/-!
# Order-2 forms with a κ noise symbol (milestone M5, cycle 3)

A form `a = ((c, s₁), (s₂, k))` (four balls) encloses `x` if
`x = c' + v₁ δ + v₂ δ² + v₃ η` with `c' ∈ c, v₁ ∈ s₁, v₂ ∈ s₂, v₃ ∈ k`, for the segment noise
`|δ| ≤ 1` and the κ noise `0 ≤ η ≤ 1` (in the pair run `η = κ/κmax`, `κ = ε²/4`). Products keep the
`1, δ, δ², η` terms and enclose `δ³, δ⁴, δη, δ²η, η²` (all in `[-1, 1]`) in the constant ball.

* `q2Ar p`, **`q2Ar_sound`**; `Q2.ofB`, `Q2.hull`, `Q2.incl`, `Q2.z` and their lemmas;
* **`Q2.mem_kappa`**: the κ form `(0, 0, 0, κmax)` encloses `ε²/4` with `η = (ε²/4)/κmax`.
-/

open Set

namespace H16Num

abbrev Q2 := (B × B) × (B × B)

/-- `x = c' + v₁ δ + v₂ δ² + v₃ η`. -/
def Q2.Mem (p : ℕ) (δ η : ℝ) (a : Q2) (x : ℝ) : Prop :=
  ∃ v₁ v₂ v₃, B.Mem p a.1.2 v₁ ∧ B.Mem p a.2.1 v₂ ∧ B.Mem p a.2.2 v₃ ∧
    B.Mem p a.1.1 (x - v₁ * δ - v₂ * δ ^ 2 - v₃ * η)

/-- The ball `[-1, 1]`. -/
def symB (p : ℕ) : B := ⟨false, 0, 2 ^ p⟩

lemma mem_symB (p : ℕ) {t : ℝ} (ht : |t| ≤ 1) : B.Mem p (symB p) t := by
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  simp only [B.Mem, symB, val, zval, Nat.cast_zero, Int.cast_zero, zero_div, sub_zero]
  push_cast; rw [div_self h2.ne']; exact ht

def q2Ar (p : ℕ) : Ar Q2 where
  zero := ((⟨false, 0, 0⟩, ⟨false, 0, 0⟩), (⟨false, 0, 0⟩, ⟨false, 0, 0⟩))
  add a b := ((B.add a.1.1 b.1.1, B.add a.1.2 b.1.2), (B.add a.2.1 b.2.1, B.add a.2.2 b.2.2))
  mul a b :=
    let S := symB p
    let rem := B.add (B.add (B.add (B.add
      (B.mul p (B.add (B.mul p a.1.2 b.2.1) (B.mul p a.2.1 b.1.2)) S)
      (B.mul p (B.mul p a.2.1 b.2.1) S))
      (B.mul p (B.add (B.mul p a.1.2 b.2.2) (B.mul p a.2.2 b.1.2)) S))
      (B.mul p (B.add (B.mul p a.2.1 b.2.2) (B.mul p a.2.2 b.2.1)) S))
      (B.mul p (B.mul p a.2.2 b.2.2) S)
    ((B.add (B.mul p a.1.1 b.1.1) rem, B.add (B.mul p a.1.1 b.1.2) (B.mul p a.1.2 b.1.1)),
     (B.add (B.add (B.mul p a.1.1 b.2.1) (B.mul p a.1.2 b.1.2)) (B.mul p a.2.1 b.1.1),
      B.add (B.mul p a.1.1 b.2.2) (B.mul p a.2.2 b.1.1)))
  divN a k := ((B.divNat a.1.1 k, B.divNat a.1.2 k), (B.divNat a.2.1 k, B.divNat a.2.2 k))

theorem q2Ar_sound (p : ℕ) {δ η : ℝ} (hδ : |δ| ≤ 1) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    (q2Ar p).Sound (Q2.Mem p δ η) where
  zero := ⟨0, 0, 0, B.mem_zero' p, B.mem_zero' p, B.mem_zero' p, by simpa [q2Ar] using B.mem_zero' p⟩
  add := by
    rintro a b x y ⟨v₁, v₂, v₃, h₁, h₂, h₃, hc⟩ ⟨w₁, w₂, w₃, g₁, g₂, g₃, gc⟩
    refine ⟨v₁ + w₁, v₂ + w₂, v₃ + w₃, B.mem_add p h₁ g₁, B.mem_add p h₂ g₂, B.mem_add p h₃ g₃, ?_⟩
    have := B.mem_add p hc gc
    change B.Mem p (B.add a.1.1 b.1.1) _
    convert this using 1; ring
  mul := by
    rintro a b x y ⟨v₁, v₂, v₃, h₁, h₂, h₃, hc⟩ ⟨w₁, w₂, w₃, g₁, g₂, g₃, gc⟩
    set c := x - v₁ * δ - v₂ * δ ^ 2 - v₃ * η
    set d := y - w₁ * δ - w₂ * δ ^ 2 - w₃ * η
    have hd1 : |δ ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hδ
    have hd2 : |δ ^ 4| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hδ
    have hη : |η| ≤ 1 := by rw [abs_of_nonneg hη₀]; exact hη₁
    have hdη : |δ * η| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg δ, abs_nonneg η]
    have hd2η : |δ ^ 2 * η| ≤ 1 := by
      rw [abs_mul, abs_pow]
      have : |δ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hδ
      nlinarith [abs_nonneg δ, abs_nonneg η, sq_nonneg |δ|]
    have hη2 : |η * η| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg η]
    have r1 := B.mem_mul p (B.mem_add p (B.mem_mul p h₁ g₂) (B.mem_mul p h₂ g₁)) (mem_symB p hd1)
    have r2 := B.mem_mul p (B.mem_mul p h₂ g₂) (mem_symB p hd2)
    have r3 := B.mem_mul p (B.mem_add p (B.mem_mul p h₁ g₃) (B.mem_mul p h₃ g₁)) (mem_symB p hdη)
    have r4 := B.mem_mul p (B.mem_add p (B.mem_mul p h₂ g₃) (B.mem_mul p h₃ g₂)) (mem_symB p hd2η)
    have r5 := B.mem_mul p (B.mem_mul p h₃ g₃) (mem_symB p hη2)
    have hrem := B.mem_add p (B.mem_add p (B.mem_add p (B.mem_add p r1 r2) r3) r4) r5
    refine ⟨c * w₁ + v₁ * d, c * w₂ + v₁ * w₁ + v₂ * d, c * w₃ + v₃ * d,
      B.mem_add p (B.mem_mul p hc g₁) (B.mem_mul p h₁ gc),
      B.mem_add p (B.mem_add p (B.mem_mul p hc g₂) (B.mem_mul p h₁ g₁)) (B.mem_mul p h₂ gc),
      B.mem_add p (B.mem_mul p hc g₃) (B.mem_mul p h₃ gc), ?_⟩
    have := B.mem_add p (B.mem_mul p hc gc) hrem
    simp only [q2Ar]
    convert this using 1
    simp only [c, d]; ring
  divN := by
    rintro a x k ⟨v₁, v₂, v₃, h₁, h₂, h₃, hc⟩
    refine ⟨v₁ / k, v₂ / k, v₃ / k, B.mem_divNat p k h₁, B.mem_divNat p k h₂, B.mem_divNat p k h₃, ?_⟩
    have := B.mem_divNat p k hc
    change B.Mem p (B.divNat a.1.1 k) _
    convert this using 1; ring

/-- A ball as an order-2 form. -/
def Q2.ofB (b : B) : Q2 := ((b, ⟨false, 0, 0⟩), (⟨false, 0, 0⟩, ⟨false, 0, 0⟩))

lemma Q2.mem_ofB {p : ℕ} {δ η : ℝ} {b : B} {x : ℝ} (h : B.Mem p b x) : Q2.Mem p δ η (Q2.ofB b) x :=
  ⟨0, 0, 0, B.mem_zero' p, B.mem_zero' p, B.mem_zero' p, by simpa [Q2.ofB] using h⟩

def Q2.z : Q2 := Q2.ofB ⟨false, 0, 0⟩

lemma Q2.mem_z (p : ℕ) (δ η : ℝ) : Q2.Mem p δ η Q2.z 0 := Q2.mem_ofB (B.mem_zero' p)

/-- Ball hull: `c + [-1,1]·(|s₁| + |s₂| + |k|)`. -/
def Q2.hull (a : Q2) : B :=
  B.add a.1.1 ⟨false, 0, a.1.2.m + a.1.2.r + (a.2.1.m + a.2.1.r) + (a.2.2.m + a.2.2.r)⟩

lemma Q2.mem_hull {p : ℕ} {δ η : ℝ} (hδ : |δ| ≤ 1) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) {a : Q2} {x : ℝ}
    (h : Q2.Mem p δ η a x) : B.Mem p (Q2.hull a) x := by
  obtain ⟨v₁, v₂, v₃, h₁, h₂, h₃, hc⟩ := h
  have b₁ := abs_le_of_mem h₁
  have b₂ := abs_le_of_mem h₂
  have b₃ := abs_le_of_mem h₃
  have hu : (0 : ℝ) < 2 ^ p := by positivity
  have hδ2 : |δ ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hδ
  have hη : |η| ≤ 1 := by rw [abs_of_nonneg hη₀]; exact hη₁
  have t₁ : |v₁ * δ| ≤ |v₁| := by rw [abs_mul]; nlinarith [abs_nonneg v₁, abs_nonneg δ]
  have t₂ : |v₂ * δ ^ 2| ≤ |v₂| := by rw [abs_mul]; nlinarith [abs_nonneg v₂, abs_nonneg (δ ^ 2)]
  have t₃ : |v₃ * η| ≤ |v₃| := by rw [abs_mul]; nlinarith [abs_nonneg v₃, abs_nonneg η]
  set R : ℕ := a.1.2.m + a.1.2.r + (a.2.1.m + a.2.1.r) + (a.2.2.m + a.2.2.r) with hR
  have hRR : ((R : ℕ) : ℝ) / 2 ^ p = ((a.1.2.m + a.1.2.r : ℕ) : ℝ) / 2 ^ p +
      ((a.2.1.m + a.2.1.r : ℕ) : ℝ) / 2 ^ p + ((a.2.2.m + a.2.2.r : ℕ) : ℝ) / 2 ^ p := by
    rw [hR]; push_cast; ring
  have hv : B.Mem p ⟨false, 0, R⟩ (v₁ * δ + v₂ * δ ^ 2 + v₃ * η) := by
    unfold B.Mem val zval
    simp only [Nat.cast_zero, Int.cast_zero, zero_div, sub_zero]
    rw [hRR]
    have a1 := abs_add_le (v₁ * δ + v₂ * δ ^ 2) (v₃ * η)
    have a2 := abs_add_le (v₁ * δ) (v₂ * δ ^ 2)
    linarith
  have hm := B.mem_add p hc hv
  have e : x - v₁ * δ - v₂ * δ ^ 2 - v₃ * η + (v₁ * δ + v₂ * δ ^ 2 + v₃ * η) = x := by ring
  rw [e] at hm
  exact hm

def Q2.incl (a b : Q2) : Bool :=
  inclB a.1.1 0 b.1.1 && inclB a.1.2 0 b.1.2 && inclB a.2.1 0 b.2.1 && inclB a.2.2 0 b.2.2

lemma Q2.mem_of_incl {p : ℕ} {δ η : ℝ} {a b : Q2} (h : Q2.incl a b = true) {x : ℝ}
    (hx : Q2.Mem p δ η a x) : Q2.Mem p δ η b x := by
  simp only [Q2.incl, Bool.and_eq_true] at h
  obtain ⟨⟨⟨i0, i1⟩, i2⟩, i3⟩ := h
  obtain ⟨v₁, v₂, v₃, h₁, h₂, h₃, hc⟩ := hx
  exact ⟨v₁, v₂, v₃, mem_of_inclB i1 h₁ (by simp), mem_of_inclB i2 h₂ (by simp),
    mem_of_inclB i3 h₃ (by simp), mem_of_inclB i0 hc (by simp)⟩

/-- The κ form: `κmax · η`. -/
def Q2.kappa (kk : ℕ) : Q2 := ((⟨false, 0, 0⟩, ⟨false, 0, 0⟩), (⟨false, 0, 0⟩, ⟨false, kk, 0⟩))

lemma Q2.mem_kappa (p kk : ℕ) (δ : ℝ) {κ : ℝ} (hk : (0 : ℝ) < kk) :
    Q2.Mem p δ (κ / ((kk : ℝ) / 2 ^ p)) (Q2.kappa kk) κ := by
  have hu : (0 : ℝ) < 2 ^ p := by positivity
  refine ⟨0, 0, (kk : ℝ) / 2 ^ p, B.mem_zero' p, B.mem_zero' p, ?_, ?_⟩
  · simp [Q2.kappa, B.Mem, val, zval]
  · have : κ - 0 * δ - 0 * δ ^ 2 - (kk : ℝ) / 2 ^ p * (κ / ((kk : ℝ) / 2 ^ p)) = 0 := by
      field_simp; ring
    simp only [Q2.kappa]; rw [this]; exact B.mem_zero' p

/-- The κ form for a κ ball `K ∋ κ ≥ 0`: `κmax · η` with `κmax = 2 K.m / 2^p`. -/
def Q2.kappaB (K : B) : Q2 := Q2.kappa (2 * K.m)

/-- κ-ring of order-2 forms. -/
def kq (p : ℕ) (K : B) : Ar (Q2 × Q2) := kArG (q2Ar p) (Q2.kappaB K)

def QF.toKQ (QB : QF B) : QF (Q2 × Q2) :=
  ⟨(Q2.ofB QB.a₁, Q2.z), (Q2.ofB QB.a₂, Q2.z), (Q2.ofB QB.a₃, Q2.z), (Q2.ofB QB.a₄, Q2.z),
   (Q2.ofB QB.a₅, Q2.z), (Q2.ofB QB.b₁, Q2.z), (Q2.ofB QB.b₂, Q2.z), (Q2.ofB QB.b₃, Q2.z),
   (Q2.ofB QB.b₄, Q2.z), (Q2.ofB QB.b₅, Q2.z)⟩

lemma KR.constQ {p : ℕ} {δ η ε : ℝ} {b : B} {c : ℝ} (h : B.Mem p b c) :
    KR (Q2.Mem p δ η) ε (Q2.ofB b, Q2.z) (c, c) :=
  ⟨by simpa using Q2.mem_ofB (δ := δ) (η := η) h, by simpa using Q2.mem_z p δ η⟩

lemma QF.toKQ_rel {p : ℕ} {δ η ε : ℝ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) :
    QF.Rel (KR (Q2.Mem p δ η) ε) QB.toKQ Q.dup := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hQ
  exact ⟨KR.constQ h1, KR.constQ h2, KR.constQ h3, KR.constQ h4, KR.constQ h5,
    KR.constQ h6, KR.constQ h7, KR.constQ h8, KR.constQ h9, KR.constQ h10⟩

/-- An affine form as an order-2 form. -/
def Q2.ofAF (a : B × B) : Q2 := ((a.1, a.2), (⟨false, 0, 0⟩, ⟨false, 0, 0⟩))

lemma Q2.mem_ofAF {p : ℕ} {δ η : ℝ} {a : B × B} {x : ℝ} (h : AF.Mem p δ a x) :
    Q2.Mem p δ η (Q2.ofAF a) x := by
  obtain ⟨v, hv, hc⟩ := h
  exact ⟨v, 0, 0, hv, B.mem_zero' p, B.mem_zero' p, by simpa [Q2.ofAF] using hc⟩

end H16Num
