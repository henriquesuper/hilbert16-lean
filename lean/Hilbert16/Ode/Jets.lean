/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Num.BallExpr
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Forall2

/-!
# Taylor jets of a planar quadratic field, generic over the arithmetic (milestone M2)

For the quadratic field
  `ẋ = a₁x + a₂y + a₃x² + a₄xy + a₅y²`, `ẏ = b₁x + b₂y + b₃x² + b₄xy + b₅y²`,
the Taylor coefficients `x_k, y_k` of the solution through `(x₀, y₀)` obey
  `x_{k+1} = (a₁x_k + a₂y_k + a₃(x·x)_k + a₄(x·y)_k + a₅(y·y)_k) / (k+1)`
(and similarly for `y`), where `(u·v)_k = ∑_{i ≤ k} u_i v_{k-i}` (Cauchy product).

The recurrence is written **once**, over an abstract arithmetic `Ar α` (zero, add, mul,
division by a natural). It is instantiated with
* `realAr : Ar ℝ` — the specification (`rx`, `ry` below), and
* `ballAr p : Ar B` — the kernel computation with balls.

`jets_rel` proves that ball jets enclose real jets whenever the inputs do.
Its proof is a "free theorem": each primitive is sound (`B.mem_*`).
-/

namespace H16Num

/-- An abstract arithmetic. -/
structure Ar (α : Type) where
  zero : α
  add : α → α → α
  mul : α → α → α
  divN : α → ℕ → α

/-- Coefficients of a planar quadratic field. -/
structure QF (α : Type) where
  a₁ : α
  a₂ : α
  a₃ : α
  a₄ : α
  a₅ : α
  b₁ : α
  b₂ : α
  b₃ : α
  b₄ : α
  b₅ : α

namespace Ar

variable {α : Type} (A : Ar α)

/-- `c₁u + c₂v + c₃w₁ + c₄w₂ + c₅w₃`. -/
def row (c₁ c₂ c₃ c₄ c₅ u v w₁ w₂ w₃ : α) : α :=
  A.add (A.add (A.add (A.add (A.mul c₁ u) (A.mul c₂ v)) (A.mul c₃ w₁)) (A.mul c₄ w₂)) (A.mul c₅ w₃)

/-- Cauchy product coefficient `∑_{i ≤ k} xs_i ys_{k-i}`. -/
def conv (xs ys : List α) (k : ℕ) : α :=
  (List.range (k + 1)).foldl
    (fun acc i => A.add acc (A.mul (xs.getD i A.zero) (ys.getD (k - i) A.zero))) A.zero

/-- The next Taylor coefficient pair, from the first `k + 1` coefficients. -/
def next (Q : QF α) (xs ys : List α) (k : ℕ) : α × α :=
  let xk := xs.getD k A.zero
  let yk := ys.getD k A.zero
  let xx := A.conv xs xs k
  let xy := A.conv xs ys k
  let yy := A.conv ys ys k
  (A.divN (A.row Q.a₁ Q.a₂ Q.a₃ Q.a₄ Q.a₅ xk yk xx xy yy) (k + 1),
   A.divN (A.row Q.b₁ Q.b₂ Q.b₃ Q.b₄ Q.b₅ xk yk xx xy yy) (k + 1))

/-- The lists of Taylor coefficients `x₀ … x_k`, `y₀ … y_k`. -/
def jets (Q : QF α) (x₀ y₀ : α) : ℕ → List α × List α
  | 0 => ([x₀], [y₀])
  | k + 1 =>
    let J := jets Q x₀ y₀ k
    let n := A.next Q J.1 J.2 k
    (J.1 ++ [n.1], J.2 ++ [n.2])

/-- Horner evaluation `∑ cs_k h^k`. -/
def horner (cs : List α) (h : α) : α := cs.foldr (fun c acc => A.add c (A.mul acc h)) A.zero

lemma jets_length (Q : QF α) (x₀ y₀ : α) :
    ∀ k, (A.jets Q x₀ y₀ k).1.length = k + 1 ∧ (A.jets Q x₀ y₀ k).2.length = k + 1
  | 0 => by simp [jets]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := jets_length Q x₀ y₀ k
    simp [jets, h1, h2]

lemma jets_prefix (Q : QF α) (x₀ y₀ : α) (d : α) :
    ∀ k, ∀ i ≤ k, (A.jets Q x₀ y₀ k).1.getD i d = (A.jets Q x₀ y₀ i).1.getD i d ∧
      (A.jets Q x₀ y₀ k).2.getD i d = (A.jets Q x₀ y₀ i).2.getD i d
  | 0 => fun i hi => by obtain rfl : i = 0 := by omega
                        exact ⟨rfl, rfl⟩
  | k + 1 => fun i hi => by
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · obtain ⟨l1, l2⟩ := A.jets_length Q x₀ y₀ k
      obtain ⟨e1, e2⟩ := jets_prefix Q x₀ y₀ d k i (by omega)
      refine ⟨?_, ?_⟩
      · simp only [jets]
        rw [List.getD_append _ _ _ _ (by omega)]; exact e1
      · simp only [jets]
        rw [List.getD_append _ _ _ _ (by omega)]; exact e2
    · obtain rfl : i = k + 1 := by omega
      exact ⟨rfl, rfl⟩

/-- `k`-th `x`-coefficient. -/
def jx (Q : QF α) (x₀ y₀ : α) (k : ℕ) : α := (A.jets Q x₀ y₀ k).1.getD k A.zero
/-- `k`-th `y`-coefficient. -/
def jy (Q : QF α) (x₀ y₀ : α) (k : ℕ) : α := (A.jets Q x₀ y₀ k).2.getD k A.zero

lemma jets_getD (Q : QF α) (x₀ y₀ : α) {k i : ℕ} (hi : i ≤ k) :
    (A.jets Q x₀ y₀ k).1.getD i A.zero = A.jx Q x₀ y₀ i ∧
      (A.jets Q x₀ y₀ k).2.getD i A.zero = A.jy Q x₀ y₀ i :=
  A.jets_prefix Q x₀ y₀ A.zero k i hi

lemma jx_succ (Q : QF α) (x₀ y₀ : α) (k : ℕ) :
    A.jx Q x₀ y₀ (k + 1) = (A.next Q (A.jets Q x₀ y₀ k).1 (A.jets Q x₀ y₀ k).2 k).1 := by
  obtain ⟨l1, -⟩ := A.jets_length Q x₀ y₀ k
  simp only [jx, jets]
  rw [List.getD_eq_getElem _ _ (by simp [l1])]
  simp [l1]

lemma jy_succ (Q : QF α) (x₀ y₀ : α) (k : ℕ) :
    A.jy Q x₀ y₀ (k + 1) = (A.next Q (A.jets Q x₀ y₀ k).1 (A.jets Q x₀ y₀ k).2 k).2 := by
  obtain ⟨-, l2⟩ := A.jets_length Q x₀ y₀ k
  simp only [jy, jets]
  rw [List.getD_eq_getElem _ _ (by simp [l2])]
  simp [l2]

end Ar

/-! ### The real instance: specification -/

/-- Real arithmetic. -/
noncomputable def realAr : Ar ℝ := ⟨0, (· + ·), (· * ·), fun x n => x / n⟩

lemma foldl_range_add (g : ℕ → ℝ) (c : ℝ) :
    ∀ n, (List.range n).foldl (fun acc i => acc + g i) c = c + ∑ i ∈ Finset.range n, g i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_range_add g c n, Finset.sum_range_succ]
    simp [add_assoc]

lemma realAr_conv (xs ys : List ℝ) (k : ℕ) :
    realAr.conv xs ys k = ∑ i ∈ Finset.range (k + 1), xs.getD i 0 * ys.getD (k - i) 0 := by
  have := foldl_range_add (fun i => xs.getD i 0 * ys.getD (k - i) 0) 0 (k + 1)
  simpa [Ar.conv, realAr] using this

/-- Real Taylor coefficients of the field `Q` at the point `q`. -/
noncomputable def rx (Q : QF ℝ) (q : ℝ × ℝ) (k : ℕ) : ℝ := realAr.jx Q q.1 q.2 k
noncomputable def ry (Q : QF ℝ) (q : ℝ × ℝ) (k : ℕ) : ℝ := realAr.jy Q q.1 q.2 k

/-- Cauchy product of two coefficient sequences. -/
noncomputable def cprod (u v : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range (k + 1), u i * v (k - i)

/-- Real row. -/
lemma realAr_row (c₁ c₂ c₃ c₄ c₅ u v w₁ w₂ w₃ : ℝ) :
    realAr.row c₁ c₂ c₃ c₄ c₅ u v w₁ w₂ w₃ = c₁ * u + c₂ * v + c₃ * w₁ + c₄ * w₂ + c₅ * w₃ := rfl

lemma conv_jets (Q : QF ℝ) (q : ℝ × ℝ) (k : ℕ) (s₁ s₂ : Bool) :
    realAr.conv (if s₁ then (realAr.jets Q q.1 q.2 k).1 else (realAr.jets Q q.1 q.2 k).2)
      (if s₂ then (realAr.jets Q q.1 q.2 k).1 else (realAr.jets Q q.1 q.2 k).2) k =
    cprod (if s₁ then rx Q q else ry Q q) (if s₂ then rx Q q else ry Q q) k := by
  rw [realAr_conv, cprod]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e1 := realAr.jets_getD Q q.1 q.2 hi'
  have e2 := realAr.jets_getD Q q.1 q.2 (Nat.sub_le k i)
  cases s₁ <;> cases s₂ <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    simp only [realAr] at e1 e2 ⊢ <;> rw [e1.1, e1.2, e2.1, e2.2] at * <;> rfl

/-- **Recurrence for the real coefficients** (`x`). -/
theorem rx_succ (Q : QF ℝ) (q : ℝ × ℝ) (k : ℕ) :
    rx Q q (k + 1) = (Q.a₁ * rx Q q k + Q.a₂ * ry Q q k + Q.a₃ * cprod (rx Q q) (rx Q q) k +
      Q.a₄ * cprod (rx Q q) (ry Q q) k + Q.a₅ * cprod (ry Q q) (ry Q q) k) / (k + 1) := by
  have h11 := conv_jets Q q k true true
  have h12 := conv_jets Q q k true false
  have h22 := conv_jets Q q k false false
  simp only [ite_true, ite_false, Bool.false_eq_true] at h11 h12 h22
  have e := realAr.jets_getD Q q.1 q.2 (le_refl k)
  rw [rx, Ar.jx_succ]
  simp only [Ar.next, realAr_row]
  rw [h11, h12, h22, e.1, e.2]
  simp [realAr, rx, ry]

/-- **Recurrence for the real coefficients** (`y`). -/
theorem ry_succ (Q : QF ℝ) (q : ℝ × ℝ) (k : ℕ) :
    ry Q q (k + 1) = (Q.b₁ * rx Q q k + Q.b₂ * ry Q q k + Q.b₃ * cprod (rx Q q) (rx Q q) k +
      Q.b₄ * cprod (rx Q q) (ry Q q) k + Q.b₅ * cprod (ry Q q) (ry Q q) k) / (k + 1) := by
  have h11 := conv_jets Q q k true true
  have h12 := conv_jets Q q k true false
  have h22 := conv_jets Q q k false false
  simp only [ite_true, ite_false, Bool.false_eq_true] at h11 h12 h22
  have e := realAr.jets_getD Q q.1 q.2 (le_refl k)
  rw [ry, Ar.jy_succ]
  simp only [Ar.next, realAr_row]
  rw [h11, h12, h22, e.1, e.2]
  simp [realAr, rx, ry]

theorem rx_zero (Q : QF ℝ) (q : ℝ × ℝ) : rx Q q 0 = q.1 := rfl
theorem ry_zero (Q : QF ℝ) (q : ℝ × ℝ) : ry Q q 0 = q.2 := rfl

/-- The vector field itself. -/
def QF.field (Q : QF ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (Q.a₁ * q.1 + Q.a₂ * q.2 + Q.a₃ * (q.1 * q.1) + Q.a₄ * (q.1 * q.2) + Q.a₅ * (q.2 * q.2),
   Q.b₁ * q.1 + Q.b₂ * q.2 + Q.b₃ * (q.1 * q.1) + Q.b₄ * (q.1 * q.2) + Q.b₅ * (q.2 * q.2))

theorem rx_one (Q : QF ℝ) (q : ℝ × ℝ) : rx Q q 1 = (Q.field q).1 := by
  rw [rx_succ]; simp [cprod, rx_zero, ry_zero, QF.field]

theorem ry_one (Q : QF ℝ) (q : ℝ × ℝ) : ry Q q 1 = (Q.field q).2 := by
  rw [ry_succ]; simp [cprod, rx_zero, ry_zero, QF.field]

/-- Real Horner = power sum. -/
theorem realAr_horner (h : ℝ) :
    ∀ cs : List ℝ, realAr.horner cs h = ∑ k ∈ Finset.range cs.length, cs.getD k 0 * h ^ k
  | [] => by simp [Ar.horner, realAr]
  | c :: cs => by
    have ih := realAr_horner h cs
    simp only [Ar.horner, List.foldr_cons] at ih ⊢
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [realAr] at ih ⊢
    rw [ih, Finset.sum_mul]
    simp [pow_succ, mul_comm, mul_assoc, add_comm]

/-- The Taylor polynomial of order `N` at `q`, evaluated at `h`. -/
theorem horner_jets (Q : QF ℝ) (q : ℝ × ℝ) (N : ℕ) (h : ℝ) :
    realAr.horner (realAr.jets Q q.1 q.2 N).1 h = ∑ k ∈ Finset.range (N + 1), rx Q q k * h ^ k ∧
    realAr.horner (realAr.jets Q q.1 q.2 N).2 h = ∑ k ∈ Finset.range (N + 1), ry Q q k * h ^ k := by
  obtain ⟨l1, l2⟩ := realAr.jets_length Q q.1 q.2 N
  rw [realAr_horner, realAr_horner, l1, l2]
  constructor <;> refine Finset.sum_congr rfl fun k hk => ?_ <;>
    have e := realAr.jets_getD Q q.1 q.2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  · exact congrArg (· * h ^ k) e.1
  · exact congrArg (· * h ^ k) e.2

/-! ### Ball instance and enclosure (free theorem) -/

/-- Ball arithmetic at precision `p`. -/
def ballAr (p : ℕ) : Ar B := ⟨⟨false, 0, 0⟩, B.add, B.mul p, B.divNat⟩

/-- Ball coefficients enclose real coefficients. -/
def QF.Encl (p : ℕ) (QB : QF B) (Q : QF ℝ) : Prop :=
  B.Mem p QB.a₁ Q.a₁ ∧ B.Mem p QB.a₂ Q.a₂ ∧ B.Mem p QB.a₃ Q.a₃ ∧ B.Mem p QB.a₄ Q.a₄ ∧
  B.Mem p QB.a₅ Q.a₅ ∧ B.Mem p QB.b₁ Q.b₁ ∧ B.Mem p QB.b₂ Q.b₂ ∧ B.Mem p QB.b₃ Q.b₃ ∧
  B.Mem p QB.b₄ Q.b₄ ∧ B.Mem p QB.b₅ Q.b₅

lemma mem_zero (p : ℕ) : B.Mem p (ballAr p).zero (realAr.zero) := by
  simp [B.Mem, ballAr, realAr, val, zval]

lemma mem_getD {p : ℕ} {Bs : List B} {rs : List ℝ}
    (h : List.Forall₂ (fun b x => B.Mem p b x) Bs rs) (i : ℕ) :
    B.Mem p (Bs.getD i (ballAr p).zero) (rs.getD i realAr.zero) := IExpr.getD_memB h i

lemma foldl_rel {β γ δ : Type} (R : β → γ → Prop) (f : β → δ → β) (g : γ → δ → γ)
    (hfg : ∀ a b i, R a b → R (f a i) (g b i)) :
    ∀ (l : List δ) (a : β) (b : γ), R a b → R (l.foldl f a) (l.foldl g b)
  | [], _, _, h => h
  | i :: l, a, b, h => foldl_rel R f g hfg l _ _ (hfg a b i h)

lemma conv_rel {p : ℕ} {Xs Ys : List B} {xs ys : List ℝ}
    (hx : List.Forall₂ (fun b x => B.Mem p b x) Xs xs)
    (hy : List.Forall₂ (fun b x => B.Mem p b x) Ys ys) (k : ℕ) :
    B.Mem p ((ballAr p).conv Xs Ys k) (realAr.conv xs ys k) := by
  unfold Ar.conv
  refine foldl_rel (fun b x => B.Mem p b x) _ _ (fun a b i h => ?_) _ _ _ (mem_zero p)
  exact B.mem_add p h (B.mem_mul p (mem_getD hx i) (mem_getD hy (k - i)))

lemma row_rel {p : ℕ} {c₁ c₂ c₃ c₄ c₅ u v w₁ w₂ w₃ : B} {c₁' c₂' c₃' c₄' c₅' u' v' w₁' w₂' w₃' : ℝ}
    (h₁ : B.Mem p c₁ c₁') (h₂ : B.Mem p c₂ c₂') (h₃ : B.Mem p c₃ c₃') (h₄ : B.Mem p c₄ c₄')
    (h₅ : B.Mem p c₅ c₅') (hu : B.Mem p u u') (hv : B.Mem p v v') (hw₁ : B.Mem p w₁ w₁')
    (hw₂ : B.Mem p w₂ w₂') (hw₃ : B.Mem p w₃ w₃') :
    B.Mem p ((ballAr p).row c₁ c₂ c₃ c₄ c₅ u v w₁ w₂ w₃)
      (realAr.row c₁' c₂' c₃' c₄' c₅' u' v' w₁' w₂' w₃') := by
  have m := fun {a b : B} {x y : ℝ} (ha : B.Mem p a x) (hb : B.Mem p b y) => B.mem_mul p ha hb
  have s := fun {a b : B} {x y : ℝ} (ha : B.Mem p a x) (hb : B.Mem p b y) => B.mem_add p ha hb
  exact s (s (s (s (m h₁ hu) (m h₂ hv)) (m h₃ hw₁)) (m h₄ hw₂)) (m h₅ hw₃)

/-- **Ball jets enclose real jets.** -/
theorem jets_rel {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {X Y : B} {x y : ℝ}
    (hx : B.Mem p X x) (hy : B.Mem p Y y) :
    ∀ k, List.Forall₂ (fun b x => B.Mem p b x) ((ballAr p).jets QB X Y k).1
        (realAr.jets Q x y k).1 ∧
      List.Forall₂ (fun b x => B.Mem p b x) ((ballAr p).jets QB X Y k).2 (realAr.jets Q x y k).2
  | 0 => ⟨.cons hx .nil, .cons hy .nil⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := jets_rel hQ hx hy k
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := hQ
    have gx := mem_getD h1 k
    have gy := mem_getD h2 k
    have cxx := conv_rel h1 h1 k
    have cxy := conv_rel h1 h2 k
    have cyy := conv_rel h2 h2 k
    have r1 := row_rel q1 q2 q3 q4 q5 gx gy cxx cxy cyy
    have r2 := row_rel q6 q7 q8 q9 q10 gx gy cxx cxy cyy
    refine ⟨List.rel_append h1 (.cons ?_ .nil), List.rel_append h2 (.cons ?_ .nil)⟩
    · exact B.mem_divNat p (k + 1) r1
    · exact B.mem_divNat p (k + 1) r2

/-- Ball Horner encloses real Horner. -/
theorem horner_rel {p : ℕ} {H : B} {h : ℝ} (hh : B.Mem p H h) :
    ∀ {Cs : List B} {cs : List ℝ}, List.Forall₂ (fun b x => B.Mem p b x) Cs cs →
      B.Mem p ((ballAr p).horner Cs H) (realAr.horner cs h)
  | [], [], .nil => mem_zero p
  | _ :: _, _ :: _, .cons hc hcs => by
    simp only [Ar.horner, List.foldr_cons]
    exact B.mem_add p hc (B.mem_mul p (horner_rel hh hcs) hh)

end H16Num
