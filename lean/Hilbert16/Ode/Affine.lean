/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.Step

/-!
# Affine forms with one noise symbol (milestone M4)

To push a whole *segment* of initial conditions `{0} × [c − ρ, c + ρ]` through the flow without the
wrapping blow-up of plain balls, every quantity is carried as an **affine form** `(c, s)` (two
balls) meaning `c + s·δ`, where `δ ∈ [−1, 1]` is the (unknown, but *fixed along the whole orbit*)
position of the initial point in the segment:

  `AF.Mem p δ (c, s) x  :↔  ∃ v ∈ s, x − v·δ ∈ c`.

Products put the quadratic term `s₁ s₂ δ²` into the centre ball (via `δ² ∈ [0, 2]`), so first-order
dependence on `δ` is tracked exactly and only second-order terms are wrapped.

* `Ar.Sound A R`: a relation between an arithmetic `A` and the reals preserved by `0, +, ·, /k`.
  `Ar.jets_relG`, `Ar.horner_relG`: generic enclosure of the jets and Horner sums (any `A`).
* `affAr p`: affine-form arithmetic; `affAr_sound`: it is sound for every `|δ| ≤ 1`.
* `AF.hull`: the ball hull of an affine form; `AF.mem_hull`.
-/

namespace H16Num

/-! ### Generic soundness of jets -/

/-- `R` relates `A` to real arithmetic. -/
structure Ar.Sound {α : Type} (A : Ar α) (R : α → ℝ → Prop) : Prop where
  zero : R A.zero 0
  add : ∀ {a b : α} {x y : ℝ}, R a x → R b y → R (A.add a b) (x + y)
  mul : ∀ {a b : α} {x y : ℝ}, R a x → R b y → R (A.mul a b) (x * y)
  divN : ∀ {a : α} {x : ℝ} (k : ℕ), R a x → R (A.divN a k) (x / k)

/-- Coefficientwise relation of quadratic fields. -/
def QF.EnclR {α : Type} (R : α → ℝ → Prop) (QA : QF α) (Q : QF ℝ) : Prop :=
  R QA.a₁ Q.a₁ ∧ R QA.a₂ Q.a₂ ∧ R QA.a₃ Q.a₃ ∧ R QA.a₄ Q.a₄ ∧ R QA.a₅ Q.a₅ ∧
  R QA.b₁ Q.b₁ ∧ R QA.b₂ Q.b₂ ∧ R QA.b₃ Q.b₃ ∧ R QA.b₄ Q.b₄ ∧ R QA.b₅ Q.b₅

namespace Ar

variable {α : Type} {A : Ar α} {R : α → ℝ → Prop}

lemma getD_relG (hS : A.Sound R) :
    ∀ {Bs : List α} {rs : List ℝ}, List.Forall₂ R Bs rs → ∀ i,
      R (Bs.getD i A.zero) (rs.getD i realAr.zero)
  | [], [], .nil, i => by simpa [realAr] using hS.zero
  | _ :: _, _ :: _, .cons h _, 0 => by simpa using h
  | _ :: _, _ :: _, .cons _ hs, i + 1 => by simpa using getD_relG hS hs i

lemma conv_relG (hS : A.Sound R) {Xs Ys : List α} {xs ys : List ℝ}
    (hx : List.Forall₂ R Xs xs) (hy : List.Forall₂ R Ys ys) (k : ℕ) :
    R (A.conv Xs Ys k) (realAr.conv xs ys k) := by
  unfold Ar.conv
  refine foldl_rel R _ _ (fun a b i h => ?_) _ _ _ (by simpa [realAr] using hS.zero)
  exact hS.add h (hS.mul (getD_relG hS hx i) (getD_relG hS hy (k - i)))

lemma row_relG (hS : A.Sound R) {c₁ c₂ c₃ c₄ c₅ u v w₁ w₂ w₃ : α}
    {c₁' c₂' c₃' c₄' c₅' u' v' w₁' w₂' w₃' : ℝ}
    (h₁ : R c₁ c₁') (h₂ : R c₂ c₂') (h₃ : R c₃ c₃') (h₄ : R c₄ c₄') (h₅ : R c₅ c₅')
    (hu : R u u') (hv : R v v') (hw₁ : R w₁ w₁') (hw₂ : R w₂ w₂') (hw₃ : R w₃ w₃') :
    R (A.row c₁ c₂ c₃ c₄ c₅ u v w₁ w₂ w₃) (realAr.row c₁' c₂' c₃' c₄' c₅' u' v' w₁' w₂' w₃') :=
  hS.add (hS.add (hS.add (hS.add (hS.mul h₁ hu) (hS.mul h₂ hv)) (hS.mul h₃ hw₁))
    (hS.mul h₄ hw₂)) (hS.mul h₅ hw₃)

/-- **Generic enclosure of jets.** -/
theorem jets_relG (hS : A.Sound R) {QA : QF α} {Q : QF ℝ} (hQ : QF.EnclR R QA Q) {X Y : α}
    {x y : ℝ} (hx : R X x) (hy : R Y y) :
    ∀ k, List.Forall₂ R (A.jets QA X Y k).1 (realAr.jets Q x y k).1 ∧
      List.Forall₂ R (A.jets QA X Y k).2 (realAr.jets Q x y k).2
  | 0 => ⟨.cons hx .nil, .cons hy .nil⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := jets_relG hS hQ hx hy k
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := hQ
    have gx := getD_relG hS h1 k
    have gy := getD_relG hS h2 k
    have cxx := conv_relG hS h1 h1 k
    have cxy := conv_relG hS h1 h2 k
    have cyy := conv_relG hS h2 h2 k
    have r1 := row_relG hS q1 q2 q3 q4 q5 gx gy cxx cxy cyy
    have r2 := row_relG hS q6 q7 q8 q9 q10 gx gy cxx cxy cyy
    exact ⟨List.rel_append h1 (.cons (hS.divN (k + 1) r1) .nil),
      List.rel_append h2 (.cons (hS.divN (k + 1) r2) .nil)⟩

theorem jetsF_relG (hS : A.Sound R) {QA : QF α} {Q : QF ℝ} (hQ : QF.EnclR R QA Q) {X Y : α}
    {x y : ℝ} (hx : R X x) (hy : R Y y) (k : ℕ) :
    List.Forall₂ R (A.jetsF QA X Y k).1 (realAr.jets Q x y k).1 ∧
      List.Forall₂ R (A.jetsF QA X Y k).2 (realAr.jets Q x y k).2 := by
  rw [Ar.jetsF_eq]; exact jets_relG hS hQ hx hy k

/-- **Generic enclosure of Horner sums.** -/
theorem horner_relG (hS : A.Sound R) {H : α} {h : ℝ} (hh : R H h) :
    ∀ {Cs : List α} {cs : List ℝ}, List.Forall₂ R Cs cs → R (A.horner Cs H) (realAr.horner cs h)
  | [], [], .nil => by simpa [Ar.horner, realAr] using hS.zero
  | _ :: _, _ :: _, .cons hc hcs => by
    simp only [Ar.horner, List.foldr_cons]
    exact hS.add hc (hS.mul (horner_relG hS hh hcs) hh)

end Ar

/-! ### Affine forms -/

/-- `x = c + v·δ` with `c ∈ a.1`, `v ∈ a.2`. -/
def AF.Mem (p : ℕ) (δ : ℝ) (a : B × B) (x : ℝ) : Prop :=
  ∃ v, B.Mem p a.2 v ∧ B.Mem p a.1 (x - v * δ)

/-- The ball `[0, 2]` (it contains `δ²` for `|δ| ≤ 1`). -/
def unitB (p : ℕ) : B := ⟨false, 2 ^ p, 2 ^ p⟩

/-- Affine-form arithmetic at precision `p`. -/
def affAr (p : ℕ) : Ar (B × B) where
  zero := (⟨false, 0, 0⟩, ⟨false, 0, 0⟩)
  add a b := (B.add a.1 b.1, B.add a.2 b.2)
  mul a b := (B.add (B.mul p a.1 b.1) (B.mul p (B.mul p a.2 b.2) (unitB p)),
              B.add (B.mul p a.1 b.2) (B.mul p a.2 b.1))
  divN a k := (B.divNat a.1 k, B.divNat a.2 k)

lemma B.mem_zero' (p : ℕ) : B.Mem p ⟨false, 0, 0⟩ 0 := by simp [B.Mem, val, zval]

lemma mem_unitB (p : ℕ) {δ : ℝ} (hδ : |δ| ≤ 1) : B.Mem p (unitB p) (δ * δ) := by
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  simp only [B.Mem, unitB, val, zval]
  push_cast
  rw [div_self h2.ne']
  have : δ * δ ≤ 1 := by nlinarith [abs_le.mp hδ, abs_nonneg δ, sq_abs δ]
  rw [abs_le]; constructor <;> nlinarith [mul_self_nonneg δ]

theorem affAr_sound (p : ℕ) {δ : ℝ} (hδ : |δ| ≤ 1) : (affAr p).Sound (AF.Mem p δ) where
  zero := ⟨0, B.mem_zero' p, by simpa [affAr] using B.mem_zero' p⟩
  add := by
    rintro a b x y ⟨v₁, hv₁, hc₁⟩ ⟨v₂, hv₂, hc₂⟩
    refine ⟨v₁ + v₂, B.mem_add p hv₁ hv₂, ?_⟩
    have := B.mem_add p hc₁ hc₂
    have e : x + y - (v₁ + v₂) * δ = (x - v₁ * δ) + (y - v₂ * δ) := by ring
    show B.Mem p (B.add a.1 b.1) _
    rw [e]; exact this
  mul := by
    rintro a b x y ⟨v₁, hv₁, hc₁⟩ ⟨v₂, hv₂, hc₂⟩
    refine ⟨(x - v₁ * δ) * v₂ + v₁ * (y - v₂ * δ),
      B.mem_add p (B.mem_mul p hc₁ hv₂) (B.mem_mul p hv₁ hc₂), ?_⟩
    have := B.mem_add p (B.mem_mul p hc₁ hc₂) (B.mem_mul p (B.mem_mul p hv₁ hv₂) (mem_unitB p hδ))
    have e : x * y - ((x - v₁ * δ) * v₂ + v₁ * (y - v₂ * δ)) * δ =
        (x - v₁ * δ) * (y - v₂ * δ) + v₁ * v₂ * (δ * δ) := by ring
    show B.Mem p (B.add (B.mul p a.1 b.1) (B.mul p (B.mul p a.2 b.2) (unitB p))) _
    rw [e]; exact this
  divN := by
    rintro a x k ⟨v, hv, hc⟩
    refine ⟨v / k, B.mem_divNat p k hv, ?_⟩
    have := B.mem_divNat p k hc
    have e : x / k - v / k * δ = (x - v * δ) / k := by ring
    show B.Mem p (B.divNat a.1 k) _
    rw [e]; exact this

/-- A ball as an affine form. -/
def AF.ofB (b : B) : B × B := (b, ⟨false, 0, 0⟩)

lemma AF.mem_ofB {p : ℕ} {δ : ℝ} {b : B} {x : ℝ} (h : B.Mem p b x) : AF.Mem p δ (AF.ofB b) x :=
  ⟨0, B.mem_zero' p, by simpa [AF.ofB] using h⟩

/-- Ball hull `c + [−(|s.m| + s.r), |s.m| + s.r]`. -/
def AF.hull (a : B × B) : B := B.add a.1 ⟨false, 0, a.2.m + a.2.r⟩

lemma AF.mem_hull {p : ℕ} {δ : ℝ} (hδ : |δ| ≤ 1) {a : B × B} {x : ℝ} (h : AF.Mem p δ a x) :
    B.Mem p (AF.hull a) x := by
  obtain ⟨v, hv, hc⟩ := h
  have hb := abs_le_of_mem hv
  have hvd : B.Mem p ⟨false, 0, a.2.m + a.2.r⟩ (v * δ) := by
    simp only [B.Mem, val, zval, Nat.cast_zero, Int.cast_zero, zero_div, sub_zero]
    rw [abs_mul]
    calc |v| * |δ| ≤ |v| * 1 := mul_le_mul_of_nonneg_left hδ (abs_nonneg v)
      _ = |v| := mul_one _
      _ ≤ _ := by simpa using hb
  have := B.mem_add p hc hvd
  simpa [AF.hull] using this

/-- Affine inclusion: centre and slope balls each included. -/
def AF.incl (a b : B × B) : Bool := inclB a.1 0 b.1 && inclB a.2 0 b.2

lemma AF.mem_of_incl {p : ℕ} {δ : ℝ} {a b : B × B} (h : AF.incl a b = true) {x : ℝ}
    (hx : AF.Mem p δ a x) : AF.Mem p δ b x := by
  simp only [AF.incl, Bool.and_eq_true] at h
  obtain ⟨v, hv, hc⟩ := hx
  exact ⟨v, mem_of_inclB h.2 hv (by simp), mem_of_inclB h.1 hc (by simp)⟩

/-- Ball coefficients as affine forms. -/
def QF.toAF (QB : QF B) : QF (B × B) :=
  ⟨AF.ofB QB.a₁, AF.ofB QB.a₂, AF.ofB QB.a₃, AF.ofB QB.a₄, AF.ofB QB.a₅,
   AF.ofB QB.b₁, AF.ofB QB.b₂, AF.ofB QB.b₃, AF.ofB QB.b₄, AF.ofB QB.b₅⟩

lemma QF.toAF_encl {p : ℕ} {δ : ℝ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) :
    QF.EnclR (AF.Mem p δ) QB.toAF Q := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := hQ
  exact ⟨AF.mem_ofB q1, AF.mem_ofB q2, AF.mem_ofB q3, AF.mem_ofB q4, AF.mem_ofB q5,
    AF.mem_ofB q6, AF.mem_ofB q7, AF.mem_ofB q8, AF.mem_ofB q9, AF.mem_ofB q10⟩

end H16Num
