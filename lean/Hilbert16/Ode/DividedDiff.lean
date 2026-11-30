/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.Affine

/-!
# Divided differences of two solutions (milestone M5, foundations)

For two solutions `Γ₁, Γ₂` of a planar quadratic field and `ε ≠ 0`, put

  `m = (Γ₁ + Γ₂)/2`,  `D = (Γ₂ − Γ₁)/ε`.

Then `(m, D)` is a solution of a quadratic field in `ℝ⁴` whose coefficients involve only the
original ones and `κ = ε²/4`.  Instead of building 4-dimensional jets, we observe that the map
`(v₁, v₂) ↦ ((v₁+v₂)/2, (v₂−v₁)/ε)` is a ring isomorphism from `ℝ × ℝ` (componentwise) to the
ring `ℝ²` with product `(m, D)(m', D') = (m m' + κ D D', m D' + D m')`.  Hence the **ball version
of that ring** (`kAr p K`, `K ∋ ε²/4`) computes enclosures of the *mid-point and divided-difference
Taylor coefficients* of the two real solutions, at any order, without ever forming `Γ₂ − Γ₁`
(which would lose all relative precision).

* `Ar.Sound2`, `Ar.jets_rel2`, `Ar.horner_rel2`: jets/Horner preserved by any relation between two
  arithmetics (generalises `Ar.jets_relG`, whose target is `realAr`).
* `pairAr`, `pairAr_fst`, `pairAr_snd`: componentwise arithmetic on `ℝ × ℝ`; its jets are the pair
  of the real jets.
* `kAr`, `KP.Mem`, `kAr_sound`: the κ-ring of balls and its soundness.
* `kAr_jx`, `kAr_jy`: **divided-difference jets** —
  `KP.Mem p ε (jx …) (rx Q q₁ k, rx Q q₂ k)`, i.e. the ball pair contains the midpoint and the
  divided difference of the `k`-th Taylor coefficients at `q₁` and `q₂`.
* `QF.field_divDiff`: the divided-difference ODE identity
  `(F(q₂) − F(q₁))/ε = DF(m)·D` (exact, `F` quadratic), and `hasDerivAt_divDiff`.
* `DDOn`, `DDOn.glue`, `DDOn.of_cuts`: divided-difference bounds on adjacent intervals glue; so the
  `divDiff` field of `BracketCert` reduces to bounds on each segment of a subdivision.
-/

open Set

namespace H16Num

/-! ### Relations between two arithmetics -/

/-- `R` relates arithmetic `A` to arithmetic `A'`. -/
structure Ar.Sound2 {α β : Type} (A : Ar α) (A' : Ar β) (R : α → β → Prop) : Prop where
  zero : R A.zero A'.zero
  add : ∀ {a b : α} {x y : β}, R a x → R b y → R (A.add a b) (A'.add x y)
  mul : ∀ {a b : α} {x y : β}, R a x → R b y → R (A.mul a b) (A'.mul x y)
  divN : ∀ {a : α} {x : β} (k : ℕ), R a x → R (A.divN a k) (A'.divN x k)

/-- Coefficientwise relation of quadratic fields. -/
def QF.Rel {α β : Type} (R : α → β → Prop) (QA : QF α) (Q : QF β) : Prop :=
  R QA.a₁ Q.a₁ ∧ R QA.a₂ Q.a₂ ∧ R QA.a₃ Q.a₃ ∧ R QA.a₄ Q.a₄ ∧ R QA.a₅ Q.a₅ ∧
  R QA.b₁ Q.b₁ ∧ R QA.b₂ Q.b₂ ∧ R QA.b₃ Q.b₃ ∧ R QA.b₄ Q.b₄ ∧ R QA.b₅ Q.b₅

namespace Ar

variable {α β : Type} {A : Ar α} {A' : Ar β} {R : α → β → Prop}

lemma getD_rel2 (hS : Sound2 A A' R) :
    ∀ {Bs : List α} {rs : List β}, List.Forall₂ R Bs rs → ∀ i,
      R (Bs.getD i A.zero) (rs.getD i A'.zero)
  | [], [], .nil, i => by simpa using hS.zero
  | _ :: _, _ :: _, .cons h _, 0 => by simpa using h
  | _ :: _, _ :: _, .cons _ hs, i + 1 => by simpa using getD_rel2 hS hs i

lemma conv_rel2 (hS : Sound2 A A' R) {Xs Ys : List α} {xs ys : List β}
    (hx : List.Forall₂ R Xs xs) (hy : List.Forall₂ R Ys ys) (k : ℕ) :
    R (A.conv Xs Ys k) (A'.conv xs ys k) := by
  unfold Ar.conv
  exact foldl_rel R _ _ (fun a b i h =>
    hS.add h (hS.mul (getD_rel2 hS hx i) (getD_rel2 hS hy (k - i)))) _ _ _ hS.zero

lemma row_rel2 (hS : Sound2 A A' R) {c₁ c₂ c₃ c₄ c₅ u v w₁ w₂ w₃ : α}
    {c₁' c₂' c₃' c₄' c₅' u' v' w₁' w₂' w₃' : β}
    (h₁ : R c₁ c₁') (h₂ : R c₂ c₂') (h₃ : R c₃ c₃') (h₄ : R c₄ c₄') (h₅ : R c₅ c₅')
    (hu : R u u') (hv : R v v') (hw₁ : R w₁ w₁') (hw₂ : R w₂ w₂') (hw₃ : R w₃ w₃') :
    R (A.row c₁ c₂ c₃ c₄ c₅ u v w₁ w₂ w₃) (A'.row c₁' c₂' c₃' c₄' c₅' u' v' w₁' w₂' w₃') :=
  hS.add (hS.add (hS.add (hS.add (hS.mul h₁ hu) (hS.mul h₂ hv)) (hS.mul h₃ hw₁))
    (hS.mul h₄ hw₂)) (hS.mul h₅ hw₃)

/-- **Jets are preserved by any relation between arithmetics.** -/
theorem jets_rel2 (hS : Sound2 A A' R) {QA : QF α} {Q : QF β} (hQ : QF.Rel R QA Q) {X Y : α}
    {x y : β} (hx : R X x) (hy : R Y y) :
    ∀ k, List.Forall₂ R (A.jets QA X Y k).1 (A'.jets Q x y k).1 ∧
      List.Forall₂ R (A.jets QA X Y k).2 (A'.jets Q x y k).2
  | 0 => ⟨.cons hx .nil, .cons hy .nil⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := jets_rel2 hS hQ hx hy k
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := hQ
    have gx := getD_rel2 hS h1 k
    have gy := getD_rel2 hS h2 k
    have cxx := conv_rel2 hS h1 h1 k
    have cxy := conv_rel2 hS h1 h2 k
    have cyy := conv_rel2 hS h2 h2 k
    have r1 := row_rel2 hS q1 q2 q3 q4 q5 gx gy cxx cxy cyy
    have r2 := row_rel2 hS q6 q7 q8 q9 q10 gx gy cxx cxy cyy
    exact ⟨List.rel_append h1 (.cons (hS.divN (k + 1) r1) .nil),
      List.rel_append h2 (.cons (hS.divN (k + 1) r2) .nil)⟩

theorem jx_rel2 (hS : Sound2 A A' R) {QA : QF α} {Q : QF β} (hQ : QF.Rel R QA Q) {X Y : α}
    {x y : β} (hx : R X x) (hy : R Y y) (k : ℕ) :
    R (A.jx QA X Y k) (A'.jx Q x y k) ∧ R (A.jy QA X Y k) (A'.jy Q x y k) :=
  ⟨getD_rel2 hS (jets_rel2 hS hQ hx hy k).1 k, getD_rel2 hS (jets_rel2 hS hQ hx hy k).2 k⟩

/-- **Horner sums are preserved by any relation between arithmetics.** -/
theorem horner_rel2 (hS : Sound2 A A' R) {H : α} {h : β} (hh : R H h) :
    ∀ {Cs : List α} {cs : List β}, List.Forall₂ R Cs cs → R (A.horner Cs H) (A'.horner cs h)
  | [], [], .nil => by simpa [Ar.horner] using hS.zero
  | _ :: _, _ :: _, .cons hc hcs => by
    simp only [Ar.horner, List.foldr_cons]
    exact hS.add hc (hS.mul (horner_rel2 hS hh hcs) hh)

end Ar

/-! ### Componentwise pairs of reals -/

/-- Componentwise arithmetic on `ℝ × ℝ` (two real computations side by side). -/
noncomputable def pairAr : Ar (ℝ × ℝ) :=
  ⟨(0, 0), fun a b => (a.1 + b.1, a.2 + b.2), fun a b => (a.1 * b.1, a.2 * b.2),
   fun a k => (a.1 / k, a.2 / k)⟩

/-- A real field, duplicated. -/
def QF.dup (Q : QF ℝ) : QF (ℝ × ℝ) :=
  ⟨(Q.a₁, Q.a₁), (Q.a₂, Q.a₂), (Q.a₃, Q.a₃), (Q.a₄, Q.a₄), (Q.a₅, Q.a₅),
   (Q.b₁, Q.b₁), (Q.b₂, Q.b₂), (Q.b₃, Q.b₃), (Q.b₄, Q.b₄), (Q.b₅, Q.b₅)⟩

theorem pairAr_fst : Ar.Sound2 pairAr realAr (fun a x => a.1 = x) where
  zero := rfl
  add := by rintro a b x y rfl rfl; rfl
  mul := by rintro a b x y rfl rfl; rfl
  divN := by rintro a x k rfl; rfl

theorem pairAr_snd : Ar.Sound2 pairAr realAr (fun a x => a.2 = x) where
  zero := rfl
  add := by rintro a b x y rfl rfl; rfl
  mul := by rintro a b x y rfl rfl; rfl
  divN := by rintro a x k rfl; rfl

lemma QF.dup_fst (Q : QF ℝ) : QF.Rel (fun a x => a.1 = x) Q.dup Q :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma QF.dup_snd (Q : QF ℝ) : QF.Rel (fun a x => a.2 = x) Q.dup Q :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The pair computation is the two real computations. -/
theorem pairAr_jx (Q : QF ℝ) (q₁ q₂ : ℝ × ℝ) (k : ℕ) :
    pairAr.jx Q.dup (q₁.1, q₂.1) (q₁.2, q₂.2) k = (rx Q q₁ k, rx Q q₂ k) ∧
    pairAr.jy Q.dup (q₁.1, q₂.1) (q₁.2, q₂.2) k = (ry Q q₁ k, ry Q q₂ k) := by
  obtain ⟨a1, b1⟩ := Ar.jx_rel2 pairAr_fst (QF.dup_fst Q)
    (X := (q₁.1, q₂.1)) (Y := (q₁.2, q₂.2)) (x := q₁.1) (y := q₁.2) rfl rfl k
  obtain ⟨a2, b2⟩ := Ar.jx_rel2 pairAr_snd (QF.dup_snd Q)
    (X := (q₁.1, q₂.1)) (Y := (q₁.2, q₂.2)) (x := q₂.1) (y := q₂.2) rfl rfl k
  exact ⟨Prod.ext a1 a2, Prod.ext b1 b2⟩

/-! ### The κ-ring of balls -/

/-- Ball arithmetic on (midpoint, divided difference) pairs; `K` must contain `κ = ε²/4`. -/
def kAr (p : ℕ) (K : B) : Ar (B × B) where
  zero := (⟨false, 0, 0⟩, ⟨false, 0, 0⟩)
  add a b := (B.add a.1 b.1, B.add a.2 b.2)
  mul a b := (B.add (B.mul p a.1 b.1) (B.mul p K (B.mul p a.2 b.2)),
              B.add (B.mul p a.1 b.2) (B.mul p a.2 b.1))
  divN a k := (B.divNat a.1 k, B.divNat a.2 k)

/-- `a` encloses the midpoint and the `ε`-divided difference of the pair `v`. -/
def KP.Mem (p : ℕ) (ε : ℝ) (a : B × B) (v : ℝ × ℝ) : Prop :=
  B.Mem p a.1 ((v.1 + v.2) / 2) ∧ B.Mem p a.2 ((v.2 - v.1) / ε)

/-- **Soundness of the κ-ring.** -/
theorem kAr_sound (p : ℕ) {K : B} {ε : ℝ} (hε : ε ≠ 0) (hK : B.Mem p K (ε ^ 2 / 4)) :
    Ar.Sound2 (kAr p K) pairAr (KP.Mem p ε) where
  zero := by
    refine ⟨?_, ?_⟩ <;> simpa [kAr, pairAr] using B.mem_zero' p
  add := by
    rintro a b x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · have e : (x.1 + y.1 + (x.2 + y.2)) / 2 = (x.1 + x.2) / 2 + (y.1 + y.2) / 2 := by ring
      change B.Mem p (B.add a.1 b.1) ((x.1 + y.1 + (x.2 + y.2)) / 2)
      rw [e]; exact B.mem_add p h1 h3
    · have e : (x.2 + y.2 - (x.1 + y.1)) / ε = (x.2 - x.1) / ε + (y.2 - y.1) / ε := by ring
      change B.Mem p (B.add a.2 b.2) ((x.2 + y.2 - (x.1 + y.1)) / ε)
      rw [e]; exact B.mem_add p h2 h4
  mul := by
    rintro a b x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · have e : (x.1 * y.1 + x.2 * y.2) / 2 = (x.1 + x.2) / 2 * ((y.1 + y.2) / 2) +
          ε ^ 2 / 4 * ((x.2 - x.1) / ε * ((y.2 - y.1) / ε)) := by field_simp; ring
      change B.Mem p (B.add (B.mul p a.1 b.1) (B.mul p K (B.mul p a.2 b.2)))
        ((x.1 * y.1 + x.2 * y.2) / 2)
      rw [e]; exact B.mem_add p (B.mem_mul p h1 h3) (B.mem_mul p hK (B.mem_mul p h2 h4))
    · have e : (x.2 * y.2 - x.1 * y.1) / ε = (x.1 + x.2) / 2 * ((y.2 - y.1) / ε) +
          (x.2 - x.1) / ε * ((y.1 + y.2) / 2) := by field_simp; ring
      change B.Mem p (B.add (B.mul p a.1 b.2) (B.mul p a.2 b.1)) ((x.2 * y.2 - x.1 * y.1) / ε)
      rw [e]; exact B.mem_add p (B.mem_mul p h1 h4) (B.mem_mul p h2 h3)
  divN := by
    rintro a x k ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have e : (x.1 / k + x.2 / k) / 2 = (x.1 + x.2) / 2 / k := by ring
      change B.Mem p (B.divNat a.1 k) ((x.1 / k + x.2 / k) / 2); rw [e]; exact B.mem_divNat p k h1
    · have e : (x.2 / k - x.1 / k) / ε = (x.2 - x.1) / ε / k := by ring
      change B.Mem p (B.divNat a.2 k) ((x.2 / k - x.1 / k) / ε); rw [e]; exact B.mem_divNat p k h2

/-- A ball field as a κ-ring field (coefficients are constants: divided difference `0`). -/
def QF.toK (QB : QF B) : QF (B × B) :=
  ⟨(QB.a₁, ⟨false, 0, 0⟩), (QB.a₂, ⟨false, 0, 0⟩), (QB.a₃, ⟨false, 0, 0⟩), (QB.a₄, ⟨false, 0, 0⟩),
   (QB.a₅, ⟨false, 0, 0⟩), (QB.b₁, ⟨false, 0, 0⟩), (QB.b₂, ⟨false, 0, 0⟩), (QB.b₃, ⟨false, 0, 0⟩),
   (QB.b₄, ⟨false, 0, 0⟩), (QB.b₅, ⟨false, 0, 0⟩)⟩

lemma KP.mem_const {p : ℕ} {ε : ℝ} {b : B} {c : ℝ} (h : B.Mem p b c) :
    KP.Mem p ε (b, ⟨false, 0, 0⟩) (c, c) := by
  refine ⟨by simpa using h, by simpa using B.mem_zero' p⟩

lemma QF.toK_rel {p : ℕ} {ε : ℝ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) :
    QF.Rel (KP.Mem p ε) QB.toK Q.dup := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hQ
  exact ⟨KP.mem_const h1, KP.mem_const h2, KP.mem_const h3, KP.mem_const h4, KP.mem_const h5,
    KP.mem_const h6, KP.mem_const h7, KP.mem_const h8, KP.mem_const h9, KP.mem_const h10⟩

/-- **Divided-difference jets.**  If `X, Y` enclose the midpoint and the `ε`-divided difference of
the coordinates of `q₁, q₂`, then the κ-ring jets enclose those of the `k`-th Taylor coefficients
of the two solutions, at every order `k`. -/
theorem kAr_jx {p : ℕ} {K : B} {ε : ℝ} (hε : ε ≠ 0) (hK : B.Mem p K (ε ^ 2 / 4))
    {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {X Y : B × B} {q₁ q₂ : ℝ × ℝ}
    (hX : KP.Mem p ε X (q₁.1, q₂.1)) (hY : KP.Mem p ε Y (q₁.2, q₂.2)) (k : ℕ) :
    KP.Mem p ε ((kAr p K).jx QB.toK X Y k) (rx Q q₁ k, rx Q q₂ k) ∧
    KP.Mem p ε ((kAr p K).jy QB.toK X Y k) (ry Q q₁ k, ry Q q₂ k) := by
  obtain ⟨a, b⟩ := Ar.jx_rel2 (kAr_sound p hε hK) (QF.toK_rel (ε := ε) hQ) hX hY k
  obtain ⟨e1, e2⟩ := pairAr_jx Q q₁ q₂ k
  rw [e1] at a; rw [e2] at b
  exact ⟨a, b⟩

/-! ### The divided-difference ODE -/

/-- **Divided-difference identity** for a quadratic field: with `m = (q₁+q₂)/2`,
`D = (q₂−q₁)/ε`, `(F q₂ − F q₁)/ε = DF(m)·D`. -/
theorem QF.field_divDiff (Q : QF ℝ) {ε : ℝ} (hε : ε ≠ 0) (q₁ q₂ : ℝ × ℝ) :
    let mx := (q₁.1 + q₂.1) / 2
    let my := (q₁.2 + q₂.2) / 2
    let Dx := (q₂.1 - q₁.1) / ε
    let Dy := (q₂.2 - q₁.2) / ε
    ((Q.field q₂).1 - (Q.field q₁).1) / ε =
        Q.a₁ * Dx + Q.a₂ * Dy + Q.a₃ * (2 * mx * Dx) + Q.a₄ * (mx * Dy + Dx * my) +
          Q.a₅ * (2 * my * Dy) ∧
    ((Q.field q₂).2 - (Q.field q₁).2) / ε =
        Q.b₁ * Dx + Q.b₂ * Dy + Q.b₃ * (2 * mx * Dx) + Q.b₄ * (mx * Dy + Dx * my) +
          Q.b₅ * (2 * my * Dy) := by
  simp only [QF.field]
  constructor <;> field_simp <;> ring

/-- The divided difference of two solutions solves the divided-difference ODE. -/
theorem hasDerivAt_divDiff (Q : QF ℝ) {ε : ℝ} {Γ₁ Γ₂ : ℝ → ℝ × ℝ} {t : ℝ}
    (h₁ : HasDerivAt Γ₁ (Q.field (Γ₁ t)) t) (h₂ : HasDerivAt Γ₂ (Q.field (Γ₂ t)) t) :
    HasDerivAt (fun s => ε⁻¹ • (Γ₂ s - Γ₁ s)) (ε⁻¹ • (Q.field (Γ₂ t) - Q.field (Γ₁ t))) t :=
  (h₂.sub h₁).const_smul ε⁻¹

/-! ### Gluing divided-difference bounds -/

/-- Divided differences of `P` on `[a, b]` lie in `[m, M]`. -/
def DDOn (P : ℝ → ℝ) (m M a b : ℝ) : Prop :=
  ∀ y₁ ∈ Icc a b, ∀ y₂ ∈ Icc a b, y₁ < y₂ →
    m * (y₂ - y₁) ≤ P y₂ - P y₁ ∧ P y₂ - P y₁ ≤ M * (y₂ - y₁)

theorem DDOn.glue {P : ℝ → ℝ} {m M a c b : ℝ} (h₁ : DDOn P m M a c) (h₂ : DDOn P m M c b) :
    DDOn P m M a b := by
  intro y₁ hy₁ y₂ hy₂ h
  rcases le_or_gt y₂ c with hc | hc
  · exact h₁ y₁ ⟨hy₁.1, by linarith⟩ y₂ ⟨hy₂.1, hc⟩ h
  rcases le_or_gt c y₁ with hc' | hc'
  · exact h₂ y₁ ⟨hc', hy₁.2⟩ y₂ ⟨by linarith, hy₂.2⟩ h
  obtain ⟨l1, u1⟩ := h₁ y₁ ⟨hy₁.1, hc'.le⟩ c ⟨by linarith [hy₁.1], le_rfl⟩ hc'
  obtain ⟨l2, u2⟩ := h₂ c ⟨le_rfl, by linarith [hy₂.2]⟩ y₂ ⟨hc.le, hy₂.2⟩ hc
  constructor <;> nlinarith

/-- Bounds on every piece of a subdivision `c 0 ≤ c 1 ≤ … ≤ c n` give bounds on `[c 0, c n]`. -/
theorem DDOn.of_cuts {P : ℝ → ℝ} {m M : ℝ} (c : ℕ → ℝ) :
    ∀ n, (∀ i < n, DDOn P m M (c i) (c (i + 1))) → DDOn P m M (c 0) (c n)
  | 0, _ => fun y₁ hy₁ y₂ hy₂ h => absurd h (by linarith [hy₁.1, hy₂.2])
  | n + 1, h => (DDOn.of_cuts c n fun i hi => h i (by omega)).glue (h n (by omega))

end H16Num
