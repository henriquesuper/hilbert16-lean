/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.Jets
import Hilbert16.Poincare

/-!
# Signed permutations of coordinates and conjugated quadratic fields (milestone M6, cycle 4)

A quadratic field `QF` has no constant term, so translations are not available, but a signed
permutation of the coordinates maps a `QF` to a `QF`. Each leg of cycle 4 is integrated in
coordinates `u = (s₁ z_j, s₂ z_{1−j})` in which the target section is a level of `u₁` and `u₁`
decreases through it (spec: `notes/c4_measure.md` §4.9, `notes/c4_design.md` §3.3).

* `SPerm` (`swap`, `n₁`, `n₂`): `u = (s₁ x, s₂ y)` if `swap = false`, `u = (s₁ y, s₂ x)` if
  `swap = true`, with `sᵢ = −1` iff `nᵢ`. `SPerm.app`, `SPerm.inv`, `SPerm.clm`.
* `QF.conjG neg σ Q`: the coefficients of the conjugated field, generic in the coefficient type
  (only permutations and `neg`), so it serves both `QF ℝ` (`QF.conj`) and the ball coefficients
  `QF B` (`QF.conjB`) that the checkers take.
* `QF.conj_field`: `(Q.conj σ).field (σ z) = σ (Q.field z)` (by `ring`, case by case).
* `IsIntegralCurveOn.conj` / `IsIntegralCurveOn.of_conj`: transfer of solutions in both directions.
* `QF.Encl.conj`: ball enclosures transfer exactly (only signs and positions change).
* `σ23 = ⟨true, true, false⟩`: `u = (−y, x)`, the coordinates of legs 2 and 3 (`σ23_app`,
  `σ23_inv_app`).
-/

open Set

namespace H16Num

/-- A signed permutation of the two coordinates. -/
structure SPerm where
  swap : Bool
  n₁ : Bool
  n₂ : Bool
  deriving DecidableEq, Repr

/-- The sign `−1` if `n`, else `1`. -/
def sg (n : Bool) : ℝ := if n then -1 else 1

theorem sg_mul_self (n : Bool) : sg n * sg n = 1 := by cases n <;> norm_num [sg]

/-- The map `z ↦ u`. -/
noncomputable def SPerm.app (σ : SPerm) (z : ℝ × ℝ) : ℝ × ℝ :=
  if σ.swap then (sg σ.n₁ * z.2, sg σ.n₂ * z.1) else (sg σ.n₁ * z.1, sg σ.n₂ * z.2)

/-- The inverse signed permutation. -/
def SPerm.inv (σ : SPerm) : SPerm := if σ.swap then ⟨true, σ.n₂, σ.n₁⟩ else σ

theorem SPerm.inv_app (σ : SPerm) (z : ℝ × ℝ) : σ.inv.app (σ.app z) = z := by
  rcases σ with ⟨_ | _, n₁, n₂⟩ <;>
    simp only [SPerm.inv, SPerm.app, Bool.false_eq_true, ↓reduceIte] <;>
    ext <;> simp only [← mul_assoc, sg_mul_self, one_mul]

theorem SPerm.app_inv (σ : SPerm) (u : ℝ × ℝ) : σ.app (σ.inv.app u) = u := by
  rcases σ with ⟨_ | _, n₁, n₂⟩ <;>
    simp only [SPerm.inv, SPerm.app, Bool.false_eq_true, ↓reduceIte] <;>
    ext <;> simp only [← mul_assoc, sg_mul_self, one_mul]

/-- `σ` as a continuous linear map. -/
noncomputable def SPerm.clm (σ : SPerm) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  if σ.swap then
    (sg σ.n₁ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (sg σ.n₂ • ContinuousLinearMap.fst ℝ ℝ ℝ)
  else
    (sg σ.n₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (sg σ.n₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem SPerm.clm_apply (σ : SPerm) (z : ℝ × ℝ) : σ.clm z = σ.app z := by
  rcases σ with ⟨_ | _, n₁, n₂⟩ <;> simp [SPerm.clm, SPerm.app]

/-! ### Conjugated coefficients -/

/-- Apply the sign `n` to a coefficient. -/
def sgnA {α : Type} (neg : α → α) (n : Bool) (a : α) : α := cond n (neg a) a

/-- Coefficients of the field `u ↦ σ (Q.field (σ⁻¹ u))` (see `QF.conj_field`). -/
def QF.conjG {α : Type} (neg : α → α) (σ : SPerm) (Q : QF α) : QF α :=
  let s := sgnA neg
  cond σ.swap
    ⟨Q.b₂, s (xor σ.n₁ σ.n₂) Q.b₁, s σ.n₁ Q.b₅, s σ.n₂ Q.b₄, s σ.n₁ Q.b₃,
     s (xor σ.n₁ σ.n₂) Q.a₂, Q.a₁, s σ.n₂ Q.a₅, s σ.n₁ Q.a₄, s σ.n₂ Q.a₃⟩
    ⟨Q.a₁, s (xor σ.n₁ σ.n₂) Q.a₂, s σ.n₁ Q.a₃, s σ.n₂ Q.a₄, s σ.n₁ Q.a₅,
     s (xor σ.n₁ σ.n₂) Q.b₁, Q.b₂, s σ.n₂ Q.b₃, s σ.n₁ Q.b₄, s σ.n₂ Q.b₅⟩

/-- The conjugated real field. -/
def QF.conj (σ : SPerm) (Q : QF ℝ) : QF ℝ := QF.conjG Neg.neg σ Q

/-- The conjugated ball coefficients (what the checkers take). -/
def QF.conjB (σ : SPerm) (QB : QF B) : QF B := QF.conjG B.neg σ QB

theorem sgnA_neg (n : Bool) (a : ℝ) : sgnA Neg.neg n a = sg n * a := by
  cases n <;> simp [sgnA, sg]

/-- **Conjugation identity.** -/
theorem QF.conj_field (σ : SPerm) (Q : QF ℝ) (z : ℝ × ℝ) :
    (Q.conj σ).field (σ.app z) = σ.app (Q.field z) := by
  rcases σ with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp only [QF.conj, QF.conjG, sgnA_neg, SPerm.app, QF.field, sg, Bool.cond_true,
      Bool.cond_false, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] <;>
    ext <;> ring

/-- The conjugated field, read at an arbitrary point `u`. -/
theorem QF.conj_field' (σ : SPerm) (Q : QF ℝ) (u : ℝ × ℝ) :
    (Q.conj σ).field u = σ.app (Q.field (σ.inv.app u)) := by
  rw [← QF.conj_field, SPerm.app_inv]

/-! ### Transfer of solutions -/

/-- A solution of `Q.field`, read in the coordinates `u = σ z`, solves the conjugated field. -/
theorem IsIntegralCurveOn.conj {Q : QF ℝ} {γ : ℝ → ℝ × ℝ} {S : Set ℝ}
    (h : IsIntegralCurveOn γ (aut Q.field) S) (σ : SPerm) :
    IsIntegralCurveOn (fun t => σ.app (γ t)) (aut (Q.conj σ).field) S := by
  intro t ht
  have := (σ.clm.hasFDerivAt (x := γ t)).comp_hasDerivWithinAt t (h t ht)
  simp only [Function.comp_def, SPerm.clm_apply, aut] at this
  simpa [aut, QF.conj_field] using this

/-- **Back to the original coordinates.** A solution of the conjugated field, read through
`σ⁻¹`, solves `Q.field`. -/
theorem IsIntegralCurveOn.of_conj {Q : QF ℝ} {σ : SPerm} {η : ℝ → ℝ × ℝ} {S : Set ℝ}
    (h : IsIntegralCurveOn η (aut (Q.conj σ).field) S) :
    IsIntegralCurveOn (fun t => σ.inv.app (η t)) (aut Q.field) S := by
  intro t ht
  have := (σ.inv.clm.hasFDerivAt (x := η t)).comp_hasDerivWithinAt t (h t ht)
  simp only [Function.comp_def, SPerm.clm_apply, aut] at this
  simpa [aut, QF.conj_field', SPerm.inv_app] using this

/-! ### Ball enclosures -/

theorem B.mem_sgnA {p : ℕ} (n : Bool) {a : B} {x : ℝ} (h : B.Mem p a x) :
    B.Mem p (sgnA B.neg n a) (sgnA Neg.neg n x) := by
  cases n
  · exact h
  · exact B.mem_neg p h

/-- Ball coefficients of a conjugated field enclose the conjugated real coefficients. -/
theorem QF.Encl.conj {p : ℕ} {QB : QF B} {Q : QF ℝ} (h : QF.Encl p QB Q) (σ : SPerm) :
    QF.Encl p (QB.conjB σ) (Q.conj σ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  rcases σ with ⟨_ | _, n₁, n₂⟩ <;>
    simp only [QF.conjB, QF.conj, QF.conjG, Bool.cond_true, Bool.cond_false]
  · exact ⟨h1, B.mem_sgnA _ h2, B.mem_sgnA _ h3, B.mem_sgnA _ h4, B.mem_sgnA _ h5,
      B.mem_sgnA _ h6, h7, B.mem_sgnA _ h8, B.mem_sgnA _ h9, B.mem_sgnA _ h10⟩
  · exact ⟨h7, B.mem_sgnA _ h6, B.mem_sgnA _ h10, B.mem_sgnA _ h9, B.mem_sgnA _ h8,
      B.mem_sgnA _ h2, h1, B.mem_sgnA _ h5, B.mem_sgnA _ h4, B.mem_sgnA _ h3⟩

/-! ### Legs 2 and 3 of cycle 4: `u = (−y, x)` -/

/-- The coordinates of legs 2 and 3: `u = (−y, x)`. -/
def σ23 : SPerm := ⟨true, true, false⟩

theorem σ23_app (x y : ℝ) : σ23.app (x, y) = (-y, x) := by
  simp [σ23, SPerm.app, sg]

theorem σ23_inv_app (u₁ u₂ : ℝ) : σ23.inv.app (u₁, u₂) = (u₂, -u₁) := by
  simp [σ23, SPerm.inv, SPerm.app, sg]

end H16Num
