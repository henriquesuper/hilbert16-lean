/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.QFConj
import Hilbert16.Ode.YuZengStep

/-!
# Constant time scaling of a quadratic field (milestone M6, cycle 4)

On the excursion of cycle 4 the Taylor coefficients of the Yu–Zeng field are huge and the
fixed-point remainder underflows. Each leg therefore integrates `F/κ` with a dyadic constant
`κ = 2^k` (spec: `notes/c4_design.md` §2). `F/κ` is again a `QF`, and a solution of `F/κ` run
`κ` times faster is a solution of `F` (Mathlib's `HasDerivWithinAt.scomp`, as in
`IsIntegralCurveOn.comp_mul`).

## Main results (no `sorry`)

* `QF.scale`, `QF.scale_field` (`(Q.scale κ).field q = κ⁻¹ • Q.field q`).
* `IsIntegralCurveOn.unscale`: a curve of `F/κ` on `[0, T]` gives the curve `t ↦ γ (t κ)` of `F`
  on `[0, T/κ]`.
* `QF.conj_scale`: conjugation and scaling commute.
* `IsIntegralCurveOn.of_conj_scale`: **back to the original coordinates and time** for a leg
  integrated in `u = σ z` with the field `(Q.scale κ).conj σ`.
* `yzQBs p k` and `yzQBs_encl`: ball coefficients of `yzQ.scale (2 ^ k)`.
-/

open Set

namespace H16Num

/-- Coefficients of `κ⁻¹ • Q.field` (all ten divided by `κ`). -/
noncomputable def QF.scale (Q : QF ℝ) (κ : ℝ) : QF ℝ :=
  ⟨Q.a₁ / κ, Q.a₂ / κ, Q.a₃ / κ, Q.a₄ / κ, Q.a₅ / κ, Q.b₁ / κ, Q.b₂ / κ, Q.b₃ / κ, Q.b₄ / κ,
   Q.b₅ / κ⟩

theorem QF.scale_field (Q : QF ℝ) (κ : ℝ) (q : ℝ × ℝ) :
    (Q.scale κ).field q = κ⁻¹ • Q.field q := by
  ext
  · simp only [QF.scale, QF.field, Prod.smul_fst, smul_eq_mul]; ring
  · simp only [QF.scale, QF.field, Prod.smul_snd, smul_eq_mul]; ring

/-- **Unscaling.** A curve of `F/κ` on `[0, T]`, run `κ` times faster, is a curve of `F` on
`[0, T/κ]`. -/
theorem IsIntegralCurveOn.unscale {Q : QF ℝ} {κ : ℝ} (hκ : 0 < κ) {γ : ℝ → ℝ × ℝ} {T : ℝ}
    (h : IsIntegralCurveOn γ (aut (Q.scale κ).field) (Icc 0 T)) :
    IsIntegralCurveOn (fun t => γ (t * κ)) (aut Q.field) (Icc 0 (T / κ)) := by
  have hmaps : MapsTo (fun s => s * κ) (Icc 0 (T / κ)) (Icc 0 T) :=
    fun s hs => ⟨mul_nonneg hs.1 hκ.le, (le_div_iff₀ hκ).1 hs.2⟩
  intro t ht
  have h1 : HasDerivWithinAt γ ((Q.scale κ).field (γ (t * κ))) (Icc 0 T) (t * κ) :=
    h (t * κ) (hmaps ht)
  have := HasDerivWithinAt.scomp (h := fun s : ℝ => s * κ) (t' := Icc 0 T) t h1
    (hasDerivAt_mul_const κ).hasDerivWithinAt hmaps
  rw [QF.scale_field, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul] at this
  exact this

theorem QF.conj_scale (Q : QF ℝ) (σ : SPerm) (κ : ℝ) :
    (Q.conj σ).scale κ = (Q.scale κ).conj σ := by
  rcases σ with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [QF.conj, QF.conjG, QF.scale, sgnA, neg_div]

/-- **Back to the original coordinates and time.** A solution of `(Q.scale κ).conj σ` on
`[0, T]` gives the solution `t ↦ σ⁻¹ (γ (t κ))` of `Q.field` on `[0, T/κ]`. -/
theorem IsIntegralCurveOn.of_conj_scale {Q : QF ℝ} {σ : SPerm} {κ : ℝ} (hκ : 0 < κ)
    {γ : ℝ → ℝ × ℝ} {T : ℝ} (h : IsIntegralCurveOn γ (aut ((Q.scale κ).conj σ).field) (Icc 0 T)) :
    IsIntegralCurveOn (fun t => σ.inv.app (γ (t * κ))) (aut Q.field) (Icc 0 (T / κ)) :=
  IsIntegralCurveOn.unscale hκ (IsIntegralCurveOn.of_conj h)

/-! ### Ball coefficients of the scaled Yu–Zeng field -/

/-- Ball coefficients of `yzQ.scale (2 ^ k)`: every coefficient `n/d` of `yzQ` becomes the
rational ball `ofRat n (d · 2^k)`. -/
def yzQBs (p k : ℕ) : QF B where
  a₁ := B.ofRat p (-1) (50000000 * 2 ^ k)
  a₂ := B.ofRat p (-1) (2 ^ k)
  a₃ := B.ofRat p (-10) (2 ^ k)
  a₄ := B.ofRat p 49 (10 * 2 ^ k)
  a₅ := B.ofRat p 1 (2 ^ k)
  b₁ := B.ofRat p 1 (2 ^ k)
  b₂ := B.ofRat p 0 (2 ^ k)
  b₃ := B.ofRat p 1 (2 ^ k)
  b₄ := B.ofRat p (-6027) (250 * 2 ^ k)
  b₅ := B.ofRat p 0 (2 ^ k)

theorem yzQBs_encl (p k : ℕ) : QF.Encl p (yzQBs p k) (yzQ.scale (2 ^ k)) := by
  have e : ∀ (n : ℤ) (d : ℕ), ((n : ℝ) / ((d * 2 ^ k : ℕ) : ℝ)) = ((n : ℝ) / (d : ℝ)) / 2 ^ k := by
    intro n d; push_cast; rw [div_div]
  have e1 : ∀ (n : ℤ), ((n : ℝ) / ((2 ^ k : ℕ) : ℝ)) = (n : ℝ) / 2 ^ k := by
    intro n; push_cast; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [yzQBs, yzQ, QF.scale] <;>
    first
      | (have h := B.mem_ofRat p (-1) (50000000 * 2 ^ k); rw [e] at h; exact h)
      | (have h := B.mem_ofRat p 49 (10 * 2 ^ k); rw [e] at h; exact h)
      | (have h := B.mem_ofRat p (-6027) (250 * 2 ^ k); rw [e] at h; exact h)
      | (have h := B.mem_ofRat p (-1) (2 ^ k); rw [e1] at h; exact h)
      | (have h := B.mem_ofRat p (-10) (2 ^ k); rw [e1] at h; exact h)
      | (have h := B.mem_ofRat p 1 (2 ^ k); rw [e1] at h; exact h)
      | (have h := B.mem_ofRat p 0 (2 ^ k); rw [e1] at h; exact h)

end H16Num
