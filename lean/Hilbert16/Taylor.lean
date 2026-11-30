import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Taylor enclosures from a chain of derivatives

This is the first piece of a Lean-checkable high-order Taylor step for the
validated integrator (see `cert/README.md`, "Lean side of the Taylor step").

If `D 0, D 1, …, D (N+1)` are functions with `(D k)' = D (k+1)` and
`m ≤ D (N+1) ≤ M` on `[0, h]`, then for `t ∈ [0, h]`

    ∑_{k ≤ N} D k 0 · t^k / k!  +  m · t^(N+1)/(N+1)!
        ≤  D 0 t  ≤
    ∑_{k ≤ N} D k 0 · t^k / k!  +  M · t^(N+1)/(N+1)!.

For an integral curve of a polynomial field, `D k` is (k! times) the k-th
Taylor coefficient along the curve, and the bounds `m, M` come from evaluating
the (N+1)-st coefficient on an a-priori box (`IsIntegralCurve.euler_enclosure`)
with rational interval arithmetic (`Hilbert16.IntervalArith`).  The proof is
by induction on `N` with the comparison principle
`image_le_of_deriv_right_le_deriv_boundary`; no `sorry`.
-/

open Set Finset

/-- Taylor polynomial at `0` of order `N` of a derivative chain `D`. -/
noncomputable def chainPoly (D : ℕ → ℝ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range (N + 1), D k 0 * (t ^ k / (k.factorial : ℝ))

lemma hasDerivAt_pow_div_factorial (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s ^ (k + 1) / ((k + 1).factorial : ℝ))
      (t ^ k / (k.factorial : ℝ)) t := by
  have h := (hasDerivAt_pow (k + 1) t).div_const ((k + 1).factorial : ℝ)
  convert h using 1
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma chainPoly_zero_at (D : ℕ → ℝ → ℝ) (N : ℕ) : chainPoly D N 0 = D 0 0 := by
  unfold chainPoly
  rw [Finset.sum_range_succ']
  simp

lemma chainPoly_hasDerivAt (D : ℕ → ℝ → ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (chainPoly D (N + 1)) (chainPoly (fun k => D (k + 1)) N t) t := by
  have hfun : chainPoly D (N + 1) = fun s => D 0 0 +
      ∑ k ∈ range (N + 1), D (k + 1) 0 * (s ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
    funext s
    unfold chainPoly
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [hfun]
  unfold chainPoly
  apply HasDerivAt.const_add
  have hs := HasDerivAt.sum (u := range (N + 1))
    (A := fun k (s : ℝ) => D (k + 1) 0 * (s ^ (k + 1) / ((k + 1).factorial : ℝ)))
    (A' := fun k => D (k + 1) 0 * (t ^ k / (k.factorial : ℝ))) (x := t)
    (fun k _ => (hasDerivAt_pow_div_factorial k t).const_mul _)
  convert hs using 1
  funext s
  simp [Finset.sum_apply]

/-- Comparison principle on `[0, h]` for everywhere-differentiable functions. -/
lemma le_of_hasDerivAt_le {f f' g g' : ℝ → ℝ} {h : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (h0 : f 0 ≤ g 0) (hle : ∀ t ∈ Icc 0 h, f' t ≤ g' t) :
    ∀ t ∈ Icc 0 h, f t ≤ g t := by
  have hfc : ContinuousOn f (Icc 0 h) := fun t _ => (hf t).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 h) := fun t _ => (hg t).continuousAt.continuousWithinAt
  intro t ht
  exact image_le_of_deriv_right_le_deriv_boundary hfc
    (fun x _ => (hf x).hasDerivWithinAt) h0 hgc (fun x _ => (hg x).hasDerivWithinAt)
    (fun x hx => hle x ⟨hx.1, hx.2.le⟩) ht

/-- **Taylor enclosure along a derivative chain.** -/
theorem taylor_chain_bounds (N : ℕ) :
    ∀ (D : ℕ → ℝ → ℝ) {h m M : ℝ},
      (∀ k ≤ N, ∀ t, HasDerivAt (D k) (D (k + 1) t) t) →
      (∀ t ∈ Icc 0 h, m ≤ D (N + 1) t ∧ D (N + 1) t ≤ M) →
      ∀ t ∈ Icc 0 h,
        chainPoly D N t + m * (t ^ (N + 1) / ((N + 1).factorial : ℝ)) ≤ D 0 t ∧
        D 0 t ≤ chainPoly D N t + M * (t ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
  induction N with
  | zero =>
    intro D h m M hD hb t ht
    have hd0 := hD 0 le_rfl
    have hpoly : ∀ s, chainPoly D 0 s = D 0 0 := fun s => by simp [chainPoly]
    have hlin : ∀ (c : ℝ) (s : ℝ), HasDerivAt (fun s => chainPoly D 0 s +
        c * (s ^ (0 + 1) / ((0 + 1).factorial : ℝ))) c s := by
      intro c s
      have : (fun s => chainPoly D 0 s + c * (s ^ (0 + 1) / ((0 + 1).factorial : ℝ))) =
          fun s => D 0 0 + c * s := by
        funext s; simp [hpoly]
      rw [this]
      simpa using ((hasDerivAt_id s).const_mul c).const_add (D 0 0)
    constructor
    · exact le_of_hasDerivAt_le (hlin m) hd0 (by simp [hpoly])
        (fun s hs => (hb s hs).1) t ht
    · exact le_of_hasDerivAt_le hd0 (hlin M) (by simp [hpoly])
        (fun s hs => (hb s hs).2) t ht
  | succ N ih =>
    intro D h m M hD hb t ht
    -- bounds for the first derivative, from the induction hypothesis
    have ih' := ih (fun k => D (k + 1)) (h := h) (m := m) (M := M)
      (fun k hk s => hD (k + 1) (by omega) s) (fun s hs => hb s hs)
    have hd0 := hD 0 (by omega)
    have hpol : ∀ (c : ℝ) (s : ℝ), HasDerivAt
        (fun s => chainPoly D (N + 1) s + c * (s ^ (N + 1 + 1) / ((N + 1 + 1).factorial : ℝ)))
        (chainPoly (fun k => D (k + 1)) N s + c * (s ^ (N + 1) / ((N + 1).factorial : ℝ))) s :=
      fun c s => (chainPoly_hasDerivAt D N s).add
        ((hasDerivAt_pow_div_factorial (N + 1) s).const_mul c)
    have hz : ∀ c : ℝ, chainPoly D (N + 1) 0 +
        c * ((0 : ℝ) ^ (N + 1 + 1) / ((N + 1 + 1).factorial : ℝ)) = D 0 0 := by
      intro c; simp [chainPoly_zero_at]
    constructor
    · exact le_of_hasDerivAt_le (hpol m) hd0 (by rw [hz])
        (fun s hs => (ih' s hs).1) t ht
    · exact le_of_hasDerivAt_le hd0 (hpol M) (by rw [hz])
        (fun s hs => (ih' s hs).2) t ht
