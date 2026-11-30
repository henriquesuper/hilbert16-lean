/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.Jets
import Hilbert16.Poincare
import Hilbert16.Taylor
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Jets are the Taylor coefficients of the true solution (milestone M2)

Along a solution `γ` of `ẋ = Q.field x` on a set `s`, the functions
`t ↦ rx Q (γ t) k` satisfy
  `d/dt rx Q (γ t) k = (k+1) · rx Q (γ t) (k+1)`        (`jet_hasDerivWithinAt`),
for **every** order `k`. The proof is a strong induction. Its combinatorial heart is the
Leibniz rule for Cauchy products (`cprod_deriv_identity`).

Combined with a Taylor/comparison argument on `[0, h]` (`taylor_chain_bounds_Icc`), this gives
`taylor_step_real`: the solution at time `h` equals the order-`N` Taylor polynomial plus
`h^{N+1} θ`, where `θ` lies between the bounds of the `(N+1)`-st coefficient over any set
containing the arc.
-/

open Set Finset

namespace H16Num

/-- Leibniz rule for Cauchy products. -/
lemma cprod_deriv_identity (a b : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range (k + 1), (((i : ℝ) + 1) * a (i + 1) * b (k - i) +
        a i * (((k - i : ℕ) : ℝ) + 1) * b (k - i + 1)) =
      ((k : ℝ) + 1) * cprod a b (k + 1) := by
  unfold cprod
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((i : ℝ) + 1) * a (i + 1) * b j + a i * ((j : ℝ) + 1) * b (j + 1)) k]
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * b j) (k + 1)]
  rw [Finset.mul_sum]
  have hsplit : ∑ ij ∈ Finset.antidiagonal (k + 1), ((k : ℝ) + 1) * (a ij.1 * b ij.2) =
      ∑ ij ∈ Finset.antidiagonal (k + 1), ((ij.1 : ℝ) * a ij.1 * b ij.2) +
        ∑ ij ∈ Finset.antidiagonal (k + 1), (a ij.1 * (ij.2 : ℝ) * b ij.2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have h := Finset.mem_antidiagonal.mp hij
    have : (ij.1 : ℝ) + ij.2 = k + 1 := by exact_mod_cast h
    linear_combination (-(a ij.1 * b ij.2)) * this
  rw [hsplit, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  push_cast; ring

/-- Derivatives of the coefficient functions along a solution, for all orders. -/
theorem seq_hasDerivWithinAt (Q : QF ℝ) (x y : ℕ → ℝ → ℝ) (s : Set ℝ)
    (hx : ∀ k t, x (k + 1) t = (Q.a₁ * x k t + Q.a₂ * y k t +
      Q.a₃ * cprod (x · t) (x · t) k + Q.a₄ * cprod (x · t) (y · t) k +
      Q.a₅ * cprod (y · t) (y · t) k) / (k + 1))
    (hy : ∀ k t, y (k + 1) t = (Q.b₁ * x k t + Q.b₂ * y k t +
      Q.b₃ * cprod (x · t) (x · t) k + Q.b₄ * cprod (x · t) (y · t) k +
      Q.b₅ * cprod (y · t) (y · t) k) / (k + 1))
    (h0x : ∀ t ∈ s, HasDerivWithinAt (x 0) (x 1 t) s t)
    (h0y : ∀ t ∈ s, HasDerivWithinAt (y 0) (y 1 t) s t) :
    ∀ k, ∀ t ∈ s, HasDerivWithinAt (x k) (((k : ℝ) + 1) * x (k + 1) t) s t ∧
      HasDerivWithinAt (y k) (((k : ℝ) + 1) * y (k + 1) t) s t := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t ht
  rcases k with _ | m
  · simpa using And.intro (h0x t ht) (h0y t ht)
  -- derivative of a Cauchy product of two coefficient families
  have dc : ∀ (u v : ℕ → ℝ → ℝ),
      (∀ i ≤ m, HasDerivWithinAt (u i) (((i : ℝ) + 1) * u (i + 1) t) s t) →
      (∀ i ≤ m, HasDerivWithinAt (v i) (((i : ℝ) + 1) * v (i + 1) t) s t) →
      HasDerivWithinAt (fun t => cprod (u · t) (v · t) m)
        (((m : ℝ) + 1) * cprod (u · t) (v · t) (m + 1)) s t := by
    intro u v hu hv
    rw [← cprod_deriv_identity]
    unfold cprod
    have := HasDerivWithinAt.sum (u := range (m + 1))
      (A := fun i t => u i t * v (m - i) t)
      (A' := fun i => ((i : ℝ) + 1) * u (i + 1) t * v (m - i) t +
        u i t * (((m - i : ℕ) : ℝ) + 1) * v (m - i + 1) t) (x := t) (s := s)
      (fun i hi => by
        have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have := (hu i hi').mul (hv (m - i) (Nat.sub_le m i))
        convert this using 1; ring)
    convert this using 1
    funext t'; simp [Finset.sum_apply]
  have hxs : ∀ i ≤ m, HasDerivWithinAt (x i) (((i : ℝ) + 1) * x (i + 1) t) s t :=
    fun i hi => (ih i (by omega) t ht).1
  have hys : ∀ i ≤ m, HasDerivWithinAt (y i) (((i : ℝ) + 1) * y (i + 1) t) s t :=
    fun i hi => (ih i (by omega) t ht).2
  have dxx := dc x x hxs hxs
  have dxy := dc x y hxs hys
  have dyy := dc y y hys hys
  have dxm := hxs m le_rfl
  have dym := hys m le_rfl
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  constructor
  · have hfun : x (m + 1) = fun t => (Q.a₁ * x m t + Q.a₂ * y m t +
        Q.a₃ * cprod (x · t) (x · t) m + Q.a₄ * cprod (x · t) (y · t) m +
        Q.a₅ * cprod (y · t) (y · t) m) / (m + 1) := by
      funext t; exact hx m t
    rw [hfun]
    have := (((((dxm.const_mul Q.a₁).add (dym.const_mul Q.a₂)).add (dxx.const_mul Q.a₃)).add
      (dxy.const_mul Q.a₄)).add (dyy.const_mul Q.a₅)).div_const ((m : ℝ) + 1)
    convert this using 1
    rw [hx (m + 1) t]; push_cast; field_simp
  · have hfun : y (m + 1) = fun t => (Q.b₁ * x m t + Q.b₂ * y m t +
        Q.b₃ * cprod (x · t) (x · t) m + Q.b₄ * cprod (x · t) (y · t) m +
        Q.b₅ * cprod (y · t) (y · t) m) / (m + 1) := by
      funext t; exact hy m t
    rw [hfun]
    have := (((((dxm.const_mul Q.b₁).add (dym.const_mul Q.b₂)).add (dxx.const_mul Q.b₃)).add
      (dxy.const_mul Q.b₄)).add (dyy.const_mul Q.b₅)).div_const ((m : ℝ) + 1)
    convert this using 1
    rw [hy (m + 1) t]; push_cast; field_simp

/-- **Jets along a solution.** For a solution `γ` of `Q.field` on `s`,
`d/dt rx Q (γ t) k = (k+1) rx Q (γ t) (k+1)` (and the same for `ry`), for all `k`. -/
theorem jet_hasDerivWithinAt (Q : QF ℝ) {γ : ℝ → ℝ × ℝ} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ (aut Q.field) s) :
    ∀ k, ∀ t ∈ s, HasDerivWithinAt (fun t => rx Q (γ t) k) (((k : ℝ) + 1) * rx Q (γ t) (k + 1)) s t ∧
      HasDerivWithinAt (fun t => ry Q (γ t) k) (((k : ℝ) + 1) * ry Q (γ t) (k + 1)) s t := by
  refine seq_hasDerivWithinAt Q (fun k t => rx Q (γ t) k) (fun k t => ry Q (γ t) k) s
    (fun k t => rx_succ Q (γ t) k) (fun k t => ry_succ Q (γ t) k) ?_ ?_
  · intro t ht
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivWithinAt t (hγ t ht)
    simpa [Function.comp_def, rx_zero, rx_one, aut] using this
  · intro t ht
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivWithinAt t (hγ t ht)
    simpa [Function.comp_def, ry_zero, ry_one, aut] using this

/-! ### Taylor with remainder on `[0, h]` from within-derivatives -/

/-- Comparison principle on `[0, h]` with derivatives within `[0, h]`. -/
lemma le_of_hasDerivWithinAt_le {f f' g g' : ℝ → ℝ} {h : ℝ}
    (hf : ∀ t ∈ Icc 0 h, HasDerivWithinAt f (f' t) (Icc 0 h) t)
    (hg : ∀ t ∈ Icc 0 h, HasDerivWithinAt g (g' t) (Icc 0 h) t)
    (h0 : f 0 ≤ g 0) (hle : ∀ t ∈ Icc 0 h, f' t ≤ g' t) :
    ∀ t ∈ Icc 0 h, f t ≤ g t := by
  have hfc : ContinuousOn f (Icc 0 h) := fun t ht => (hf t ht).continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 h) := fun t ht => (hg t ht).continuousWithinAt
  have up : ∀ {u u' : ℝ → ℝ}, (∀ t ∈ Icc 0 h, HasDerivWithinAt u (u' t) (Icc 0 h) t) →
      ∀ x ∈ Ico 0 h, HasDerivWithinAt u (u' x) (Ici x) x := by
    intro u u' hu x hx
    exact (hu x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
  intro t ht
  exact image_le_of_deriv_right_le_deriv_boundary hfc (up hf) h0 hgc (up hg)
    (fun x hx => hle x ⟨hx.1, hx.2.le⟩) ht

/-- **Taylor enclosure along a derivative chain**, within `[0, h]`. -/
theorem taylor_chain_bounds_Icc (N : ℕ) :
    ∀ (D : ℕ → ℝ → ℝ) {h m M : ℝ},
      (∀ k ≤ N, ∀ t ∈ Icc 0 h, HasDerivWithinAt (D k) (D (k + 1) t) (Icc 0 h) t) →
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
    · exact le_of_hasDerivWithinAt_le (fun s _ => (hlin m s).hasDerivWithinAt) hd0
        (by simp [hpoly]) (fun s hs => (hb s hs).1) t ht
    · exact le_of_hasDerivWithinAt_le hd0 (fun s _ => (hlin M s).hasDerivWithinAt)
        (by simp [hpoly]) (fun s hs => (hb s hs).2) t ht
  | succ N ih =>
    intro D h m M hD hb t ht
    have ih' := ih (fun k => D (k + 1)) (h := h) (m := m) (M := M)
      (fun k hk s hs => hD (k + 1) (by omega) s hs) (fun s hs => hb s hs)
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
    · exact le_of_hasDerivWithinAt_le (fun s _ => (hpol m s).hasDerivWithinAt) hd0
        (by rw [hz]) (fun s hs => (ih' s hs).1) t ht
    · exact le_of_hasDerivWithinAt_le hd0 (fun s _ => (hpol M s).hasDerivWithinAt)
        (by rw [hz]) (fun s hs => (ih' s hs).2) t ht

/-- **Real Taylor step for a planar quadratic field.** If `γ` solves `Q.field` on `[0, h]`,
and the `(N+1)`-st coefficients are bounded on the arc, then
`γ(h) = T_N(h) + h^{N+1} θ` with `θ` within those bounds (per coordinate). -/
theorem taylor_step_real (Q : QF ℝ) {γ : ℝ → ℝ × ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hγ : IsIntegralCurveOn γ (aut Q.field) (Icc 0 h)) (N : ℕ) {m₁ M₁ m₂ M₂ : ℝ}
    (hb₁ : ∀ t ∈ Icc 0 h, m₁ ≤ rx Q (γ t) (N + 1) ∧ rx Q (γ t) (N + 1) ≤ M₁)
    (hb₂ : ∀ t ∈ Icc 0 h, m₂ ≤ ry Q (γ t) (N + 1) ∧ ry Q (γ t) (N + 1) ≤ M₂) :
    (∃ θ ∈ Icc m₁ M₁, (γ h).1 = ∑ k ∈ range (N + 1), rx Q (γ 0) k * h ^ k + h ^ (N + 1) * θ) ∧
    (∃ θ ∈ Icc m₂ M₂, (γ h).2 = ∑ k ∈ range (N + 1), ry Q (γ 0) k * h ^ k + h ^ (N + 1) * θ) := by
  have hd := jet_hasDerivWithinAt Q hγ
  have hhI : h ∈ Icc 0 h := ⟨hh, le_rfl⟩
  -- generic conversion for one coordinate
  have conv : ∀ (c : ℕ → ℝ → ℝ) (m M : ℝ),
      (∀ k, ∀ t ∈ Icc 0 h, HasDerivWithinAt (c k) (((k : ℝ) + 1) * c (k + 1) t) (Icc 0 h) t) →
      (∀ t ∈ Icc 0 h, m ≤ c (N + 1) t ∧ c (N + 1) t ≤ M) →
      ∃ θ ∈ Icc m M, c 0 h = ∑ k ∈ range (N + 1), c k 0 * h ^ k + h ^ (N + 1) * θ := by
    intro c m M hc hcb
    let D : ℕ → ℝ → ℝ := fun k t => (k.factorial : ℝ) * c k t
    have hD : ∀ k ≤ N, ∀ t ∈ Icc 0 h, HasDerivWithinAt (D k) (D (k + 1) t) (Icc 0 h) t := by
      intro k _ t ht
      have := (hc k t ht).const_mul (k.factorial : ℝ)
      convert this using 1
      simp only [D, Nat.factorial_succ]; push_cast; ring
    have hfac : (0 : ℝ) < ((N + 1).factorial : ℝ) := by positivity
    have hDb : ∀ t ∈ Icc 0 h, ((N + 1).factorial : ℝ) * m ≤ D (N + 1) t ∧
        D (N + 1) t ≤ ((N + 1).factorial : ℝ) * M := fun t ht =>
      ⟨mul_le_mul_of_nonneg_left (hcb t ht).1 hfac.le,
        mul_le_mul_of_nonneg_left (hcb t ht).2 hfac.le⟩
    obtain ⟨lo, hi⟩ := taylor_chain_bounds_Icc N D hD hDb h hhI
    have hpoly : chainPoly D N h = ∑ k ∈ range (N + 1), c k 0 * h ^ k := by
      unfold chainPoly
      refine Finset.sum_congr rfl fun k _ => ?_
      have : (k.factorial : ℝ) ≠ 0 := by positivity
      simp only [D]; field_simp
    have hD0 : D 0 h = c 0 h := by simp [D]
    rw [hpoly, hD0] at lo hi
    have e : ((N + 1).factorial : ℝ) * m * (h ^ (N + 1) / ((N + 1).factorial : ℝ)) =
        h ^ (N + 1) * m := by field_simp
    have e' : ((N + 1).factorial : ℝ) * M * (h ^ (N + 1) / ((N + 1).factorial : ℝ)) =
        h ^ (N + 1) * M := by field_simp
    rw [e] at lo; rw [e'] at hi
    set T := ∑ k ∈ range (N + 1), c k 0 * h ^ k
    have hmM : m ≤ M := ((hcb 0 ⟨le_rfl, hh⟩).1).trans (hcb 0 ⟨le_rfl, hh⟩).2
    rcases eq_or_lt_of_le hh with h0 | hpos
    · subst h0
      refine ⟨m, ⟨le_rfl, hmM⟩, ?_⟩
      simp only [zero_pow (Nat.succ_ne_zero N), zero_mul, add_zero] at lo hi ⊢
      linarith
    · have hp : 0 < h ^ (N + 1) := pow_pos hpos _
      refine ⟨(c 0 h - T) / h ^ (N + 1), ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hp]; linarith
      · rw [div_le_iff₀ hp]; linarith
      · field_simp; ring
  refine ⟨?_, ?_⟩
  · simpa [rx_zero] using conv (fun k t => rx Q (γ t) k) m₁ M₁ (fun k t ht => (hd k t ht).1) hb₁
  · simpa [ry_zero] using conv (fun k t => ry Q (γ t) k) m₂ M₂ (fun k t ht => (hd k t ht).2) hb₂

end H16Num
