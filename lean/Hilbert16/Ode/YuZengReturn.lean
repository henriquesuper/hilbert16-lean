/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.Crossing
import Hilbert16.YuZengTarget

/-!
# Certified first returns of the Yu–Zeng field to `{0} × (0, 1)` (milestone M3)

`ReturnAt f σ J y γ τ P` packages, for one point `y`, exactly the per-point fields of
`LocalPoincareMap` (`τ_pos`, `solves`, `init`, `ret_mem`, `ret`, `avoid`).

`yz_return_of_cert`: a passing chain-with-avoidance check plus a passing crossing check give,
for the Yu–Zeng field and the window `yzWindow`, a certified first return at `y`.
-/

open Set

namespace H16Num

/-- The per-point fields of a local Poincaré map at the point `y`. -/
structure ReturnAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E)
    (σ : ℝ → E) (J : Set ℝ) (y : ℝ) (γ : ℝ → E) (τ P : ℝ) : Prop where
  τ_pos : 0 < τ
  solves : IsIntegralCurveOn γ (aut f) (Icc 0 τ)
  init : γ 0 = σ y
  ret_mem : P ∈ J
  ret : γ τ = σ P
  avoid : ∀ t ∈ Ioo 0 τ, γ t ∉ σ '' J

/-- Sum of step numerators. -/
def sumHn : List StepData → ℕ
  | [] => 0
  | s :: ss => s.hn + sumHn ss

/-- All steps have denominator `hd`. -/
def sameDen (hd : ℕ) (ss : List StepData) : Bool := ss.all fun s => s.hd == hd

theorem chainTime_sameDen {hd : ℕ} :
    ∀ {ss : List StepData}, sameDen hd ss = true → chainTime ss = (sumHn ss : ℝ) / hd
  | [], _ => by simp [chainTime, sumHn]
  | s :: ss, h => by
    simp only [sameDen, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    rw [chainTime, chainTime_sameDen h2, StepData.h, h1, sumHn]
    push_cast; ring

/-- The start box `(0, n/d)` contains the point `(0, n/d)`. -/
theorem mem2_startY (p : ℕ) (n : ℤ) (d : ℕ) :
    Mem2 p (B.ofInt p 0, B.ofRat p n d) ((0 : ℝ), (n : ℝ) / d) :=
  ⟨by simpa using B.mem_ofInt p 0, B.mem_ofRat p n d⟩

/-- **Certified first return for the Yu–Zeng field.** -/
theorem yz_return_of_cert {p : ℕ} {X₀ : B × B} {ss : List StepData} {d : CrossData} {y : ℝ}
    (hX : Mem2 p X₀ ((0 : ℝ), y))
    (hc : checkChainA p (yzQB p) X₀ ss = true) (hx : d.check p (yzQB p) (chainLast X₀ ss) = true)
    (hlo : 0 < (d.Pln : ℝ) / d.Pld) (hhi : (d.Phn : ℝ) / d.Phd < 1) :
    (∃ γ : ℝ → ℝ × ℝ, γ 0 = verticalSection 0 y ∧
        IsIntegralCurveOn γ (aut yuZengSystem.toFun) (Icc 0 (chainTime ss + d.step.h))) ∧
    ∀ γ : ℝ → ℝ × ℝ,
      IsIntegralCurveOn γ (aut yuZengSystem.toFun) (Icc 0 (chainTime ss + d.step.h)) →
      γ 0 = verticalSection 0 y →
      ∃ τ ∈ Ioo (chainTime ss + d.t1 p) (chainTime ss + d.t2 p),
      ∃ P ∈ Icc ((d.Pln : ℝ) / d.Pld) ((d.Phn : ℝ) / d.Phd),
        ReturnAt yuZengSystem.toFun (verticalSection 0) yzWindow y γ τ P ∧
        (yuZengSystem.toFun (γ τ)).1 < 0 ∧ τ ≤ chainTime ss + d.step.h := by
  obtain ⟨ex, all⟩ := return_sound (yzQB_encl p) hc hx
  rw [yzQ_field] at ex all
  have hT := chainTime_nonneg ss
  refine ⟨ex _ hX, fun γ hγ h0 => ?_⟩
  have h0' : Mem2 p X₀ (γ 0) := by rw [h0]; exact hX
  obtain ⟨τ, hτ, hx0, hdx, hav, hPlo, hPhi⟩ := all γ hγ h0'
  have ht1 : 0 ≤ d.t1 p := by unfold CrossData.t1; positivity
  have ht2 : d.t2 p ≤ d.step.h := by
    -- from the crossing check
    simp only [CrossData.check, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hx
    obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hd0⟩, ht2⟩, -⟩, -⟩, -⟩ := hx
    unfold CrossData.t2 StepData.h
    have hu : (0 : ℝ) < 2 ^ p := by positivity
    have hdR : (0 : ℝ) < d.step.hd := by exact_mod_cast hd0
    rw [div_le_div_iff₀ hu hdR]
    have : (((d.c + d.r) * d.step.hd : ℕ) : ℝ) ≤ ((d.step.hn * 2 ^ p : ℕ) : ℝ) := by
      exact_mod_cast ht2
    push_cast at this ⊢; linarith
  have hτpos : 0 < τ := by linarith [hτ.1]
  have hτT : τ ≤ chainTime ss + d.step.h := by linarith [hτ.2]
  have hJ : yzWindow ⊆ Ioi 0 := fun z hz => hz.1
  refine ⟨τ, hτ, (γ τ).2, ⟨hPlo, hPhi⟩, ⟨hτpos, hγ.mono (Icc_subset_Icc le_rfl hτT), h0,
    ⟨lt_of_lt_of_le hlo hPlo, lt_of_le_of_lt hPhi hhi⟩, ?_, ?_⟩, hdx, hτT⟩
  · simp only [verticalSection]; exact Prod.ext hx0 rfl
  · intro t ht
    exact offW_not_mem (hav t ht) hJ

end H16Num
