/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.AffLeg
import Hilbert16.Ode.DDChain

/-!
# Leg maps between sections and their composition (milestone M6, cycle 4)

The return map of cycle 4 is a composition of nine leg maps `S₀ → S₁ → ⋯ → S₈ → S₀`
(spec: `notes/c4_design.md` §3.2). A `LegMap f σ₁ σ₂ I₁ I₂ W` carries, for every start parameter
`y ∈ I₁` on the section `σ₁`, a solution arc of `f` (in **original** coordinates and time) that
reaches `σ₂ (P y)` with `P y ∈ I₂` and avoids the forbidden set `W` in between.

* `sec w`: the horizontal section `y = w` parametrized by `x` (`S1, S2, S3`: `w = 1, 10, 50`).
* `LegMap.comp`: composition; `hmid` says that the intermediate section misses `W`.

**Plan for the ends of the cycle (not used in the slice).** `W = verticalSection 0 '' yzWindow`
is avoided box by box for legs 2–8 (`legWinOK`). Leg 1 starts on `W` and leg 9 ends on `W`, so
their first (resp. crossing) step boxes contain points of `W`; the `avoid` field below is only
for `t ∈ (0, τ)`. These two legs need the treatment of cycles 1–3: `OffW` (`x = 0 → y ≤ 0`) on
the chain, and `x > 0` on `[0, τ')` of the final crossing step (`ACross.check_sound`).
The closed chain then gives a `LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow`.
-/

open Set

namespace H16Num

/-- A leg map between two sections, in original coordinates and time. -/
structure LegMap (f : ℝ × ℝ → ℝ × ℝ) (σ₁ σ₂ : ℝ → ℝ × ℝ) (I₁ I₂ : Set ℝ)
    (W : Set (ℝ × ℝ)) where
  P : ℝ → ℝ
  τ : ℝ → ℝ
  orbit : ℝ → ℝ → ℝ × ℝ
  τ_pos : ∀ y ∈ I₁, 0 < τ y
  solves : ∀ y ∈ I₁, IsIntegralCurveOn (orbit y) (aut f) (Icc 0 (τ y))
  init : ∀ y ∈ I₁, orbit y 0 = σ₁ y
  ret_mem : ∀ y ∈ I₁, P y ∈ I₂
  ret : ∀ y ∈ I₁, orbit y (τ y) = σ₂ (P y)
  avoid : ∀ y ∈ I₁, ∀ t ∈ Ioo 0 (τ y), orbit y t ∉ W

/-- The horizontal section `y = w`, parametrized by `x`. -/
def sec (w : ℝ) (s : ℝ) : ℝ × ℝ := (s, w)

/-- **Composition of two legs.** -/
noncomputable def LegMap.comp {f : ℝ × ℝ → ℝ × ℝ} {σ₁ σ₂ σ₃ : ℝ → ℝ × ℝ} {I₁ I₂ I₃ : Set ℝ}
    {W : Set (ℝ × ℝ)} (L₁ : LegMap f σ₁ σ₂ I₁ I₂ W) (L₂ : LegMap f σ₂ σ₃ I₂ I₃ W)
    (hmid : ∀ z ∈ I₂, σ₂ z ∉ W) : LegMap f σ₁ σ₃ I₁ I₃ W where
  P := L₂.P ∘ L₁.P
  τ y := L₁.τ y + L₂.τ (L₁.P y)
  orbit y t := if t ≤ L₁.τ y then L₁.orbit y t else L₂.orbit (L₁.P y) (t - L₁.τ y)
  τ_pos y hy := add_pos (L₁.τ_pos y hy) (L₂.τ_pos _ (L₁.ret_mem y hy))
  solves y hy := IsIntegralCurveOn.glue (L₁.τ_pos y hy).le (L₂.τ_pos _ (L₁.ret_mem y hy)).le
    (L₁.solves y hy) (L₂.solves _ (L₁.ret_mem y hy))
    ((L₂.init _ (L₁.ret_mem y hy)).trans (L₁.ret y hy).symm)
  init y hy := by simp [(L₁.τ_pos y hy).le, L₁.init y hy]
  ret_mem y hy := L₂.ret_mem _ (L₁.ret_mem y hy)
  ret y hy := by
    have h1 := L₁.τ_pos y hy
    have h2 := L₂.τ_pos _ (L₁.ret_mem y hy)
    simp only [show ¬ (L₁.τ y + L₂.τ (L₁.P y) ≤ L₁.τ y) by linarith, ↓reduceIte,
      add_sub_cancel_left, Function.comp_apply]
    exact L₂.ret _ (L₁.ret_mem y hy)
  avoid y hy t ht := by
    have hm := L₁.ret_mem y hy
    rcases lt_trichotomy t (L₁.τ y) with h | h | h
    · simp only [h.le, ↓reduceIte]
      exact L₁.avoid y hy t ⟨ht.1, h⟩
    · subst h
      simp only [le_refl, ↓reduceIte, L₁.ret y hy]
      exact hmid _ hm
    · simp only [show ¬ t ≤ L₁.τ y from not_le.mpr h, ↓reduceIte]
      exact L₂.avoid _ hm _ ⟨by linarith, by linarith [ht.2]⟩

@[simp] theorem LegMap.comp_P {f : ℝ × ℝ → ℝ × ℝ} {σ₁ σ₂ σ₃ : ℝ → ℝ × ℝ} {I₁ I₂ I₃ : Set ℝ}
    {W : Set (ℝ × ℝ)} (L₁ : LegMap f σ₁ σ₂ I₁ I₂ W) (L₂ : LegMap f σ₂ σ₃ I₂ I₃ W)
    (hmid : ∀ z ∈ I₂, σ₂ z ∉ W) : (L₁.comp L₂ hmid).P = L₂.P ∘ L₁.P := rfl

/-- The horizontal sections `y = w ≥ 1` miss the window `{0} × (0, 1)`. -/
theorem sec_not_mem_window {w : ℝ} (hw : 1 ≤ w) (s : ℝ) :
    sec w s ∉ verticalSection 0 '' yzWindow := by
  rintro ⟨y, hy, he⟩
  have : y = w := by simpa [sec, verticalSection] using congrArg Prod.snd he
  have h1 : y < 1 := hy.2
  linarith

end H16Num
