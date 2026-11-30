/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.Chain
import Hilbert16.ShiFamily

/-!
# The Yu–Zeng field as a `QF`, and certified chains for it (milestone M2)
-/

open Set

namespace H16Num

/-- Yu–Zeng coefficients (`λ = −2·10⁻⁸`, `δ = −1/10`, `ε = −1/1000`). -/
noncomputable def yzQ : QF ℝ where
  a₁ := ((-1 : ℤ) : ℝ) / (50000000 : ℕ)
  a₂ := ((-1 : ℤ) : ℝ)
  a₃ := ((-10 : ℤ) : ℝ)
  a₄ := ((49 : ℤ) : ℝ) / (10 : ℕ)
  a₅ := ((1 : ℤ) : ℝ)
  b₁ := ((1 : ℤ) : ℝ)
  b₂ := ((0 : ℤ) : ℝ)
  b₃ := ((1 : ℤ) : ℝ)
  b₄ := ((-6027 : ℤ) : ℝ) / (250 : ℕ)
  b₅ := ((0 : ℤ) : ℝ)

/-- Ball coefficients at precision `p`. -/
def yzQB (p : ℕ) : QF B where
  a₁ := B.ofRat p (-1) 50000000
  a₂ := B.ofInt p (-1)
  a₃ := B.ofInt p (-10)
  a₄ := B.ofRat p 49 10
  a₅ := B.ofInt p 1
  b₁ := B.ofInt p 1
  b₂ := B.ofInt p 0
  b₃ := B.ofInt p 1
  b₄ := B.ofRat p (-6027) 250
  b₅ := B.ofInt p 0

theorem yzQB_encl (p : ℕ) : QF.Encl p (yzQB p) yzQ :=
  ⟨B.mem_ofRat p _ _, B.mem_ofInt p _, B.mem_ofInt p _, B.mem_ofRat p _ _, B.mem_ofInt p _,
   B.mem_ofInt p _, B.mem_ofInt p _, B.mem_ofInt p _, B.mem_ofRat p _ _, B.mem_ofInt p _⟩

theorem yzQ_field : yzQ.field = yuZengSystem.toFun := by
  funext q
  rw [yuZengSystem, shiFamily_toFun]
  simp only [QF.field, yzQ, yzLam, yzδ, yzε]
  push_cast
  ext <;> ring

/-- **Chain soundness for the Yu–Zeng field.** -/
theorem yuZeng_chain_sound {p : ℕ} {X₀ : B × B} {ss : List StepData}
    (hc : checkChain p (yzQB p) X₀ ss = true) :
    (∀ q, Mem2 p X₀ q → ∃ γ : ℝ → ℝ × ℝ, γ 0 = q ∧
        IsIntegralCurveOn γ (aut yuZengSystem.toFun) (Icc 0 (chainTime ss))) ∧
    (∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (aut yuZengSystem.toFun) (Icc 0 (chainTime ss)) →
        Mem2 p X₀ (γ 0) →
        (ss ≠ [] → ∀ t ∈ Icc 0 (chainTime ss), InChainE p ss (γ t)) ∧
        Mem2 p (chainLast X₀ ss) (γ (chainTime ss))) := by
  have := checkChain_sound (yzQB_encl p) ss X₀ hc
  rwa [yzQ_field] at this

/-- Real-number bounds from a ball, checked by the kernel (`B.toFI` once). -/
def ballInRat (p : ℕ) (b : B) (ln : ℤ) (ld : ℕ) (un : ℤ) (ud : ℕ) : Bool :=
  b.geRatB p ln ld && b.leRatB p un ud

theorem ballInRat_sound {p : ℕ} {b : B} {ln un : ℤ} {ld ud : ℕ}
    (h : ballInRat p b ln ld un ud = true) {x : ℝ} (hx : B.Mem p b x) :
    (ln : ℝ) / ld ≤ x ∧ x ≤ (un : ℝ) / ud := by
  simp only [ballInRat, Bool.and_eq_true] at h
  exact ⟨B.ge_of_geRatB p h.1 hx, B.le_of_leRatB p h.2 hx⟩

/-- All steps have the same size `hn/hd`. -/
def uniformStep (hn hd : ℕ) (ss : List StepData) : Bool := ss.all fun s => s.hn == hn && s.hd == hd

theorem chainTime_uniform {hn hd : ℕ} :
    ∀ {ss : List StepData}, uniformStep hn hd ss = true → chainTime ss = ss.length * ((hn : ℝ) / hd)
  | [], _ => by simp [chainTime]
  | s :: ss, h => by
    simp only [uniformStep, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [chainTime, chainTime_uniform h3, StepData.h, h1, h2, List.length_cons]
    push_cast; ring

/-- The initial box contains the point `(0, 30561/10⁶)`. -/
theorem mem2_start (p : ℕ) :
    Mem2 p (B.ofInt p 0, B.ofRat p 30561 1000000) ((0 : ℝ), (30561 / 1000000 : ℝ)) := by
  refine ⟨by simpa using B.mem_ofInt p 0, ?_⟩
  have := B.mem_ofRat p 30561 1000000
  push_cast at this
  exact this

end H16Num
