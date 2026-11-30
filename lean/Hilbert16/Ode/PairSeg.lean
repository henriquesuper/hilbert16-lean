/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.PairChain

/-!
# Divided differences of the Poincaré map on a segment (milestone M5)

`yz_seg_divDiff`: from an M4 segment certificate (`checkChainAff` + `ACross`) and a pair
certificate with the same steps (`checkChainP` + `PCross`), **every** local Poincaré map `Φ`
satisfies `m (y₂ − y₁) ≤ Φ.P y₂ − Φ.P y₁ ≤ M (y₂ − y₁)` for `y₁ < y₂` in the segment.
-/

open Set

namespace H16Num

/-- Initial pair state for the segment: midpoint `(0, c + ρδ)`, divided difference `(0, 1)`. -/
def pairSeg (p m r : ℕ) : KF2 := ((AF.z, AF.z), ((segBox m r).2, AF.ofB ⟨false, 2 ^ p, 0⟩))

/-- `yz_seg_return`, keeping the solution on the whole certified interval. -/
theorem yz_seg_return2 {p m r : ℕ} {ss : List AStepData} {d : ACross} (hr : 0 < r)
    (hc : checkChainAff p (yzQB p) (segBox m r) ss = true)
    (hx : d.check p (yzQB p) (chainLastAff (segBox m r) ss) = true)
    (hlo : 0 < (d.Pln : ℝ) / d.Pld) (hhi : (d.Phn : ℝ) / d.Phd < 1) :
    ∀ y ∈ Icc (((m : ℝ) - r) / 2 ^ p) (((m : ℝ) + r) / 2 ^ p),
      ∃ γ : ℝ → ℝ × ℝ,
        IsIntegralCurveOn γ (aut yzQ.field) (Icc 0 (chainTimeAff ss + d.step.toSD.h)) ∧
        ∃ τ ∈ Ioo (chainTimeAff ss + d.t1 p) (chainTimeAff ss + d.t2 p),
          ReturnAt yuZengSystem.toFun (verticalSection 0) yzWindow y γ τ (γ τ).2 := by
  intro y hy
  obtain ⟨δ, hδ, hX⟩ := mem_segBox hr hy
  have hQ := yzQB_encl p
  obtain ⟨exC, allC⟩ := checkChainAff_sound hQ hδ ss _ hc
  obtain ⟨exX, allX⟩ := ACross.check_sound hQ hx hδ
  have hT : 0 ≤ chainTimeAff ss := chainTime_nonneg _
  have hh : 0 ≤ d.step.toSD.h := by unfold StepData.h; positivity
  obtain ⟨γ₁, h0₁, hγ₁⟩ := exC _ hX
  have hend := (allC γ₁ hγ₁ (by rw [h0₁]; exact hX)).1
  obtain ⟨γ₂, h0₂, hγ₂⟩ := exX _ hend
  set γ := fun t => if t ≤ chainTimeAff ss then γ₁ t else γ₂ (t - chainTimeAff ss)
  have hγ : IsIntegralCurveOn γ (aut yzQ.field) (Icc 0 (chainTimeAff ss + d.step.toSD.h)) :=
    IsIntegralCurveOn.glue hT hh hγ₁ hγ₂ h0₂
  have h0 : γ 0 = ((0 : ℝ), y) := by simp [γ, hT, h0₁]
  have hγC : IsIntegralCurveOn γ (aut yzQ.field) (Icc 0 (chainTimeAff ss)) :=
    hγ.mono (Icc_subset_Icc le_rfl (by linarith))
  obtain ⟨hlast, hav⟩ := allC γ hγC (by rw [h0]; exact hX)
  obtain ⟨τ', ⟨hτ1, hτ2⟩, hx0, -, hpos, hPlo, hPhi, ht2h⟩ :=
    allX _ (IsIntegralCurveOn.shift hT hγ) (by simpa using hlast)
  have ht1 : 0 ≤ d.t1 p := by unfold ACross.t1; positivity
  refine ⟨γ, hγ, chainTimeAff ss + τ', ⟨by linarith, by linarith⟩,
    ⟨by linarith, ?_, ?_, ⟨by linarith, by linarith⟩, ?_, ?_⟩⟩
  · rw [← yzQ_field]; exact hγ.mono (Icc_subset_Icc le_rfl (by linarith))
  · rw [h0]; rfl
  · simp only [verticalSection]; exact Prod.ext hx0 rfl
  · intro t ht
    refine offW_not_mem ?_ (fun z hz => hz.1)
    by_cases hts : t ≤ chainTimeAff ss
    · exact hav t ⟨ht.1, hts⟩
    · have := hpos (t - chainTimeAff ss) ⟨by linarith [not_le.mp hts], by linarith [ht.2]⟩
      intro h0'; simp only [add_sub_cancel] at this; exact absurd h0' this.ne'

theorem DDOn.mono {P : ℝ → ℝ} {m M m' M' a b : ℝ} (h : DDOn P m M a b) (hm : m' ≤ m)
    (hM : M ≤ M') : DDOn P m' M' a b := by
  intro y₁ hy₁ y₂ hy₂ hlt
  obtain ⟨l, u⟩ := h y₁ hy₁ y₂ hy₂ hlt
  have : 0 < y₂ - y₁ := by linarith
  constructor <;> nlinarith

lemma yzQ_b₂ : yzQ.b₂ = 0 := by simp [yzQ]
lemma yzQ_b₅ : yzQ.b₅ = 0 := by simp [yzQ]

/-- **Divided differences of `P` on one segment.** -/
theorem yz_seg_divDiff {p m r kk : ℕ} {ss : List AStepData} {d : ACross} (hr : 0 < r)
    (hc : checkChainAff p (yzQB p) (segBox m r) ss = true)
    (hx : d.check p (yzQB p) (chainLastAff (segBox m r) ss) = true)
    (hlo : 0 < (d.Pln : ℝ) / d.Pld) (hhi : (d.Phn : ℝ) / d.Phd < 1)
    {ps : List PStepData} {pc : PCross} (hkk : r * r ≤ 2 * kk * 2 ^ p)
    (hpc : checkChainP p (yzQB p) ⟨false, kk, kk⟩ ⟨false, 0, r⟩ (pairSeg p m r) ps = true)
    (hT : chainTimeP ps = chainTimeAff ss)
    (hpx : pc.check p (yzQB p) ⟨false, kk, kk⟩ ⟨false, 0, r⟩ (chainLastP (pairSeg p m r) ps) = true)
    (hH : pc.step.hn = d.step.hn ∧ pc.step.hd = d.step.hd) (hcr : pc.c = d.c ∧ pc.r = d.r)
    {a b u v : ℝ} (Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow a b)
    (huv : Icc u v ⊆ Icc a b) (hseg : Icc u v ⊆ Icc (((m : ℝ) - r) / 2 ^ p) (((m : ℝ) + r) / 2 ^ p)) :
    DDOn Φ.P ((pc.mn : ℝ) / pc.md) ((pc.Mn : ℝ) / pc.Md) u v := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hu : (0 : ℝ) < 2 ^ p := by positivity
  set ε := y₂ - y₁ with hεdef
  have hε : 0 < ε := by linarith
  have s₁ := hseg hy₁
  have s₂ := hseg hy₂
  have hεR : ε ≤ 2 * ((⟨false, 0, r⟩ : B).r : ℝ) / 2 ^ p := by
    simp only; rw [mul_div_assoc]
    have : ((m : ℝ) + r) / 2 ^ p - ((m : ℝ) - r) / 2 ^ p = 2 * ((r : ℝ) / 2 ^ p) := by ring
    linarith [s₁.1, s₂.2]
  have hε2 : ε / 2 ≤ (r : ℝ) / 2 ^ p := by
    have : ((m : ℝ) + r) / 2 ^ p - ((m : ℝ) - r) / 2 ^ p = 2 * ((r : ℝ) / 2 ^ p) := by ring
    linarith [s₁.1, s₂.2]
  have hR : ∀ x : ℝ, |x| ≤ ε / 2 → B.Mem p ⟨false, 0, r⟩ x := by
    intro x hx
    simp only [B.Mem, val, zval, Nat.cast_zero, Int.cast_zero, zero_div, sub_zero]
    exact hx.trans hε2
  have hR₁ : B.Mem p ⟨false, 0, r⟩ (-(ε / 2)) := hR _ (by rw [abs_neg, abs_of_pos (by linarith)])
  have hR₂ : B.Mem p ⟨false, 0, r⟩ (ε / 2) := hR _ (by rw [abs_of_pos (by linarith)])
  have hK : B.Mem p ⟨false, kk, kk⟩ (ε ^ 2 / 4) := by
    simp only [B.Mem, val, zval, Int.cast_natCast]
    have hkkR : ((r : ℝ) * r) ≤ 2 * kk * 2 ^ p := by exact_mod_cast hkk
    have hsq : ε ^ 2 / 4 ≤ ((r : ℝ) / 2 ^ p) ^ 2 := by
      have : ε ^ 2 / 4 = (ε / 2) ^ 2 := by ring
      rw [this]; exact pow_le_pow_left₀ (by linarith) hε2 2
    have h2 : ((r : ℝ) / 2 ^ p) ^ 2 ≤ 2 * (kk : ℝ) / 2 ^ p := by
      rw [div_pow, div_le_div_iff₀ (by positivity) hu]
      have : (r : ℝ) ^ 2 * 2 ^ p ≤ 2 * kk * 2 ^ p * 2 ^ p := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hkkR hu.le
      calc (r : ℝ) ^ 2 * 2 ^ p ≤ 2 * kk * 2 ^ p * 2 ^ p := this
        _ = 2 * kk * (2 ^ p) ^ 2 := by ring
    have h3 : ε ^ 2 / 4 ≤ 2 * (kk : ℝ) / 2 ^ p := hsq.trans h2
    have h4 : 2 * (kk : ℝ) / 2 ^ p = 2 * ((kk : ℝ) / 2 ^ p) := by ring
    have h5 : 0 ≤ ε ^ 2 / 4 := by positivity
    rw [abs_le]; constructor <;> linarith
  -- M4 returns for both points
  obtain ⟨γ₁, hγ₁, τ₁, hτ₁, hR1⟩ := yz_seg_return2 hr hc hx hlo hhi y₁ s₁
  obtain ⟨γ₂, hγ₂, τ₂, hτ₂, hR2⟩ := yz_seg_return2 hr hc hx hlo hhi y₂ s₂
  obtain ⟨-, eP₁⟩ := LocalPoincareMap.eq_of_return yuZengSystem_locallyLipschitz Φ
    (injOn_verticalSection 0 yzWindow) (huv hy₁) hR1.solves le_rfl hR1.τ_pos hR1.init hR1.ret
    hR1.ret_mem hR1.avoid
  obtain ⟨-, eP₂⟩ := LocalPoincareMap.eq_of_return yuZengSystem_locallyLipschitz Φ
    (injOn_verticalSection 0 yzWindow) (huv hy₂) hR2.solves le_rfl hR2.τ_pos hR2.init hR2.ret
    hR2.ret_mem hR2.avoid
  rw [eP₁, eP₂]
  have hx₁ : (γ₁ τ₁).1 = 0 := by have := congrArg Prod.fst hR1.ret; simpa [verticalSection] using this
  have hx₂ : (γ₂ τ₂).1 = 0 := by have := congrArg Prod.fst hR2.ret; simpa [verticalSection] using this
  have i₁ : γ₁ 0 = ((0 : ℝ), y₁) := hR1.init
  have i₂ : γ₂ 0 = ((0 : ℝ), y₂) := hR2.init
  -- initial pair state
  obtain ⟨δ, hδ, hXm⟩ := mem_segBox (p := p) (m := m) hr (y := (y₁ + y₂) / 2)
    ⟨by linarith [s₁.1, s₂.1], by linarith [s₁.2, s₂.2]⟩
  have h0 : PMem p δ ε (pairSeg p m r) (γ₁ 0) (γ₂ 0) := by
    rw [i₁, i₂]
    refine ⟨⟨by simpa [pairSeg] using AF.mem_z p δ, by simpa [pairSeg] using AF.mem_z p δ⟩, ⟨hXm.2, ?_⟩⟩
    have : (y₂ - y₁) / ε = 1 := div_self hε.ne'
    change AF.Mem p δ (AF.ofB ⟨false, 2 ^ p, 0⟩) ((y₂ - y₁) / ε)
    rw [this]
    refine AF.mem_ofB ?_
    simp [B.Mem, val, zval, hu.ne']
  -- the pair chain
  have hT0 : 0 ≤ chainTimeAff ss := chainTime_nonneg _
  have hh : 0 ≤ d.step.toSD.h := by unfold StepData.h; positivity
  have hmono : Icc 0 (chainTimeP ps) ⊆ Icc 0 (chainTimeAff ss + d.step.toSD.h) :=
    Icc_subset_Icc le_rfl (by rw [hT]; linarith)
  have hQ := yzQB_encl p
  have hch := checkChainP_sound hQ hδ hε hK hR₁ hR₂ ps _ hpc γ₁ γ₂ (hγ₁.mono hmono)
    (hγ₂.mono hmono) h0
  rw [hT] at hch
  -- the pair crossing
  have hstepH : (pc.step.cert (chainLastP (pairSeg p m r) ps)).h = d.step.toSD.h := by
    simp only [PStep.h, PStepData.cert, StepData.h, AStepData.toSD, hH.1, hH.2]
  have hs₁' := IsIntegralCurveOn.shift hT0 hγ₁
  have hs₂' := IsIntegralCurveOn.shift hT0 hγ₂
  rw [← hstepH] at hs₁' hs₂'
  have ht : pc.t1 p = d.t1 p ∧ pc.t2 p = d.t2 p := by
    constructor <;> simp only [PCross.t1, PCross.t2, ACross.t1, ACross.t2, hcr.1, hcr.2]
  have m₁ : τ₁ - chainTimeAff ss ∈ Icc (pc.t1 p) (pc.t2 p) := by
    rw [ht.1, ht.2]; exact ⟨by linarith [hτ₁.1], by linarith [hτ₁.2]⟩
  have m₂ : τ₂ - chainTimeAff ss ∈ Icc (pc.t1 p) (pc.t2 p) := by
    rw [ht.1, ht.2]; exact ⟨by linarith [hτ₂.1], by linarith [hτ₂.2]⟩
  have := PCross.sound hQ yzQ_b₂ yzQ_b₅ hpx hδ hε hK hR₁ hR₂ hεR hs₁' hs₂'
    (by simpa using hch) m₁ m₂ (by simpa using hx₁) (by simpa using hx₂)
  simpa using this

end H16Num
