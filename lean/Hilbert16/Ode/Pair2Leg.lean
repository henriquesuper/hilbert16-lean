/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.AffLeg
import Hilbert16.Ode.WindowGen

/-!
# Divided differences of a leg map from an order-2 pair run (milestone M6, cycle 4)

The leg analogue of `yz_seg_divDiffQ` (`Pair2Seg`). Two solutions start on the level line
`u₁ = w₁` at `(w₁, y₁)`, `(w₁, y₂)`; an order-2 pair chain (`checkChainQ`, started at `pairSegQL`)
encloses their midpoint and divided difference up to the crossing step. On the crossing step the
pair Taylor enclosure at the crossing-time ball `Tb = [t₁, t₂]` gives the divided difference
`D = (Γ₂ − Γ₁)/ε` and a box `B` containing both solutions for every `t ∈ [t₁, t₂]`. The general
window lemma `windowGen` (F₁ < 0 on `B`, `F₂/F₁ ∈ [R_l, R_h]` on `B`) then bounds the divided
difference of the crossing values.

* `winGenB`, `winGenB_sound`: the Bool check of `F₁ < 0`, of `R_l F₁ > F₂ > R_h F₁` (that is,
  `F₂/F₁ ∈ (R_l, R_h)`, without dividing balls) and of `d₂ − ρ d₁ ∈ [m, M]` at both ends
  `ρ = R_l, R_h` (enough, since it is affine in `ρ`).
* `yz_leg_divDiffQ`: the bound `m (y₂ − y₁) ≤ (Γ₂ s₂).2 − (Γ₁ s₁).2 ≤ M (y₂ − y₁)` for any two
  solutions from the segment and any crossing times `s₁, s₂` of `u₁ = w₂` in the window.
-/

open Set

namespace H16Num

/-! ### The window check -/

/-- `F₁ < 0` on the box `X`, `F₂/F₁ ∈ [Rl, Rh]` on `X`, and `d₂ − ρ d₁ ∈ [mn/md, Mn/Md]` for
`d₁ ∈ D1`, `d₂ ∈ D2`, `ρ ∈ {Rl, Rh}`. -/
def winGenB (p : ℕ) (QB : QF B) (D1 D2 : B) (X : B × B) (Rln Rhn : ℤ) (Rld Rhd : ℕ)
    (mn Mn : ℤ) (md Md : ℕ) : Bool :=
  let F := fieldB p QB X
  let Rl := B.ofRat p Rln Rld
  let Rh := B.ofRat p Rhn Rhd
  F.1.negB && (B.sub (B.mul p Rh F.1) F.2).negB && (B.sub F.2 (B.mul p Rl F.1)).negB &&
  (B.sub D2 (B.mul p Rl D1)).geRatB p mn md && (B.sub D2 (B.mul p Rh D1)).geRatB p mn md &&
  (B.sub D2 (B.mul p Rl D1)).leRatB p Mn Md && (B.sub D2 (B.mul p Rh D1)).leRatB p Mn Md

theorem winGenB_sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {D1 D2 : B}
    {X : B × B} {Rln Rhn : ℤ} {Rld Rhd : ℕ} {mn Mn : ℤ} {md Md : ℕ}
    (h : winGenB p QB D1 D2 X Rln Rhn Rld Rhd mn Mn md Md = true) :
    (∀ q, Mem2 p X q → (Q.field q).1 < 0) ∧
    (∀ q, Mem2 p X q → ∀ q', Mem2 p X q' →
      (Q.field q').2 / (Q.field q).1 ∈ Icc ((Rln : ℝ) / Rld) ((Rhn : ℝ) / Rhd)) ∧
    (∀ d₁ d₂ ρ, B.Mem p D1 d₁ → B.Mem p D2 d₂ → ρ ∈ Icc ((Rln : ℝ) / Rld) ((Rhn : ℝ) / Rhd) →
      (mn : ℝ) / md ≤ d₂ - ρ * d₁ ∧ d₂ - ρ * d₁ ≤ (Mn : ℝ) / Md) := by
  simp only [winGenB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hF1, hRh⟩, hRl⟩, g1⟩, g2⟩, l1⟩, l2⟩ := h
  have mRl := B.mem_ofRat p Rln Rld
  have mRh := B.mem_ofRat p Rhn Rhd
  have hneg : ∀ q, Mem2 p X q → (Q.field q).1 < 0 := fun q hq =>
    B.neg_of_negB p hF1 (fieldB_sound hQ hq).1
  refine ⟨hneg, ?_, ?_⟩
  · intro q hq q' hq'
    have hF := fieldB_sound hQ hq
    have hF' := fieldB_sound hQ hq'
    have a := B.neg_of_negB p hRh (B.mem_sub p (B.mem_mul p mRh hF.1) hF'.2)
    have b := B.neg_of_negB p hRl (B.mem_sub p hF'.2 (B.mem_mul p mRl hF.1))
    have hf := hneg q hq
    constructor
    · rw [le_div_iff_of_neg hf]; linarith
    · rw [div_le_iff_of_neg hf]; linarith
  · intro d₁ d₂ ρ h1 h2 hρ
    have al := B.ge_of_geRatB p g1 (B.mem_sub p h2 (B.mem_mul p mRl h1))
    have ah := B.ge_of_geRatB p g2 (B.mem_sub p h2 (B.mem_mul p mRh h1))
    have bl := B.le_of_leRatB p l1 (B.mem_sub p h2 (B.mem_mul p mRl h1))
    have bh := B.le_of_leRatB p l2 (B.mem_sub p h2 (B.mem_mul p mRh h1))
    rcases le_total 0 d₁ with hd | hd
    · constructor <;> nlinarith [hρ.1, hρ.2]
    · constructor <;> nlinarith [hρ.1, hρ.2]

/-! ### The pair-leg theorem -/

/-- **Divided differences of a leg map, pointwise form, any pair start `Z₀`.** -/
theorem yz_leg_divDiffQ_G {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q)
    {Z₀ : KQ2} {r kk : ℕ} (hr : 0 < r) (hkk : r * r ≤ 2 * kk * 2 ^ p)
    {ps : List PStepDataQ} {cs : PStepDataQ}
    (hpc : checkChainQ p QB ⟨false, kk, kk⟩ ⟨false, 0, r⟩ Z₀ ps = true)
    (hcs : (cs.cert (chainLastQ Z₀ ps)).check p QB ⟨false, kk, kk⟩
      ⟨false, 0, r⟩ = true)
    {c rr : ℕ} {o : KQ2} {D1 D2 : B} {X : B × B}
    (ho : (cs.cert (chainLastQ Z₀ ps)).outAt p QB ⟨false, kk, kk⟩
      ⟨false, c, rr⟩ = o)
    (hwd : (Q2.hull o.1.2, Q2.hull o.2.2, posBQ p ⟨false, 0, r⟩ o.1, posBQ p ⟨false, 0, r⟩ o.2) =
      (D1, D2, X.1, X.2))
    {Rln Rhn mn Mn : ℤ} {Rld Rhd md Md : ℕ}
    (hwin : winGenB p QB D1 D2 X Rln Rhn Rld Rhd mn Mn md Md = true)
    (ht2 : ((c + rr : ℕ) : ℝ) / 2 ^ p ≤ (cs.hn : ℝ) / cs.hd)
    {y₁ y₂ : ℝ} (hlt : y₁ < y₂) (hε2' : (y₂ - y₁) / 2 ≤ (r : ℝ) / 2 ^ p)
    {Γ₁ Γ₂ : ℝ → ℝ × ℝ} {w₂ : ℝ}
    (hγ₁ : IsIntegralCurveOn Γ₁ (aut Q.field) (Icc 0 (chainTimeQ ps + (cs.hn : ℝ) / cs.hd)))
    (hγ₂ : IsIntegralCurveOn Γ₂ (aut Q.field) (Icc 0 (chainTimeQ ps + (cs.hn : ℝ) / cs.hd)))
    (hZ : ∃ δ : ℝ, |δ| ≤ 1 ∧ ∀ η : ℝ, PMemQ p δ η (y₂ - y₁) Z₀ (Γ₁ 0) (Γ₂ 0))
    {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Icc (chainTimeQ ps + ((c - rr : ℕ) : ℝ) / 2 ^ p)
      (chainTimeQ ps + ((c + rr : ℕ) : ℝ) / 2 ^ p))
    (hs₂ : s₂ ∈ Icc (chainTimeQ ps + ((c - rr : ℕ) : ℝ) / 2 ^ p)
      (chainTimeQ ps + ((c + rr : ℕ) : ℝ) / 2 ^ p))
    (hx₁ : (Γ₁ s₁).1 = w₂) (hx₂ : (Γ₂ s₂).1 = w₂) (hrc : rr ≤ c) :
    (mn : ℝ) / md * (y₂ - y₁) ≤ (Γ₂ s₂).2 - (Γ₁ s₁).2 ∧
      (Γ₂ s₂).2 - (Γ₁ s₁).2 ≤ (Mn : ℝ) / Md * (y₂ - y₁) := by
  have hu : (0 : ℝ) < 2 ^ p := by positivity
  set ε := y₂ - y₁ with hεdef
  have hε : 0 < ε := by linarith
  -- κ-ring data, exactly as in `yz_seg_divDiffQ`
  have hε2 : ε / 2 ≤ (r : ℝ) / 2 ^ p := hε2'
  have hR : ∀ x : ℝ, |x| ≤ ε / 2 → B.Mem p ⟨false, 0, r⟩ x := by
    intro x hx
    simp only [B.Mem, val, zval, Nat.cast_zero, Int.cast_zero, zero_div, sub_zero]
    exact hx.trans hε2
  have hR₁ : B.Mem p ⟨false, 0, r⟩ (-(ε / 2)) := hR _ (by rw [abs_neg, abs_of_pos (by linarith)])
  have hR₂ : B.Mem p ⟨false, 0, r⟩ (ε / 2) := hR _ (by rw [abs_of_pos (by linarith)])
  have h3 : ε ^ 2 / 4 ≤ 2 * (kk : ℝ) / 2 ^ p := by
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
    exact hsq.trans h2
  have hK : B.Mem p ⟨false, kk, kk⟩ (ε ^ 2 / 4) := by
    simp only [B.Mem, val, zval, Int.cast_natCast]
    have h4 : 2 * (kk : ℝ) / 2 ^ p = 2 * ((kk : ℝ) / 2 ^ p) := by ring
    have h5 : 0 ≤ ε ^ 2 / 4 := by positivity
    rw [abs_le]; constructor <;> linarith
  obtain ⟨δ, hδ, hZδ⟩ := hZ
  have hkk0 : (0 : ℝ) < ((2 * kk : ℕ) : ℝ) := by
    have : 0 < 2 * kk := by
      rcases Nat.eq_zero_or_pos kk with h | h
      · subst h; simp at hkk; omega
      · omega
    exact_mod_cast this
  set η := (ε ^ 2 / 4) / (((2 * kk : ℕ) : ℝ) / 2 ^ p) with hηdef
  have hKη : Q2.Mem p δ η (Q2.kappaB ⟨false, kk, kk⟩) (ε ^ 2 / 4) := Q2.mem_kappa p (2 * kk) δ hkk0
  have hη₀ : 0 ≤ η := by positivity
  have hη₁ : η ≤ 1 := by
    rw [hηdef, div_le_one (by positivity)]; push_cast; linarith
  have h0 : PMemQ p δ η ε Z₀ (Γ₁ 0) (Γ₂ 0) := hZδ η
  -- the pair chain, up to the crossing step
  set Tc := chainTimeQ ps with hTc
  have hT0 : 0 ≤ Tc := chainTime_nonneg _
  have hmono : Icc 0 Tc ⊆ Icc 0 (Tc + (cs.hn : ℝ) / cs.hd) :=
    Icc_subset_Icc le_rfl (by have : 0 ≤ (cs.hn : ℝ) / cs.hd := (by positivity); linarith)
  have hch := checkChainQ_sound hQ hδ hη₀ hη₁ hε hK hKη hR₁ hR₂ ps _ hpc Γ₁ Γ₂ (hγ₁.mono hmono)
    (hγ₂.mono hmono) h0
  -- the crossing step, shifted to start at Tc
  set sc := cs.cert (chainLastQ Z₀ ps) with hsc
  have hsch : sc.h = (cs.hn : ℝ) / cs.hd := rfl
  have hs₁' := IsIntegralCurveOn.shift hT0 hγ₁
  have hs₂' := IsIntegralCurveOn.shift hT0 hγ₂
  rw [← hsch] at hs₁' hs₂'
  unfold PStepQ.check at hcs
  simp only [Bool.and_eq_true] at hcs
  obtain ⟨⟨⟨⟨⟨ha, hdap⟩, -⟩, -⟩, -⟩, -⟩ := hcs
  have hch' : PMemQ p δ η ε sc.Z₀ ((fun t => Γ₁ (Tc + t)) 0) ((fun t => Γ₂ (Tc + t)) 0) := by
    simp only [add_zero]; exact hch
  obtain ⟨-, hoS⟩ := PStepQ.sound hQ ha hdap hδ hη₀ hη₁ hε hK hKη hR₁ hR₂ hs₁' hs₂' hch'
  simp only [Prod.mk.injEq] at hwd
  obtain ⟨eD1, eD2, eX1, eX2⟩ := hwd
  -- enclosures on the crossing-time window [Tc + t₁, Tc + t₂]
  have hrcR : ((c - rr : ℕ) : ℝ) = (c : ℝ) - rr := by push_cast [Nat.cast_sub hrc]; ring
  have winB : ∀ t ∈ Icc (Tc + ((c - rr : ℕ) : ℝ) / 2 ^ p) (Tc + ((c + rr : ℕ) : ℝ) / 2 ^ p),
      PMemQ p δ η ε o (Γ₁ t) (Γ₂ t) := by
    intro t ht
    have h1 : 0 ≤ t - Tc := by
      have : 0 ≤ ((c - rr : ℕ) : ℝ) / 2 ^ p := by positivity
      linarith [ht.1]
    have h2 : t - Tc ≤ sc.h := by rw [hsch]; linarith [ht.2]
    have hTb : B.Mem p ⟨false, c, rr⟩ (t - Tc) := by
      have a1 := ht.1; have a2 := ht.2
      rw [hrcR, sub_div] at a1; push_cast at a2; rw [add_div] at a2
      simp only [B.Mem, val, zval, Int.cast_natCast]
      rw [abs_le]; constructor <;> linarith
    have := hoS (t - Tc) ⟨h1, h2⟩ _ hTb
    rw [hsc, ho] at this
    simpa using this
  have hBset : ∀ t ∈ Icc (Tc + ((c - rr : ℕ) : ℝ) / 2 ^ p) (Tc + ((c + rr : ℕ) : ℝ) / 2 ^ p),
      Γ₁ t ∈ {q | Mem2 p X q} := by
    intro t ht
    have hw := winB t ht
    refine ⟨?_, ?_⟩
    · rw [← eX1]; exact (mem_posBQ hδ hη₀ hη₁ hε.ne' hR₁ hR₂ hw.1).1
    · rw [← eX2]; exact (mem_posBQ hδ hη₀ hη₁ hε.ne' hR₁ hR₂ hw.2).1
  have hDset : ∀ t ∈ Icc (Tc + ((c - rr : ℕ) : ℝ) / 2 ^ p) (Tc + ((c + rr : ℕ) : ℝ) / 2 ^ p),
      ((Γ₂ t).1 - (Γ₁ t).1) / ε ∈ {x | B.Mem p D1 x} ∧
        ((Γ₂ t).2 - (Γ₁ t).2) / ε ∈ {x | B.Mem p D2 x} := by
    intro t ht
    have hw := winB t ht
    exact ⟨by rw [← eD1]; exact Q2.mem_hull hδ hη₀ hη₁ hw.1.2,
      by rw [← eD2]; exact Q2.mem_hull hδ hη₀ hη₁ hw.2.2⟩
  obtain ⟨hneg, hRq, hbnd⟩ := winGenB_sound hQ hwin
  have hγw : IsIntegralCurveOn Γ₁ (aut Q.field)
      (Icc (Tc + ((c - rr : ℕ) : ℝ) / 2 ^ p) (Tc + ((c + rr : ℕ) : ℝ) / 2 ^ p)) := by
    refine hγ₁.mono (Icc_subset_Icc ?_ (by linarith))
    have : 0 ≤ ((c - rr : ℕ) : ℝ) / 2 ^ p := by positivity
    linarith
  obtain ⟨d₁, hd₁, d₂, hd₂, ρ, hρ, e⟩ :=
    windowGen (w := w₂) hε.ne' hγw hs₁ hs₂ hx₁ hx₂ hBset (fun q hq => hneg q hq) hDset
      (fun q hq q' hq' => hRq q hq q' hq')
  obtain ⟨lo, hi⟩ := hbnd d₁ d₂ ρ hd₁ hd₂ hρ
  rw [← e] at lo hi
  constructor
  · have := mul_le_mul_of_nonneg_right lo hε.le
    rwa [div_mul_cancel₀ _ hε.ne'] at this
  · have := mul_le_mul_of_nonneg_right hi hε.le
    rwa [div_mul_cancel₀ _ hε.ne'] at this

/-- **Divided differences of a leg map, pointwise form** (start on the level line `u₁ = w₁`). -/
theorem yz_leg_divDiffQ {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q)
    {w₁ : ℤ} {cneg : Bool} {m r kk : ℕ} (hr : 0 < r) (hkk : r * r ≤ 2 * kk * 2 ^ p)
    {ps : List PStepDataQ} {cs : PStepDataQ}
    (hpc : checkChainQ p QB ⟨false, kk, kk⟩ ⟨false, 0, r⟩ (pairSegQL p w₁ cneg m r) ps = true)
    (hcs : (cs.cert (chainLastQ (pairSegQL p w₁ cneg m r) ps)).check p QB ⟨false, kk, kk⟩
      ⟨false, 0, r⟩ = true)
    {c rr : ℕ} {o : KQ2} {D1 D2 : B} {X : B × B}
    (ho : (cs.cert (chainLastQ (pairSegQL p w₁ cneg m r) ps)).outAt p QB ⟨false, kk, kk⟩
      ⟨false, c, rr⟩ = o)
    (hwd : (Q2.hull o.1.2, Q2.hull o.2.2, posBQ p ⟨false, 0, r⟩ o.1, posBQ p ⟨false, 0, r⟩ o.2) =
      (D1, D2, X.1, X.2))
    {Rln Rhn mn Mn : ℤ} {Rld Rhd md Md : ℕ}
    (hwin : winGenB p QB D1 D2 X Rln Rhn Rld Rhd mn Mn md Md = true)
    (ht2 : ((c + rr : ℕ) : ℝ) / 2 ^ p ≤ (cs.hn : ℝ) / cs.hd)
    {y₁ y₂ : ℝ} (hlt : y₁ < y₂)
    (hy₁ : y₁ ∈ Icc (((zval cneg m : ℤ) : ℝ) / 2 ^ p - (r : ℝ) / 2 ^ p)
      (((zval cneg m : ℤ) : ℝ) / 2 ^ p + (r : ℝ) / 2 ^ p))
    (hy₂ : y₂ ∈ Icc (((zval cneg m : ℤ) : ℝ) / 2 ^ p - (r : ℝ) / 2 ^ p)
      (((zval cneg m : ℤ) : ℝ) / 2 ^ p + (r : ℝ) / 2 ^ p))
    {Γ₁ Γ₂ : ℝ → ℝ × ℝ} {w₂ : ℝ}
    (hγ₁ : IsIntegralCurveOn Γ₁ (aut Q.field) (Icc 0 (chainTimeQ ps + (cs.hn : ℝ) / cs.hd)))
    (hγ₂ : IsIntegralCurveOn Γ₂ (aut Q.field) (Icc 0 (chainTimeQ ps + (cs.hn : ℝ) / cs.hd)))
    (i₁ : Γ₁ 0 = ((w₁ : ℝ), y₁)) (i₂ : Γ₂ 0 = ((w₁ : ℝ), y₂))
    {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Icc (chainTimeQ ps + ((c - rr : ℕ) : ℝ) / 2 ^ p)
      (chainTimeQ ps + ((c + rr : ℕ) : ℝ) / 2 ^ p))
    (hs₂ : s₂ ∈ Icc (chainTimeQ ps + ((c - rr : ℕ) : ℝ) / 2 ^ p)
      (chainTimeQ ps + ((c + rr : ℕ) : ℝ) / 2 ^ p))
    (hx₁ : (Γ₁ s₁).1 = w₂) (hx₂ : (Γ₂ s₂).1 = w₂) (hrc : rr ≤ c) :
    (mn : ℝ) / md * (y₂ - y₁) ≤ (Γ₂ s₂).2 - (Γ₁ s₁).2 ∧
      (Γ₂ s₂).2 - (Γ₁ s₁).2 ≤ (Mn : ℝ) / Md * (y₂ - y₁) := by
  obtain ⟨δ, hδ, hXm⟩ := mem_segBoxL (p := p) (w := w₁) (cneg := cneg) (m := m) hr
    (v := (y₁ + y₂) / 2) ⟨by linarith [hy₁.1, hy₂.1], by linarith [hy₁.2, hy₂.2]⟩
  refine yz_leg_divDiffQ_G hQ hr hkk hpc hcs ho hwd hwin ht2 hlt (by linarith [hy₁.1, hy₂.2])
    hγ₁ hγ₂ ⟨δ, hδ, fun η => ?_⟩ hs₁ hs₂ hx₁ hx₂ hrc
  rw [i₁, i₂]
  exact pmem_pairSegQL rfl (by linarith) hXm

end H16Num
