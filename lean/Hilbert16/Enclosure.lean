/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Poincare
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Monotone

/-!
# A priori (Euler) enclosures for planar integral curves

This is the analytic kernel of a validated ODE integrator: the
“first-order Picard” or *a priori enclosure* step.

Let `B = [xl, xu] × [yl, yu]` be a box on which the field `f` is bounded
componentwise, `a₁ ≤ f₁ ≤ b₁`, `a₂ ≤ f₂ ≤ b₂`. If the starting point is
strictly inside `B` and the Euler predictions `γ 0 + h·[a, b]` stay
strictly inside `B`, then the integral curve stays in `B` for all
`t ∈ [0, h]`, and in fact `γ t ∈ γ 0 + t·[a, b]` componentwise.

Combined with a sound interval extension of `f` (see
`Hilbert16.IntervalArith` and `Hilbert16.ShiFamily`), every hypothesis is
a finite list of rational inequalities, checkable by `norm_num`/`decide`.

No `sorry` is used in this file.
-/

open Set

/-- The point `p` lies in the closed box `[xl, xu] × [yl, yu]`. -/
def InBox (xl xu yl yu : ℝ) (p : ℝ × ℝ) : Prop :=
  xl ≤ p.1 ∧ p.1 ≤ xu ∧ yl ≤ p.2 ∧ p.2 ≤ yu

/-- The point `p` lies in the open box `(xl, xu) × (yl, yu)`. -/
def InOpenBox (xl xu yl yu : ℝ) (p : ℝ × ℝ) : Prop :=
  xl < p.1 ∧ p.1 < xu ∧ yl < p.2 ∧ p.2 < yu

lemma InOpenBox.inBox {xl xu yl yu : ℝ} {p : ℝ × ℝ} (h : InOpenBox xl xu yl yu p) :
    InBox xl xu yl yu p :=
  ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

/-- A linear prediction `c + t·a` stays strictly above `l` on `[0, h]` as
soon as it does at both endpoints. -/
lemma lt_add_mul_of_endpoints {l c a h t : ℝ} (h0 : l < c) (hh : l < c + h * a)
    (ht : t ∈ Icc 0 h) : l < c + t * a := by
  rcases le_total 0 a with ha | ha
  · nlinarith [ht.1]
  · nlinarith [ht.2]

lemma add_mul_lt_of_endpoints {u c b h t : ℝ} (h0 : c < u) (hh : c + h * b < u)
    (ht : t ∈ Icc 0 h) : c + t * b < u := by
  rcases le_total 0 b with hb | hb
  · nlinarith [ht.2]
  · nlinarith [ht.1]

/-- Mean value step: if the curve stays in the box on `(0, t)`, then each
coordinate at time `t` is within the Euler prediction. -/
lemma IsIntegralCurve.coord_bounds_of_inBox {f : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsIntegralCurve γ (aut f)) {xl xu yl yu a₁ b₁ a₂ b₂ : ℝ}
    (hF : ∀ p, InBox xl xu yl yu p →
      a₁ ≤ (f p).1 ∧ (f p).1 ≤ b₁ ∧ a₂ ≤ (f p).2 ∧ (f p).2 ≤ b₂)
    {t : ℝ} (ht : 0 < t) (hin : ∀ u ∈ Ioo 0 t, InBox xl xu yl yu (γ u)) :
    (γ 0).1 + t * a₁ ≤ (γ t).1 ∧ (γ t).1 ≤ (γ 0).1 + t * b₁ ∧
      (γ 0).2 + t * a₂ ≤ (γ t).2 ∧ (γ t).2 ≤ (γ 0).2 + t * b₂ := by
  have hd : ∀ u, HasDerivAt γ (f (γ u)) u := fun u => hγ u
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  -- first coordinate
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope (fun u => (γ u).1) (fun u => (f (γ u)).1)
    ht (continuous_fst.comp hc).continuousOn (fun u _ => (hd u).fst)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope (fun u => (γ u).2) (fun u => (f (γ u)).2)
    ht (continuous_snd.comp hc).continuousOn (fun u _ => (hd u).snd)
  have e₁ : (γ t).1 - (γ 0).1 = t * (f (γ c₁)).1 := by
    rw [hs₁, sub_zero]; field_simp
  have e₂ : (γ t).2 - (γ 0).2 = t * (f (γ c₂)).2 := by
    rw [hs₂, sub_zero]; field_simp
  obtain ⟨l₁, u₁, -, -⟩ := hF _ (hin c₁ hc₁)
  obtain ⟨-, -, l₂, u₂⟩ := hF _ (hin c₂ hc₂)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **A priori enclosure (Euler box) theorem.** Under the box bounds on the
field and the strict Euler-prediction conditions at `t = 0` and `t = h`,
the integral curve stays in the open box on `[0, h]`, with the Euler
bounds `γ 0 + t·a ≤ γ t ≤ γ 0 + t·b` componentwise. -/
theorem IsIntegralCurve.euler_enclosure {f : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsIntegralCurve γ (aut f)) {h : ℝ}
    {xl xu yl yu a₁ b₁ a₂ b₂ : ℝ}
    (hF : ∀ p, InBox xl xu yl yu p →
      a₁ ≤ (f p).1 ∧ (f p).1 ≤ b₁ ∧ a₂ ≤ (f p).2 ∧ (f p).2 ≤ b₂)
    (h0 : InOpenBox xl xu yl yu (γ 0))
    (hhx : xl < (γ 0).1 + h * a₁ ∧ (γ 0).1 + h * b₁ < xu)
    (hhy : yl < (γ 0).2 + h * a₂ ∧ (γ 0).2 + h * b₂ < yu) :
    ∀ t ∈ Icc 0 h, InOpenBox xl xu yl yu (γ t) ∧
      (γ 0).1 + t * a₁ ≤ (γ t).1 ∧ (γ t).1 ≤ (γ 0).1 + t * b₁ ∧
      (γ 0).2 + t * a₂ ≤ (γ t).2 ∧ (γ t).2 ≤ (γ 0).2 + t * b₂ := by
  have hc : Continuous γ :=
    continuous_iff_continuousAt.mpr fun u => (hγ u).continuousAt
  -- Euler bounds imply strict membership, at any time in `[0, h]`.
  have strict_of_bounds : ∀ t ∈ Icc 0 h,
      ((γ 0).1 + t * a₁ ≤ (γ t).1 ∧ (γ t).1 ≤ (γ 0).1 + t * b₁ ∧
        (γ 0).2 + t * a₂ ≤ (γ t).2 ∧ (γ t).2 ≤ (γ 0).2 + t * b₂) →
      InOpenBox xl xu yl yu (γ t) := by
    intro t ht hb
    obtain ⟨b1, b2, b3, b4⟩ := hb
    exact ⟨(lt_add_mul_of_endpoints h0.1 hhx.1 ht).trans_le b1,
      b2.trans_lt (add_mul_lt_of_endpoints h0.2.1 hhx.2 ht),
      (lt_add_mul_of_endpoints h0.2.2.1 hhy.1 ht).trans_le b3,
      b4.trans_lt (add_mul_lt_of_endpoints h0.2.2.2 hhy.2 ht)⟩
  -- Step 1: the curve never leaves the open box on `[0, h]`.
  have hstay : ∀ t ∈ Icc 0 h, InOpenBox xl xu yl yu (γ t) := by
    by_contra hcon
    push Not at hcon
    let S : Set ℝ := Icc 0 h ∩ {t | ¬ InOpenBox xl xu yl yu (γ t)}
    have hSne : S.Nonempty := by
      obtain ⟨t, ht, hnt⟩ := hcon
      exact ⟨t, ht, hnt⟩
    have hSclosed : IsClosed S := by
      refine isClosed_Icc.inter ?_
      have : {t | ¬ InOpenBox xl xu yl yu (γ t)} =
          {t | (γ t).1 ≤ xl} ∪ {t | xu ≤ (γ t).1} ∪ {t | (γ t).2 ≤ yl} ∪ {t | yu ≤ (γ t).2} := by
        ext t
        simp only [InOpenBox, mem_ofPred_eq, mem_union, not_and_or, not_lt]
        tauto
      rw [this]
      have c1 : Continuous fun t => (γ t).1 := continuous_fst.comp hc
      have c2 : Continuous fun t => (γ t).2 := continuous_snd.comp hc
      exact (((isClosed_le c1 continuous_const).union (isClosed_le continuous_const c1)).union
        (isClosed_le c2 continuous_const)).union (isClosed_le continuous_const c2)
    have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    set ts := sInf S with hts
    have htsS : ts ∈ S := hSclosed.csInf_mem hSne hbdd
    have hts0 : 0 < ts := by
      rcases htsS.1.1.lt_or_eq with h' | h'
      · exact h'
      · exfalso; apply htsS.2; rw [← h']; exact h0
    have hin : ∀ u ∈ Ioo 0 ts, InBox xl xu yl yu (γ u) := by
      intro u hu
      have huI : u ∈ Icc 0 h := ⟨hu.1.le, hu.2.le.trans htsS.1.2⟩
      by_contra hnot
      have : u ∈ S := ⟨huI, fun hopen => hnot hopen.inBox⟩
      exact absurd (csInf_le hbdd this) (not_le.mpr hu.2)
    exact htsS.2 (strict_of_bounds ts htsS.1
      (hγ.coord_bounds_of_inBox hF hts0 hin))
  -- Step 2: the Euler bounds hold on `[0, h]`.
  intro t ht
  refine ⟨hstay t ht, ?_⟩
  rcases ht.1.lt_or_eq with htpos | ht0
  · exact hγ.coord_bounds_of_inBox hF htpos fun u hu =>
      (hstay u ⟨hu.1.le, hu.2.le.trans ht.2⟩).inBox
  · subst ht0; simp
