/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.PairSeg

/-!
# Chain rule for divided-difference bounds (milestone M6, cycle 4)

The return map of cycle 4 is the composition of nine leg maps between sections. With all leg
factors oriented positively (spec: `notes/c4_design.md` §3.2, `notes/c4_measure.md` §4.7), the
divided differences of a composition are the products
`[P ∘ Q](y₁, y₂) = [P](Q y₁, Q y₂) · [Q](y₁, y₂)`, which turns into bounds `m₂ m₁`, `M₂ M₁`.

## Main results (no `sorry`)

* `DDOn.strictMonoOn`: `0 < m` makes `P` strictly increasing.
* `DDOn.mapsTo`: `DDOn P m M lo hi`, `0 < m`, `c ≤ P lo`, `P hi ≤ d` give
  `MapsTo P (Icc lo hi) (Icc c d)` (the image interval comes from endpoint runs, §4.2).
* `DDOn.comp`: the chain rule.
* `DDOn.comp_of_endpoints`: one chain-rule step with the image interval from endpoint bounds, in
  the form used to compose legs 2 and 3 (`legs23_example` with the measured leg slopes as
  hypotheses).
-/

open Set

namespace H16Num

theorem DDOn.strictMonoOn {P : ℝ → ℝ} {m M a b : ℝ} (h : DDOn P m M a b) (hm : 0 < m) :
    StrictMonoOn P (Icc a b) := by
  intro y₁ h₁ y₂ h₂ hlt
  have := (h y₁ h₁ y₂ h₂ hlt).1
  nlinarith

/-- **Image interval from the endpoints.** -/
theorem DDOn.mapsTo {P : ℝ → ℝ} {m M lo hi c d : ℝ} (h : DDOn P m M lo hi) (hm : 0 < m)
    (hc : c ≤ P lo) (hd : P hi ≤ d) : MapsTo P (Icc lo hi) (Icc c d) := by
  intro y hy
  have hmono := (h.strictMonoOn hm).monotoneOn
  have hlo : lo ∈ Icc lo hi := ⟨le_rfl, hy.1.trans hy.2⟩
  have hhi : hi ∈ Icc lo hi := ⟨hy.1.trans hy.2, le_rfl⟩
  exact ⟨hc.trans (hmono hlo hy hy.1), (hmono hy hhi hy.2).trans hd⟩

/-- **Chain rule for divided-difference bounds** (positive factors). -/
theorem DDOn.comp {P Q : ℝ → ℝ} {m₁ M₁ m₂ M₂ a b c d : ℝ}
    (hQ : DDOn Q m₁ M₁ a b) (hm₁ : 0 < m₁) (hmaps : MapsTo Q (Icc a b) (Icc c d))
    (hP : DDOn P m₂ M₂ c d) (hm₂ : 0 < m₂) :
    DDOn (P ∘ Q) (m₂ * m₁) (M₂ * M₁) a b := by
  intro y₁ h₁ y₂ h₂ hlt
  obtain ⟨q₁, q₂⟩ := hQ y₁ h₁ y₂ h₂ hlt
  have hd : 0 < y₂ - y₁ := sub_pos.mpr hlt
  have hQlt : Q y₁ < Q y₂ := by nlinarith
  obtain ⟨p₁, p₂⟩ := hP (Q y₁) (hmaps h₁) (Q y₂) (hmaps h₂) hQlt
  have hdQ : 0 < Q y₂ - Q y₁ := sub_pos.mpr hQlt
  have hM₂ : 0 < M₂ := by nlinarith
  simp only [Function.comp]
  constructor
  · -- m₂ m₁ Δ ≤ m₂ ΔQ ≤ ΔP
    have : m₂ * (m₁ * (y₂ - y₁)) ≤ m₂ * (Q y₂ - Q y₁) := mul_le_mul_of_nonneg_left q₁ hm₂.le
    nlinarith
  · -- ΔP ≤ M₂ ΔQ ≤ M₂ M₁ Δ
    have : M₂ * (Q y₂ - Q y₁) ≤ M₂ * (M₁ * (y₂ - y₁)) := mul_le_mul_of_nonneg_left q₂ hM₂.le
    nlinarith

/-- **One chain-rule step with the image interval from endpoint bounds.** The leg map `P₁` on
`[lo₁, hi₁]` lands in `[lo₂, hi₂]` because its endpoint values do, and the next leg map `P₂` is
bounded there. This is the shape of the composition of legs 2 and 3 of cycle 4. -/
theorem DDOn.comp_of_endpoints {P₁ P₂ : ℝ → ℝ} {m₁ M₁ m₂ M₂ lo₁ hi₁ lo₂ hi₂ : ℝ}
    (h₁ : DDOn P₁ m₁ M₁ lo₁ hi₁) (hm₁ : 0 < m₁) (hlo : lo₂ ≤ P₁ lo₁) (hhi : P₁ hi₁ ≤ hi₂)
    (h₂ : DDOn P₂ m₂ M₂ lo₂ hi₂) (hm₂ : 0 < m₂) :
    DDOn (P₂ ∘ P₁) (m₂ * m₁) (M₂ * M₁) lo₁ hi₁ :=
  h₁.comp hm₁ (h₁.mapsTo hm₁ hlo hhi) h₂ hm₂

/-- **Legs 2 and 3, with hypotheses.** With the slopes measured by the (untrusted) generator,
leg 2 in `[2.901, 2.993]` and leg 3 in `[3.448, 3.467]` (`notes/c4_measure.md` §2), the
composition has divided differences in `[10.0, 10.38]`. The leg bounds become theorems once
`CrossLevel`, `SegLine` and `Pair2Leg` connect the certificates of a private branch. -/
theorem legs23_example {P₂ P₃ : ℝ → ℝ} {lo₁ hi₁ lo₂ hi₂ : ℝ}
    (h₂ : DDOn P₂ (2901 / 1000) (2993 / 1000) lo₁ hi₁) (hlo : lo₂ ≤ P₂ lo₁) (hhi : P₂ hi₁ ≤ hi₂)
    (h₃ : DDOn P₃ (3448 / 1000) (3467 / 1000) lo₂ hi₂) :
    DDOn (P₃ ∘ P₂) 10 (1038 / 100) lo₁ hi₁ :=
  (DDOn.comp_of_endpoints h₂ (by norm_num) hlo hhi h₃ (by norm_num)).mono (by norm_num)
    (by norm_num)

end H16Num
