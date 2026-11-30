/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.LegCert
import Hilbert16.Ode.AngularTube

/-!
# Closing cycle 4: from nine leg maps to a `BracketCert` (milestone M6, closure items 5–8)

The return map of cycle 4 is the composition of nine leg maps
`S0 → S1 → ⋯ → S8 → S0` (`notes/c4_formats.md` §1.1, original coordinates, S4–S6 with flipped
parameters):

| section | map | | section | map |
|---|---|---|---|---|
| S0 | `verticalSection 0`, `(0, s)` | | S5, S6 | `secN 50`, `secN 10`, `(−s, w)` |
| S1, S2, S3 | `sec 1`, `sec 10`, `sec 50`, `(s, w)` | | S7, S8 | `vsec 4`, `vsec 1`, `(v, s)` |
| S4 | `vsecN 0`, `(0, −s)` | | | |

`c4_bracketCert_of_legs` takes the nine `LegMap`s (as `legMap_of_certs_G` produces them), their
divided-difference bounds, the lower bound on the first leg's time, the arcs in their boxes and
one kernel-checked `tubeOK` on all boxes, and builds:

* the composed leg map `S0 → S0` and the closed `LocalPoincareMap` on `verticalSection 0` and
  `yzWindow` (`LegMap.toLPM`);
* the five fields of `BracketCert`: `lt`, `sign` (the last image interval lies in `(a, b)`),
  `divDiff` (`DDOn.comp` eight times; `M = ∏ Mᵢ < 1`), `τ_lb` (first leg), and `tube` (the angular
  route about `(0, 1)`: `arc_W1_of_tubeOK`, `tube_of_arc_subset_U₁`).

When the leg data arrive, only the instantiation remains.
-/

open Set

namespace H16Num

/-! ### Sections and the window -/

/-- The horizontal section `y = w` with flipped parameter: `s ↦ (−s, w)` (S5, S6). -/
def secN (w : ℝ) (s : ℝ) : ℝ × ℝ := (-s, w)

/-- The vertical section `x = v`: `s ↦ (v, s)` (S7, S8). -/
def vsec (v : ℝ) (s : ℝ) : ℝ × ℝ := (v, s)

/-- The vertical section `x = v` with flipped parameter: `s ↦ (v, −s)` (S4). -/
def vsecN (v : ℝ) (s : ℝ) : ℝ × ℝ := (v, -s)

theorem secN_not_mem_window {w : ℝ} (hw : 1 ≤ w) (s : ℝ) :
    secN w s ∉ verticalSection 0 '' yzWindow := by
  rintro ⟨y, hy, he⟩
  have : y = w := by simpa [secN, verticalSection] using congrArg Prod.snd he
  have h1 : y < 1 := hy.2
  linarith

theorem vsec_not_mem_window {v : ℝ} (hv : v ≠ 0) (s : ℝ) :
    vsec v s ∉ verticalSection 0 '' yzWindow := by
  rintro ⟨y, -, he⟩
  exact hv (by simpa [vsec, verticalSection] using (congrArg Prod.fst he).symm)

theorem vsecN_not_mem_window {s : ℝ} (hs : s ≤ -1) :
    vsecN 0 s ∉ verticalSection 0 '' yzWindow := by
  rintro ⟨y, hy, he⟩
  have : y = -s := by simpa [vsecN, verticalSection] using congrArg Prod.snd he
  have h1 : y < 1 := hy.2
  linarith

/-! ### Composition facts -/

theorem LegMap.comp_τ_ge {f : ℝ × ℝ → ℝ × ℝ} {σ₁ σ₂ σ₃ : ℝ → ℝ × ℝ} {I₁ I₂ I₃ : Set ℝ}
    {W : Set (ℝ × ℝ)} (L₁ : LegMap f σ₁ σ₂ I₁ I₂ W) (L₂ : LegMap f σ₂ σ₃ I₂ I₃ W)
    (hmid : ∀ z ∈ I₂, σ₂ z ∉ W) {y : ℝ} (hy : y ∈ I₁) :
    L₁.τ y ≤ (L₁.comp L₂ hmid).τ y := by
  change L₁.τ y ≤ L₁.τ y + L₂.τ (L₁.P y)
  linarith [L₂.τ_pos _ (L₁.ret_mem y hy)]

/-- The arc of a composition lies in the concatenation of the two legs' box lists. -/
theorem LegMap.comp_arc {f : ℝ × ℝ → ℝ × ℝ} {σ₁ σ₂ σ₃ : ℝ → ℝ × ℝ} {I₁ I₂ I₃ : Set ℝ}
    {W : Set (ℝ × ℝ)} (L₁ : LegMap f σ₁ σ₂ I₁ I₂ W) (L₂ : LegMap f σ₂ σ₃ I₂ I₃ W)
    (hmid : ∀ z ∈ I₂, σ₂ z ∉ W) {p : ℕ} {es₁ es₂ : List (B × B)}
    (h₁ : ∀ y ∈ I₁, ∀ t ∈ Icc 0 (L₁.τ y), ∃ e ∈ es₁, Mem2 p e (L₁.orbit y t))
    (h₂ : ∀ z ∈ I₂, ∀ t ∈ Icc 0 (L₂.τ z), ∃ e ∈ es₂, Mem2 p e (L₂.orbit z t)) :
    ∀ y ∈ I₁, ∀ t ∈ Icc 0 ((L₁.comp L₂ hmid).τ y),
      ∃ e ∈ es₁ ++ es₂, Mem2 p e ((L₁.comp L₂ hmid).orbit y t) := by
  intro y hy t ht
  have hτ : (L₁.comp L₂ hmid).τ y = L₁.τ y + L₂.τ (L₁.P y) := rfl
  rw [hτ] at ht
  change ∃ e ∈ es₁ ++ es₂, Mem2 p e
    (if t ≤ L₁.τ y then L₁.orbit y t else L₂.orbit (L₁.P y) (t - L₁.τ y))
  by_cases htt : t ≤ L₁.τ y
  · obtain ⟨e, he, hm⟩ := h₁ y hy t ⟨ht.1, htt⟩
    exact ⟨e, List.mem_append.mpr (Or.inl he), by simpa [htt] using hm⟩
  · obtain ⟨e, he, hm⟩ := h₂ _ (L₁.ret_mem y hy) (t - L₁.τ y)
      ⟨by linarith [not_le.mp htt], by linarith [ht.2]⟩
    exact ⟨e, List.mem_append.mpr (Or.inr he), by simpa [htt] using hm⟩

/-- A closed leg map on a section, landing in the window, is a local Poincaré map. -/
def LegMap.toLPM {f : ℝ × ℝ → ℝ × ℝ} {σ : ℝ → ℝ × ℝ} {J I : Set ℝ} {a b : ℝ}
    (L : LegMap f σ σ (Icc a b) I (σ '' J)) (hsub : Icc a b ⊆ J) (hI : I ⊆ J) :
    LocalPoincareMap f σ J a b :=
  ⟨L.P, L.τ, L.orbit, hsub, L.τ_pos, L.solves, L.init, fun y hy => hI (L.ret_mem y hy), L.ret,
    L.avoid⟩

/-- The bridge between `Angular.W₁` and the box-checked `wc yzQ 0 1`. -/
theorem W₁_yuZeng_eq_wc (q : ℝ × ℝ) : Angular.W₁ yuZengSystem.toFun q = wc yzQ 0 1 q := by
  simp [Angular.W₁, wc, yzQ_field]

/-- The conclusion of `arc_W1_of_tubeOK` says exactly that the arc lies in `U₁`. -/
theorem arc_subset_U₁_of_arcW {a b : ℝ}
    {Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow a b} {y : ℝ}
    (h : ∀ t ∈ Icc 0 (Φ.τ y), wc yzQ 0 1 (Φ.orbit y t) < 0 ∧
      ((Φ.orbit y t).1 = 0 → (Φ.orbit y t).2 ∉ Iic a ∪ Icc b 1)) :
    Φ.orbit y '' Icc 0 (Φ.τ y) ⊆ Angular.U₁ yuZengSystem.toFun a b := by
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨hw, hx⟩ := h t ht
  refine ⟨?_, fun hK => ?_⟩
  · change Angular.W₁ yuZengSystem.toFun (Φ.orbit y t) < 0
    rw [W₁_yuZeng_eq_wc]
    exact hw
  · simp only [Angular.K₁, mem_prod, mem_singleton_iff] at hK
    exact hx hK.1 hK.2

/-! ### The closure theorem -/

/-- **Cycle 4 from nine leg maps.** -/
theorem c4_bracketCert_of_legs {a b : ℝ} (hab : a < b) (ha : 0 < a) (hb : b < 1)
    {lo₁ hi₁ lo₂ hi₂ lo₃ hi₃ lo₄ hi₄ lo₅ hi₅ lo₆ hi₆ lo₇ hi₇ lo₈ hi₈ lo₉ hi₉ : ℝ}
    (L₁ : LegMap yuZengSystem.toFun (verticalSection 0) (sec 1) (Icc a b) (Icc lo₁ hi₁)
      (verticalSection 0 '' yzWindow))
    (L₂ : LegMap yuZengSystem.toFun (sec 1) (sec 10) (Icc lo₁ hi₁) (Icc lo₂ hi₂)
      (verticalSection 0 '' yzWindow))
    (L₃ : LegMap yuZengSystem.toFun (sec 10) (sec 50) (Icc lo₂ hi₂) (Icc lo₃ hi₃)
      (verticalSection 0 '' yzWindow))
    (L₄ : LegMap yuZengSystem.toFun (sec 50) (vsecN 0) (Icc lo₃ hi₃) (Icc lo₄ hi₄)
      (verticalSection 0 '' yzWindow))
    (L₅ : LegMap yuZengSystem.toFun (vsecN 0) (secN 50) (Icc lo₄ hi₄) (Icc lo₅ hi₅)
      (verticalSection 0 '' yzWindow))
    (L₆ : LegMap yuZengSystem.toFun (secN 50) (secN 10) (Icc lo₅ hi₅) (Icc lo₆ hi₆)
      (verticalSection 0 '' yzWindow))
    (L₇ : LegMap yuZengSystem.toFun (secN 10) (vsec 4) (Icc lo₆ hi₆) (Icc lo₇ hi₇)
      (verticalSection 0 '' yzWindow))
    (L₈ : LegMap yuZengSystem.toFun (vsec 4) (vsec 1) (Icc lo₇ hi₇) (Icc lo₈ hi₈)
      (verticalSection 0 '' yzWindow))
    (L₉ : LegMap yuZengSystem.toFun (vsec 1) (verticalSection 0) (Icc lo₈ hi₈) (Icc lo₉ hi₉)
      (verticalSection 0 '' yzWindow))
    (h₄ : hi₄ ≤ -1) (h₉lo : a < lo₉) (h₉hi : hi₉ < b)
    {m₁ M₁ m₂ M₂ m₃ M₃ m₄ M₄ m₅ M₅ m₆ M₆ m₇ M₇ m₈ M₈ m₉ M₉ : ℝ}
    (d₁ : DDOn L₁.P m₁ M₁ a b) (d₂ : DDOn L₂.P m₂ M₂ lo₁ hi₁) (d₃ : DDOn L₃.P m₃ M₃ lo₂ hi₂)
    (d₄ : DDOn L₄.P m₄ M₄ lo₃ hi₃) (d₅ : DDOn L₅.P m₅ M₅ lo₄ hi₄) (d₆ : DDOn L₆.P m₆ M₆ lo₅ hi₅)
    (d₇ : DDOn L₇.P m₇ M₇ lo₆ hi₆) (d₈ : DDOn L₈.P m₈ M₈ lo₇ hi₇) (d₉ : DDOn L₉.P m₉ M₉ lo₈ hi₈)
    (p₁ : 0 < m₁) (p₂ : 0 < m₂) (p₃ : 0 < m₃) (p₄ : 0 < m₄) (p₅ : 0 < m₅) (p₆ : 0 < m₆)
    (p₇ : 0 < m₇) (p₈ : 0 < m₈) (p₉ : 0 < m₉)
    (hM : M₉ * (M₈ * (M₇ * (M₆ * (M₅ * (M₄ * (M₃ * (M₂ * M₁))))))) < 1)
    {c : ℝ} (hc : 0 < c) (hτ : ∀ y ∈ Icc a b, c ≤ L₁.τ y)
    {p fuel : ℕ} {es₁ es₂ es₃ es₄ es₅ es₆ es₇ es₈ es₉ : List (B × B)}
    (a₁ : ∀ y ∈ Icc a b, ∀ t ∈ Icc 0 (L₁.τ y), ∃ e ∈ es₁, Mem2 p e (L₁.orbit y t))
    (a₂ : ∀ y ∈ Icc lo₁ hi₁, ∀ t ∈ Icc 0 (L₂.τ y), ∃ e ∈ es₂, Mem2 p e (L₂.orbit y t))
    (a₃ : ∀ y ∈ Icc lo₂ hi₂, ∀ t ∈ Icc 0 (L₃.τ y), ∃ e ∈ es₃, Mem2 p e (L₃.orbit y t))
    (a₄ : ∀ y ∈ Icc lo₃ hi₃, ∀ t ∈ Icc 0 (L₄.τ y), ∃ e ∈ es₄, Mem2 p e (L₄.orbit y t))
    (a₅ : ∀ y ∈ Icc lo₄ hi₄, ∀ t ∈ Icc 0 (L₅.τ y), ∃ e ∈ es₅, Mem2 p e (L₅.orbit y t))
    (a₆ : ∀ y ∈ Icc lo₅ hi₅, ∀ t ∈ Icc 0 (L₆.τ y), ∃ e ∈ es₆, Mem2 p e (L₆.orbit y t))
    (a₇ : ∀ y ∈ Icc lo₆ hi₆, ∀ t ∈ Icc 0 (L₇.τ y), ∃ e ∈ es₇, Mem2 p e (L₇.orbit y t))
    (a₈ : ∀ y ∈ Icc lo₇ hi₇, ∀ t ∈ Icc 0 (L₈.τ y), ∃ e ∈ es₈, Mem2 p e (L₈.orbit y t))
    (a₉ : ∀ y ∈ Icc lo₈ hi₈, ∀ t ∈ Icc 0 (L₉.τ y), ∃ e ∈ es₉, Mem2 p e (L₉.orbit y t))
    (hok : tubeOK p (yzQB p) 0 1 false fuel
      (es₁ ++ es₂ ++ es₃ ++ es₄ ++ es₅ ++ es₆ ++ es₇ ++ es₈ ++ es₉) = true) :
    ∃ Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow a b, BracketCert Φ := by
  -- the intermediate sections miss the window
  have k₁ : ∀ z ∈ Icc lo₁ hi₁, sec 1 z ∉ verticalSection 0 '' yzWindow :=
    fun z _ => sec_not_mem_window (by norm_num) z
  have k₂ : ∀ z ∈ Icc lo₂ hi₂, sec 10 z ∉ verticalSection 0 '' yzWindow :=
    fun z _ => sec_not_mem_window (by norm_num) z
  have k₃ : ∀ z ∈ Icc lo₃ hi₃, sec 50 z ∉ verticalSection 0 '' yzWindow :=
    fun z _ => sec_not_mem_window (by norm_num) z
  have k₄ : ∀ z ∈ Icc lo₄ hi₄, vsecN 0 z ∉ verticalSection 0 '' yzWindow :=
    fun z hz => vsecN_not_mem_window (hz.2.trans h₄)
  have k₅ : ∀ z ∈ Icc lo₅ hi₅, secN 50 z ∉ verticalSection 0 '' yzWindow :=
    fun z _ => secN_not_mem_window (by norm_num) z
  have k₆ : ∀ z ∈ Icc lo₆ hi₆, secN 10 z ∉ verticalSection 0 '' yzWindow :=
    fun z _ => secN_not_mem_window (by norm_num) z
  have k₇ : ∀ z ∈ Icc lo₇ hi₇, vsec 4 z ∉ verticalSection 0 '' yzWindow :=
    fun z _ => vsec_not_mem_window (by norm_num) z
  have k₈ : ∀ z ∈ Icc lo₈ hi₈, vsec 1 z ∉ verticalSection 0 '' yzWindow :=
    fun z _ => vsec_not_mem_window (by norm_num) z
  -- the composition, step by step
  set C₂ := L₁.comp L₂ k₁
  set C₃ := C₂.comp L₃ k₂
  set C₄ := C₃.comp L₄ k₃
  set C₅ := C₄.comp L₅ k₄
  set C₆ := C₅.comp L₆ k₅
  set C₇ := C₆.comp L₇ k₆
  set C₈ := C₇.comp L₈ k₇
  set C₉ := C₈.comp L₉ k₈
  have hsub : Icc a b ⊆ yzWindow := fun y hy => ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩
  have hI₉ : Icc lo₉ hi₉ ⊆ Ioo a b := fun y hy => ⟨h₉lo.trans_le hy.1, hy.2.trans_lt h₉hi⟩
  set Φ := C₉.toLPM hsub (hI₉.trans fun y hy => hsub (Ioo_subset_Icc_self hy))
  -- divided differences of the composed map
  have e₂ := d₁.comp p₁ L₁.ret_mem d₂ p₂
  have e₃ := e₂.comp (mul_pos p₂ p₁) C₂.ret_mem d₃ p₃
  have e₄ := e₃.comp (by positivity) C₃.ret_mem d₄ p₄
  have e₅ := e₄.comp (by positivity) C₄.ret_mem d₅ p₅
  have e₆ := e₅.comp (by positivity) C₅.ret_mem d₆ p₆
  have e₇ := e₆.comp (by positivity) C₆.ret_mem d₇ p₇
  have e₈ := e₇.comp (by positivity) C₇.ret_mem d₈ p₈
  have e₉ := e₈.comp (by positivity) C₈.ret_mem d₉ p₉
  have hmpos : 0 < m₉ * (m₈ * (m₇ * (m₆ * (m₅ * (m₄ * (m₃ * (m₂ * m₁))))))) := by positivity
  -- the arc in the boxes
  have b₂ := LegMap.comp_arc L₁ L₂ k₁ a₁ a₂
  have b₃ := LegMap.comp_arc C₂ L₃ k₂ b₂ a₃
  have b₄ := LegMap.comp_arc C₃ L₄ k₃ b₃ a₄
  have b₅ := LegMap.comp_arc C₄ L₅ k₄ b₄ a₅
  have b₆ := LegMap.comp_arc C₅ L₆ k₅ b₅ a₆
  have b₇ := LegMap.comp_arc C₆ L₇ k₆ b₆ a₇
  have b₈ := LegMap.comp_arc C₇ L₈ k₇ b₇ a₈
  have b₉ := LegMap.comp_arc C₈ L₉ k₈ b₈ a₉
  refine ⟨Φ, ⟨hab, ?_, ⟨_, _, hmpos, Or.inl hM, e₉⟩, ⟨c, hc, fun y hy => ?_⟩, ?_⟩⟩
  · -- sign: the return lands in (a, b)
    have hA := hI₉ (C₉.ret_mem a ⟨le_rfl, hab.le⟩)
    have hB := hI₉ (C₉.ret_mem b ⟨hab.le, le_rfl⟩)
    have h1 : 0 < Φ.P a - a := by change 0 < C₉.P a - a; linarith [hA.1]
    have h2 : Φ.P b - b < 0 := by change C₉.P b - b < 0; linarith [hB.2]
    nlinarith
  · -- τ_lb: the first leg alone
    have t₂ := LegMap.comp_τ_ge L₁ L₂ k₁ hy
    have t₃ := LegMap.comp_τ_ge C₂ L₃ k₂ hy
    have t₄ := LegMap.comp_τ_ge C₃ L₄ k₃ hy
    have t₅ := LegMap.comp_τ_ge C₄ L₅ k₄ hy
    have t₆ := LegMap.comp_τ_ge C₅ L₆ k₅ hy
    have t₇ := LegMap.comp_τ_ge C₆ L₇ k₆ hy
    have t₈ := LegMap.comp_τ_ge C₇ L₈ k₇ hy
    have t₉ := LegMap.comp_τ_ge C₈ L₉ k₈ hy
    change c ≤ C₉.τ y
    linarith [hτ y hy]
  · -- tube: angular route about (0, 1)
    intro y hy hfix
    exact Angular.tube_of_arc_subset_U₁ a b ha.le
      (arc_subset_U₁_of_arcW (arc_W1_of_tubeOK Φ hy hfix (b₉ y (Ioo_subset_Icc_self hy)) hok))

end H16Num
