/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.DividedDiff
import Hilbert16.Ode.AffStep

/-!
# Pairs of solutions: generic κ-ring, Taylor for jet sequences, window lemma (milestone M5)

* `kArG A K`: the κ-ring over any arithmetic `A`; `kArG_sound`: sound for pairs of reals
  (midpoint, `ε`-divided difference) whenever `A` is sound for the reals and `K ∋ ε²/4`.
* `kaf p K := kArG (affAr p) (AF.ofB K)`: κ-ring of affine forms; `QF.toKA` and `QF.toKA_rel`.
* `kAr_jetsF_mem`: ball κ-jets (fast sums) on a box enclose midpoint/divided difference of the
  real jets of two points.
* `taylor_seq_real`: Taylor with remainder for any sequence `c k` with `c k' = (k+1) c (k+1)`.
* `window_divDiff`: **the return-window lemma in divided-difference form**.
-/

open Set

namespace H16Num

/-! ### The κ-ring over an arbitrary arithmetic -/

def kArG {α : Type} (A : Ar α) (K : α) : Ar (α × α) where
  zero := (A.zero, A.zero)
  add a b := (A.add a.1 b.1, A.add a.2 b.2)
  mul a b := (A.add (A.mul a.1 b.1) (A.mul K (A.mul a.2 b.2)),
              A.add (A.mul a.1 b.2) (A.mul a.2 b.1))
  divN a k := (A.divN a.1 k, A.divN a.2 k)

/-- `a` encloses (in the sense of `R`) the midpoint and the `ε`-divided difference of `v`. -/
def KR {α : Type} (R : α → ℝ → Prop) (ε : ℝ) (a : α × α) (v : ℝ × ℝ) : Prop :=
  R a.1 ((v.1 + v.2) / 2) ∧ R a.2 ((v.2 - v.1) / ε)

theorem kArG_sound {α : Type} {A : Ar α} {R : α → ℝ → Prop} (hS : A.Sound R) {K : α} {ε : ℝ}
    (hε : ε ≠ 0) (hK : R K (ε ^ 2 / 4)) : Ar.Sound2 (kArG A K) pairAr (KR R ε) where
  zero := by
    refine ⟨?_, ?_⟩
    · change R A.zero ((0 + 0) / 2); simpa using hS.zero
    · change R A.zero ((0 - 0) / ε); simpa using hS.zero
  add := by
    rintro a b x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · have e : (x.1 + y.1 + (x.2 + y.2)) / 2 = (x.1 + x.2) / 2 + (y.1 + y.2) / 2 := by ring
      change R (A.add a.1 b.1) ((x.1 + y.1 + (x.2 + y.2)) / 2)
      rw [e]; exact hS.add h1 h3
    · have e : (x.2 + y.2 - (x.1 + y.1)) / ε = (x.2 - x.1) / ε + (y.2 - y.1) / ε := by ring
      change R (A.add a.2 b.2) ((x.2 + y.2 - (x.1 + y.1)) / ε)
      rw [e]; exact hS.add h2 h4
  mul := by
    rintro a b x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · have e : (x.1 * y.1 + x.2 * y.2) / 2 = (x.1 + x.2) / 2 * ((y.1 + y.2) / 2) +
          ε ^ 2 / 4 * ((x.2 - x.1) / ε * ((y.2 - y.1) / ε)) := by field_simp; ring
      change R (A.add (A.mul a.1 b.1) (A.mul K (A.mul a.2 b.2))) ((x.1 * y.1 + x.2 * y.2) / 2)
      rw [e]; exact hS.add (hS.mul h1 h3) (hS.mul hK (hS.mul h2 h4))
    · have e : (x.2 * y.2 - x.1 * y.1) / ε = (x.1 + x.2) / 2 * ((y.2 - y.1) / ε) +
          (x.2 - x.1) / ε * ((y.1 + y.2) / 2) := by field_simp; ring
      change R (A.add (A.mul a.1 b.2) (A.mul a.2 b.1)) ((x.2 * y.2 - x.1 * y.1) / ε)
      rw [e]; exact hS.add (hS.mul h1 h4) (hS.mul h2 h3)
  divN := by
    rintro a x k ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have e : (x.1 / k + x.2 / k) / 2 = (x.1 + x.2) / 2 / k := by ring
      change R (A.divN a.1 k) ((x.1 / k + x.2 / k) / 2); rw [e]; exact hS.divN k h1
    · have e : (x.2 / k - x.1 / k) / ε = (x.2 - x.1) / ε / k := by ring
      change R (A.divN a.2 k) ((x.2 / k - x.1 / k) / ε); rw [e]; exact hS.divN k h2

/-- κ-ring of affine forms. -/
def kaf (p : ℕ) (K : B) : Ar ((B × B) × (B × B)) := kArG (affAr p) (AF.ofB K)

/-- The zero affine form. -/
def AF.z : B × B := (⟨false, 0, 0⟩, ⟨false, 0, 0⟩)

/-- A ball field as a κ-affine field. -/
def QF.toKA (QB : QF B) : QF ((B × B) × (B × B)) :=
  ⟨(AF.ofB QB.a₁, AF.z), (AF.ofB QB.a₂, AF.z), (AF.ofB QB.a₃, AF.z), (AF.ofB QB.a₄, AF.z),
   (AF.ofB QB.a₅, AF.z), (AF.ofB QB.b₁, AF.z), (AF.ofB QB.b₂, AF.z), (AF.ofB QB.b₃, AF.z),
   (AF.ofB QB.b₄, AF.z), (AF.ofB QB.b₅, AF.z)⟩

lemma AF.mem_z (p : ℕ) (δ : ℝ) : AF.Mem p δ AF.z 0 := AF.mem_ofB (B.mem_zero' p)

lemma KR.const {p : ℕ} {δ ε : ℝ} {b : B} {c : ℝ} (h : B.Mem p b c) :
    KR (AF.Mem p δ) ε (AF.ofB b, AF.z) (c, c) :=
  ⟨by simpa using AF.mem_ofB (δ := δ) h, by simpa using AF.mem_z p δ⟩

lemma QF.toKA_rel {p : ℕ} {δ ε : ℝ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) :
    QF.Rel (KR (AF.Mem p δ) ε) QB.toKA Q.dup := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hQ
  exact ⟨KR.const h1, KR.const h2, KR.const h3, KR.const h4, KR.const h5,
    KR.const h6, KR.const h7, KR.const h8, KR.const h9, KR.const h10⟩

/-! ### Ball κ-jets on a box -/

/-- Midpoints stay in a ball. -/
lemma B.mem_mid {p : ℕ} {X : B} {a b : ℝ} (ha : B.Mem p X a) (hb : B.Mem p X b) :
    B.Mem p X ((a + b) / 2) := by
  unfold B.Mem at *
  rw [abs_le] at *
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem kAr_jetsF_mem {p : ℕ} {K : B} {ε : ℝ} (hε : ε ≠ 0) (hK : B.Mem p K (ε ^ 2 / 4))
    {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) {X Y : B × B} {q₁ q₂ : ℝ × ℝ}
    (hX : KP.Mem p ε X (q₁.1, q₂.1)) (hY : KP.Mem p ε Y (q₁.2, q₂.2)) {n k : ℕ} (hk : k ≤ n) :
    KP.Mem p ε (((kAr p K).jetsF QB.toK X Y n).1.getD k (kAr p K).zero) (rx Q q₁ k, rx Q q₂ k) ∧
    KP.Mem p ε (((kAr p K).jetsF QB.toK X Y n).2.getD k (kAr p K).zero) (ry Q q₁ k, ry Q q₂ k) := by
  rw [Ar.jetsF_eq]
  obtain ⟨e1, e2⟩ := (kAr p K).jets_getD QB.toK X Y hk
  rw [e1, e2]
  exact kAr_jx hε hK hQ hX hY k

/-! ### Taylor for a jet sequence -/

theorem taylor_seq_real {h : ℝ} (hh : 0 ≤ h) (N : ℕ) (c : ℕ → ℝ → ℝ) (m M : ℝ)
    (hc : ∀ k, ∀ t ∈ Icc 0 h, HasDerivWithinAt (c k) (((k : ℝ) + 1) * c (k + 1) t) (Icc 0 h) t)
    (hcb : ∀ t ∈ Icc 0 h, m ≤ c (N + 1) t ∧ c (N + 1) t ≤ M) :
    ∃ θ ∈ Icc m M, c 0 h = ∑ k ∈ Finset.range (N + 1), c k 0 * h ^ k + h ^ (N + 1) * θ := by
  have hhI : h ∈ Icc 0 h := ⟨hh, le_rfl⟩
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
  have hpoly : chainPoly D N h = ∑ k ∈ Finset.range (N + 1), c k 0 * h ^ k := by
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
  set T := ∑ k ∈ Finset.range (N + 1), c k 0 * h ^ k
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

/-! ### The return window in divided-difference form -/

lemma QF.field_snd_of (Q : QF ℝ) (hb2 : Q.b₂ = 0) (hb5 : Q.b₅ = 0) (q : ℝ × ℝ) :
    (Q.field q).2 = q.1 * (Q.b₁ + Q.b₃ * q.1 + Q.b₄ * q.2) := by
  simp only [QF.field, hb2, hb5]; ring

/-- **Window lemma.** Two solutions on `[0, H]`, the second staying where `ẋ ≤ −f₀ < 0`,
`|ẋ| ≤ f₁`, `|b₁ + b₃x + b₄y| ≤ L`; crossing times `s₁, s₂` of `x = 0`. Then the divided difference
of the return values differs from the `y`-divided difference at time `s₁` by at most
`ε · Dₓ(s₁)² · L f₁ / f₀²`. -/
theorem window_divDiff (Q : QF ℝ) (hb2 : Q.b₂ = 0) (hb5 : Q.b₅ = 0) {Γ₁ Γ₂ : ℝ → ℝ × ℝ} {H : ℝ}
    (h₂ : IsIntegralCurveOn Γ₂ (aut Q.field) (Icc 0 H)) {f₀ f₁ L : ℝ} (hf₀ : 0 < f₀)
    (hE : ∀ t ∈ Icc 0 H, (Q.field (Γ₂ t)).1 ≤ -f₀ ∧ |(Q.field (Γ₂ t)).1| ≤ f₁ ∧
      |Q.b₁ + Q.b₃ * (Γ₂ t).1 + Q.b₄ * (Γ₂ t).2| ≤ L)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 H) (hs₂ : s₂ ∈ Icc 0 H) (hx₁ : (Γ₁ s₁).1 = 0)
    (hx₂ : (Γ₂ s₂).1 = 0) {ε : ℝ} (hε : 0 < ε) :
    |((Γ₂ s₂).2 - (Γ₁ s₁).2) / ε - ((Γ₂ s₁).2 - (Γ₁ s₁).2) / ε| ≤
      ε * (((Γ₂ s₁).1 - (Γ₁ s₁).1) / ε) ^ 2 * (L * f₁ / f₀ ^ 2) := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hE 0 ⟨le_rfl, hs₁.1.trans hs₁.2⟩).2.2
  have hf₁ : 0 ≤ f₁ := (abs_nonneg _).trans (hE 0 ⟨le_rfl, hs₁.1.trans hs₁.2⟩).2.1
  have hx : ∀ t ∈ Icc 0 H, HasDerivWithinAt (fun t => (Γ₂ t).1) ((Q.field (Γ₂ t)).1) (Icc 0 H) t :=
    fun t ht => by simpa [rx_one] using x_hasDeriv h₂ ht
  have hy : ∀ t ∈ Icc 0 H, HasDerivWithinAt (fun t => (Γ₂ t).2) ((Q.field (Γ₂ t)).2) (Icc 0 H) t :=
    fun t ht => by
      have := (hasFDerivAt_snd (𝕜 := ℝ) (p := Γ₂ t)).comp_hasDerivWithinAt t (h₂ t ht)
      simpa [Function.comp_def, aut] using this
  -- (1) |s₂ − s₁| · f₀ ≤ |x₂(s₁)|
  have hanti : AntitoneOn (fun t => (Γ₂ t).1 + f₀ * t) (Icc 0 H) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 H)
      (f' := fun t => (Q.field (Γ₂ t)).1 + f₀) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    · exact ((hx t ht).add ((hasDerivAt_id t).const_mul f₀).hasDerivWithinAt).continuousWithinAt
    · have := ((hx t (interior_subset ht)).add
        ((hasDerivAt_id t).const_mul f₀).hasDerivWithinAt).mono interior_subset
      convert this using 1 <;> (try funext x) <;> simp
    · linarith [(hE t (interior_subset ht)).1]
  have hgap : f₀ * |s₂ - s₁| ≤ |(Γ₂ s₁).1| := by
    rcases le_total s₁ s₂ with h | h
    · have := hanti hs₁ hs₂ h
      simp only at this
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by nlinarith)]; nlinarith
    · have := hanti hs₂ hs₁ h
      simp only at this
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by nlinarith)]; nlinarith
  -- (2) on the segment between s₁ and s₂, |x₂| ≤ f₁ |s₂ − s₁|
  have hsub : uIcc s₁ s₂ ⊆ Icc 0 H := uIcc_subset_Icc hs₁ hs₂
  have hxb : ∀ t ∈ uIcc s₁ s₂, |(Γ₂ t).1| ≤ f₁ * |s₂ - s₁| := by
    intro t ht
    have := (convex_Icc 0 H).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => (Γ₂ t).1) hx (fun t ht => by simpa using (hE t ht).2.1) (hsub ht) hs₂
    simp only [Real.norm_eq_abs, hx₂, zero_sub, abs_neg] at this
    exact this.trans (mul_le_mul_of_nonneg_left (abs_sub_right_of_mem_uIcc ht) hf₁)
  -- (3) |y₂(s₂) − y₂(s₁)| ≤ L f₁ |s₂ − s₁|²
  have hyb : |(Γ₂ s₂).2 - (Γ₂ s₁).2| ≤ L * f₁ * |s₂ - s₁| * |s₂ - s₁| := by
    have := (convex_uIcc s₁ s₂).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => (Γ₂ t).2) (f' := fun t => (Q.field (Γ₂ t)).2) (C := L * (f₁ * |s₂ - s₁|))
      (fun t ht => (hy t (hsub ht)).mono hsub) (fun t ht => ?_) left_mem_uIcc right_mem_uIcc
    · simp only [Real.norm_eq_abs] at this; nlinarith [abs_nonneg (s₂ - s₁)]
    · rw [Real.norm_eq_abs, QF.field_snd_of Q hb2 hb5, abs_mul, mul_comm]
      exact mul_le_mul (hE t (hsub ht)).2.2 (hxb t ht) (abs_nonneg _) hL
  -- assemble
  have e : ((Γ₂ s₂).2 - (Γ₁ s₁).2) / ε - ((Γ₂ s₁).2 - (Γ₁ s₁).2) / ε =
      ((Γ₂ s₂).2 - (Γ₂ s₁).2) / ε := by ring
  have hD : (Γ₂ s₁).1 = ε * (((Γ₂ s₁).1 - (Γ₁ s₁).1) / ε) := by rw [hx₁, sub_zero]; field_simp
  rw [e, abs_div, abs_of_pos hε, div_le_iff₀ hε]
  set d := ((Γ₂ s₁).1 - (Γ₁ s₁).1) / ε
  have hs : |s₂ - s₁| ≤ ε * |d| / f₀ := by
    rw [le_div_iff₀ hf₀, mul_comm]; rw [hD, abs_mul, abs_of_pos hε] at hgap; exact hgap
  have hs0 : 0 ≤ |s₂ - s₁| := abs_nonneg _
  calc |(Γ₂ s₂).2 - (Γ₂ s₁).2| ≤ L * f₁ * |s₂ - s₁| * |s₂ - s₁| := hyb
    _ ≤ L * f₁ * (ε * |d| / f₀) * (ε * |d| / f₀) := by
        have : 0 ≤ L * f₁ := mul_nonneg hL hf₁
        gcongr
    _ = ε * d ^ 2 * (L * f₁ / f₀ ^ 2) * ε := by
        rw [← sq_abs d]; field_simp

end H16Num
