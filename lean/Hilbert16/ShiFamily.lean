/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Basic
import Hilbert16.Poincare
import Hilbert16.IntervalArith
import Hilbert16.Enclosure
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic

/-!
# The Shi family of quadratic systems, and a certificate interface

The family (Shi 1980; it is eq. (10) of Yu–Zeng 2020, whose eq. (13) gives the parameter values)

```
ẋ = λx − y − 10x² + (5 + δ)xy + y²
ẏ = x + x² + (−25 + 8ε − 9δ)xy
```

## Contents (all without `sorry`)

* `shiFamily δ ε l` as a `PlanarPolyVectorField`, its explicit evaluation
  `shiFamily_toFun`, degree `≤ 2`, `C¹`-smoothness and hence local
  Lipschitz continuity (`shiFamily_locallyLipschitz`).
* Transversality of `{x = 0, 0 < y < 1}` for **every** parameter value.
* A sound rational interval extension of the field
  (`shiFamily_fst_mem`, `shiFamily_snd_mem`).
* `yuZengSystem`: the concrete visualization parameters
  `δ = −1/10, ε = −1/1000, λ = −2·10⁻⁸`, and a first fully Lean-checked
  flow enclosure for it (`yuZeng_leaves_section_341`): the orbit through
  `(0, 341/100000)` stays in `x < 0` for `t ∈ (0, 1/20]`, i.e. it leaves the
  section and does not return during the first step.
* `SignChangeCycleData`: the data that a computer-assisted proof has to
  supply on one parameter interval, and the proved reduction
  `four_le_hilbertNumber_two_of_signChangeData`: four such intervals for a
  quadratic field give `4 ≤ H(2)`.
* `YuZengCertificate` (a `Prop`, not an axiom) and
  `hilbertNumber_two_ge_four_of_yuZengCertificate`.

What is *not* proved here: `YuZengCertificate` itself. See
`cert/README.md` for the rigorous external enclosures that support it.
-/

open MvPolynomial Set

noncomputable section

/-- Horizontal component of the Shi family. -/
def shiFamP (δ l : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C l * X 0 - X 1 - C 10 * X 0 ^ 2 + C (5 + δ) * X 0 * X 1 + X 1 ^ 2

/-- Vertical component of the Shi family. -/
def shiFamQ (δ ε : ℝ) : MvPolynomial (Fin 2) ℝ :=
  X 0 + X 0 ^ 2 + C (-25 + 8 * ε - 9 * δ) * X 0 * X 1

/-- The Shi family of quadratic vector fields. -/
def shiFamily (δ ε l : ℝ) : PlanarPolyVectorField := ⟨shiFamP δ l, shiFamQ δ ε⟩

theorem shiFamily_toFun (δ ε l : ℝ) (p : ℝ × ℝ) :
    (shiFamily δ ε l).toFun p =
      (l * p.1 - p.2 - 10 * (p.1 * p.1) + (5 + δ) * (p.1 * p.2) + p.2 * p.2,
       p.1 + p.1 * p.1 + (-25 + 8 * ε - 9 * δ) * (p.1 * p.2)) := by
  simp [PlanarPolyVectorField.toFun, shiFamily, shiFamP, shiFamQ]
  constructor <;> ring

theorem shiFamily_toFun_eq (δ ε l : ℝ) :
    (shiFamily δ ε l).toFun = fun p =>
      (l * p.1 - p.2 - 10 * (p.1 * p.1) + (5 + δ) * (p.1 * p.2) + p.2 * p.2,
       p.1 + p.1 * p.1 + (-25 + 8 * ε - 9 * δ) * (p.1 * p.2)) :=
  funext (shiFamily_toFun δ ε l)

/-! ### Degree -/

private lemma td_add_le {p q : MvPolynomial (Fin 2) ℝ} {n : ℕ}
    (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ n) : (p + q).totalDegree ≤ n :=
  (totalDegree_add p q).trans (max_le hp hq)

private lemma td_sub_le {p q : MvPolynomial (Fin 2) ℝ} {n : ℕ}
    (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ n) : (p - q).totalDegree ≤ n := by
  rw [sub_eq_add_neg]; exact td_add_le hp (by simpa [totalDegree_neg] using hq)

private lemma td_C_mul_le {a : ℝ} {p : MvPolynomial (Fin 2) ℝ} {n : ℕ}
    (hp : p.totalDegree ≤ n) : (C a * p).totalDegree ≤ n :=
  (totalDegree_mul (C a) p).trans (by simpa [totalDegree_C] using hp)

private lemma td_X (i : Fin 2) : (X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
  simp [totalDegree_X]

private lemma td_X_sq (i : Fin 2) : (X i ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
  simp [totalDegree_X_pow]

private lemma td_C_XY (a : ℝ) : (C a * X 0 * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
  have h1 : (C a * X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := td_C_mul_le (by simp)
  exact (totalDegree_mul _ (X 1)).trans (by rw [totalDegree_X]; omega)

theorem shiFamily_degree_le_two (δ ε l : ℝ) : (shiFamily δ ε l).degree ≤ 2 := by
  refine max_le ?_ ?_
  · exact td_add_le (td_add_le (td_sub_le (td_sub_le (td_C_mul_le (td_X 0)) (td_X 1))
      (td_C_mul_le (td_X_sq 0))) (td_C_XY _)) (td_X_sq 1)
  · exact td_add_le (td_add_le (td_X 0) (td_X_sq 0)) (td_C_XY _)

/-! ### Smoothness and local Lipschitz continuity -/

theorem shiFamily_contDiff (δ ε l : ℝ) : ContDiff ℝ 1 (shiFamily δ ε l).toFun := by
  rw [shiFamily_toFun_eq]
  fun_prop

theorem shiFamily_locallyLipschitz (δ ε l : ℝ) : LocallyLipschitz (shiFamily δ ε l).toFun :=
  (shiFamily_contDiff δ ε l).locallyLipschitz

/-! ### The section `{x = 0, 0 < y < 1}` -/

theorem shiFamily_on_section (δ ε l y : ℝ) :
    (shiFamily δ ε l).toFun (0, y) = (y * (y - 1), 0) := by
  rw [shiFamily_toFun]; simp; ring

theorem shiFamily_section_transverse (δ ε l : ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    IsTransverseTo (shiFamily δ ε l).toFun (verticalSection 0) y := by
  refine ⟨(0, 1), (hasDerivAt_const y (0 : ℝ)).prodMk (hasDerivAt_id y), ?_⟩
  apply linearIndependent_of_wedge_ne_zero
  have hne : y * (y - 1) ≠ 0 := mul_ne_zero hy.1.ne' (sub_ne_zero.mpr hy.2.ne)
  have hw : wedge (0, 1) ((shiFamily δ ε l).toFun (verticalSection 0 y)) = -(y * (y - 1)) := by
    simp [wedge, verticalSection, shiFamily_on_section]
  rw [hw]; exact neg_ne_zero.mpr hne

/-! ### Sound interval extension (rational parameters) -/

/-- Interval extension of `ẋ` for rational parameters. -/
def shiFxI (δ l : ℚ) (X Y : QI) : QI :=
  QI.pt l * X - Y - QI.pt 10 * (X * X) + QI.pt (5 + δ) * (X * Y) + Y * Y

/-- Interval extension of `ẏ` for rational parameters. -/
def shiFyI (δ ε : ℚ) (X Y : QI) : QI :=
  X + X * X + QI.pt (-25 + 8 * ε - 9 * δ) * (X * Y)

theorem shiFamily_fst_mem (δ ε l : ℚ) {p : ℝ × ℝ} {X Y : QI}
    (hx : QI.Mem p.1 X) (hy : QI.Mem p.2 Y) :
    QI.Mem ((shiFamily δ ε l).toFun p).1 (shiFxI δ l X Y) := by
  rw [shiFamily_toFun]
  have h5 : ((5 + δ : ℚ) : ℝ) = 5 + (δ : ℝ) := by push_cast; ring
  have h10 : ((10 : ℚ) : ℝ) = 10 := by norm_num
  have := QI.mem_add (QI.mem_add (QI.mem_sub (QI.mem_sub (QI.mem_mul (QI.mem_pt l) hx) hy)
      (QI.mem_mul (QI.mem_pt 10) (QI.mem_mul hx hx)))
    (QI.mem_mul (QI.mem_pt (5 + δ)) (QI.mem_mul hx hy))) (QI.mem_mul hy hy)
  rw [h5, h10] at this
  simpa [shiFxI] using this

theorem shiFamily_snd_mem (δ ε l : ℚ) {p : ℝ × ℝ} {X Y : QI}
    (hx : QI.Mem p.1 X) (hy : QI.Mem p.2 Y) :
    QI.Mem ((shiFamily δ ε l).toFun p).2 (shiFyI δ ε X Y) := by
  rw [shiFamily_toFun]
  have hc : ((-25 + 8 * ε - 9 * δ : ℚ) : ℝ) = -25 + 8 * (ε : ℝ) - 9 * (δ : ℝ) := by push_cast; ring
  have := QI.mem_add (QI.mem_add hx (QI.mem_mul hx hx))
    (QI.mem_mul (QI.mem_pt (-25 + 8 * ε - 9 * δ)) (QI.mem_mul hx hy))
  rw [hc] at this
  simpa [shiFyI] using this

/-- Box bounds for the field from the interval extension: the hypothesis
`hF` of `IsIntegralCurve.euler_enclosure`, for free. -/
theorem shiFamily_box_bounds (δ ε l : ℚ) (X Y : QI) (p : ℝ × ℝ)
    (hp : InBox X.lo X.hi Y.lo Y.hi p) :
    ((shiFxI δ l X Y).lo : ℝ) ≤ ((shiFamily δ ε l).toFun p).1 ∧
      ((shiFamily δ ε l).toFun p).1 ≤ (shiFxI δ l X Y).hi ∧
      ((shiFyI δ ε X Y).lo : ℝ) ≤ ((shiFamily δ ε l).toFun p).2 ∧
      ((shiFamily δ ε l).toFun p).2 ≤ (shiFyI δ ε X Y).hi := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hx : QI.Mem p.1 X := ⟨h1, h2⟩
  have hy : QI.Mem p.2 Y := ⟨h3, h4⟩
  obtain ⟨a, b⟩ := shiFamily_fst_mem δ ε l hx hy
  obtain ⟨c, d⟩ := shiFamily_snd_mem δ ε l hx hy
  exact ⟨a, b, c, d⟩

/-! ### The Yu–Zeng system and a first Lean-checked flow enclosure -/

/-- Yu–Zeng (2020) visualization parameters, as rationals. -/
def yzδ : ℚ := -1 / 10
def yzε : ℚ := -1 / 1000
def yzLam : ℚ := -1 / 50000000

/-- The Yu–Zeng system `δ = −1/10, ε = −1/1000, λ = −2·10⁻⁸` in the Shi family. -/
def yuZengSystem : PlanarPolyVectorField := shiFamily yzδ yzε yzLam

theorem yuZengSystem_degree_le_two : yuZengSystem.degree ≤ 2 :=
  shiFamily_degree_le_two _ _ _

theorem yuZengSystem_locallyLipschitz : LocallyLipschitz yuZengSystem.toFun :=
  shiFamily_locallyLipschitz _ _ _

/-- The box used for the first step from `(0, 341/100000)`. -/
def yzBox0X : QI := ⟨-1 / 1000, 1 / 1000000000⟩
def yzBox0Y : QI := ⟨3 / 1000, 4 / 1000⟩

/-- The orbit through `(0, 341/100000)` stays in the open box
`yzBox0X × yzBox0Y` for `t ∈ [0, 1/20]` (a priori enclosure, all
obligations closed by `norm_num`). -/
theorem yuZeng_box_341 {γ : ℝ → ℝ × ℝ}
    (hγ : IsIntegralCurve γ (aut yuZengSystem.toFun))
    (h0 : γ 0 = (0, 341 / 100000)) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 20),
      InOpenBox yzBox0X.lo yzBox0X.hi yzBox0Y.lo yzBox0Y.hi (γ t) := by
  have hF := shiFamily_box_bounds yzδ yzε yzLam yzBox0X yzBox0Y
  -- the four interval endpoints are explicit rationals; the needed
  -- inequalities are checked in `ℚ` and cast to `ℝ`
  set A₁ := (shiFxI yzδ yzLam yzBox0X yzBox0Y).lo
  set B₁ := (shiFxI yzδ yzLam yzBox0X yzBox0Y).hi
  set A₂ := (shiFyI yzδ yzε yzBox0X yzBox0Y).lo
  set B₂ := (shiFyI yzδ yzε yzBox0X yzBox0Y).hi
  have q1 : yzBox0X.lo < 0 + 1 / 20 * A₁ := by
    simp [A₁, shiFxI, yzBox0X, yzBox0Y, yzδ, yzLam]; norm_num
  have q2 : (0 : ℚ) + 1 / 20 * B₁ < yzBox0X.hi := by
    simp [B₁, shiFxI, yzBox0X, yzBox0Y, yzδ, yzLam]; norm_num
  have q3 : yzBox0Y.lo < 341 / 100000 + 1 / 20 * A₂ := by
    simp [A₂, shiFyI, yzBox0X, yzBox0Y, yzδ, yzε]; norm_num
  have q4 : (341 / 100000 : ℚ) + 1 / 20 * B₂ < yzBox0Y.hi := by
    simp [B₂, shiFyI, yzBox0X, yzBox0Y, yzδ, yzε]; norm_num
  have q5 : B₁ < 0 := by
    simp [B₁, shiFxI, yzBox0X, yzBox0Y, yzδ, yzLam]; norm_num
  have key := hγ.euler_enclosure (h := 1 / 20) hF
    (by rw [h0]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [yzBox0X, yzBox0Y])
    (by rw [h0]; dsimp only; exact ⟨by have h := (Rat.cast_lt (K := ℝ)).mpr q1; push_cast at h; linarith, by have h := (Rat.cast_lt (K := ℝ)).mpr q2; push_cast at h; linarith⟩)
    (by rw [h0]; dsimp only; exact ⟨by have h := (Rat.cast_lt (K := ℝ)).mpr q3; push_cast at h; linarith, by have h := (Rat.cast_lt (K := ℝ)).mpr q4; push_cast at h; linarith⟩)
  exact fun t ht => (key t ht).1

/-- **First rigorous step, checked entirely in Lean.** Every integral curve
of the Yu–Zeng field through `(0, 341/100000)` satisfies `x(t) < 0` for
`0 < t ≤ 1/20`: it leaves the section `{x = 0}` and does not come back
during this step. The proof is the a priori enclosure theorem plus the
sound interval extension; all remaining obligations are rational
inequalities closed by `norm_num`. -/
theorem yuZeng_leaves_section_341 {γ : ℝ → ℝ × ℝ}
    (hγ : IsIntegralCurve γ (aut yuZengSystem.toFun))
    (h0 : γ 0 = (0, 341 / 100000)) :
    ∀ t ∈ Ioc (0 : ℝ) (1 / 20), (γ t).1 < 0 ∧ (3 / 1000 : ℝ) < (γ t).2 ∧ (γ t).2 < 4 / 1000 := by
  have hF := shiFamily_box_bounds yzδ yzε yzLam yzBox0X yzBox0Y
  -- the four interval endpoints are explicit rationals; the needed
  -- inequalities are checked in `ℚ` and cast to `ℝ`
  set A₁ := (shiFxI yzδ yzLam yzBox0X yzBox0Y).lo
  set B₁ := (shiFxI yzδ yzLam yzBox0X yzBox0Y).hi
  set A₂ := (shiFyI yzδ yzε yzBox0X yzBox0Y).lo
  set B₂ := (shiFyI yzδ yzε yzBox0X yzBox0Y).hi
  have q1 : yzBox0X.lo < 0 + 1 / 20 * A₁ := by
    simp [A₁, shiFxI, yzBox0X, yzBox0Y, yzδ, yzLam]; norm_num
  have q2 : (0 : ℚ) + 1 / 20 * B₁ < yzBox0X.hi := by
    simp [B₁, shiFxI, yzBox0X, yzBox0Y, yzδ, yzLam]; norm_num
  have q3 : yzBox0Y.lo < 341 / 100000 + 1 / 20 * A₂ := by
    simp [A₂, shiFyI, yzBox0X, yzBox0Y, yzδ, yzε]; norm_num
  have q4 : (341 / 100000 : ℚ) + 1 / 20 * B₂ < yzBox0Y.hi := by
    simp [B₂, shiFyI, yzBox0X, yzBox0Y, yzδ, yzε]; norm_num
  have q5 : B₁ < 0 := by
    simp [B₁, shiFxI, yzBox0X, yzBox0Y, yzδ, yzLam]; norm_num
  have key := hγ.euler_enclosure (h := 1 / 20) hF
    (by rw [h0]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [yzBox0X, yzBox0Y])
    (by rw [h0]; dsimp only; exact ⟨by have h := (Rat.cast_lt (K := ℝ)).mpr q1; push_cast at h; linarith, by have h := (Rat.cast_lt (K := ℝ)).mpr q2; push_cast at h; linarith⟩)
    (by rw [h0]; dsimp only; exact ⟨by have h := (Rat.cast_lt (K := ℝ)).mpr q3; push_cast at h; linarith, by have h := (Rat.cast_lt (K := ℝ)).mpr q4; push_cast at h; linarith⟩)
  intro t ht
  obtain ⟨hopen, -, hxu, -, -⟩ := key t ⟨ht.1.le, ht.2⟩
  have hb : (B₁ : ℝ) < 0 := by exact_mod_cast q5
  rw [h0] at hxu
  refine ⟨?_, ?_, ?_⟩
  · have : t * (B₁ : ℝ) < 0 := mul_neg_of_pos_of_neg ht.1 hb
    simp only at hxu
    linarith
  · simpa [yzBox0Y] using hopen.2.2.1
  · simpa [yzBox0Y] using hopen.2.2.2

/-! ### Certificate interface -/

/-- The data a computer-assisted proof has to supply on one parameter
interval `[a, b]` of the section, for a Poincaré map `Φ`:

* the interval is in the domain and `P` is continuous on it;
* `P − id` changes sign at the endpoints;
* `P` has at most one fixed point in `[a, b]` (e.g. `P' ≠ 1`);
* nearby periodic orbits of the fixed point hit the section in `(a, b)`.

**Deprecated (M0): this structure is uninhabitable** (`SignChangeCycleData.false`
in `Hilbert16.PoincareFlaw`), because its `hit` field uses the unsatisfiable
`NearbyOrbitsHitSection`. Use `BracketCert` (`Hilbert16.LocalPoincare`). -/
structure SignChangeCycleData {F : PlanarPolyVectorField} {σ : ℝ → ℝ × ℝ}
    (Φ : PoincareMap F.toFun σ) (a b : ℝ) : Prop where
  lt : a < b
  subset : Icc a b ⊆ Φ.domain
  cont : ContinuousOn Φ.P (Icc a b)
  sign : (Φ.P a - a) * (Φ.P b - b) < 0
  unique : ∀ z ∈ Icc a b, ∀ w ∈ Icc a b, Φ.P z = z → Φ.P w = w → z = w
  hit : ∀ y ∈ Ioo a b, Φ.P y = y →
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range (Φ.orbit y) ⊆ U ∧ Φ.NearbyOrbitsHitSection y U (Ioo a b)

/-- One interval of certificate data yields a limit cycle through `(a, b)`. -/
theorem SignChangeCycleData.exists_limitCycle {F : PlanarPolyVectorField} {σ : ℝ → ℝ × ℝ}
    {Φ : PoincareMap F.toFun σ} {a b : ℝ} (hD : SignChangeCycleData Φ a b)
    (hf : LocallyLipschitz F.toFun) (hinj : InjOn σ Φ.domain) :
    ∃ y ∈ Ioo a b, Φ.P y = y ∧ F.IsLimitCycle (Φ.orbit y) (Φ.τ y) := by
  obtain ⟨y, hy, hfix⟩ := Φ.exists_fixedPoint_of_sign_change hD.lt hD.subset hD.cont hD.sign
  have hyI : y ∈ Icc a b := ⟨hy.1.le, hy.2.le⟩
  have huniq : ∀ z ∈ Ioo a b ∩ Φ.domain, Φ.P z = z → z = y :=
    fun z hz hfz => hD.unique z ⟨hz.1.1.le, hz.1.2.le⟩ y hyI hfz hfix
  have hiso : Φ.IsIsolatedFixedPoint y := ⟨hD.subset hyI, hfix, Ioo a b, isOpen_Ioo, hy, huniq⟩
  obtain ⟨U, hUo, hUsub, hhit⟩ := hD.hit y hy hfix
  exact ⟨y, hy, hfix,
    PlanarPolyVectorField.isLimitCycle_of_isolated_fixedPoint Φ hiso hf hinj hUo hUsub hhit huniq⟩

/-- **Reduction.** Four certificate intervals, pairwise disjoint, for a
quadratic field give `4 ≤ H(2)`. -/
theorem four_le_hilbertNumber_two_of_signChangeData {F : PlanarPolyVectorField}
    {σ : ℝ → ℝ × ℝ} (hdeg : F.degree ≤ 2) (hf : LocallyLipschitz F.toFun)
    (Φ : PoincareMap F.toFun σ) (hinj : InjOn σ Φ.domain)
    {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (D₁ : SignChangeCycleData Φ a₁ b₁) (D₂ : SignChangeCycleData Φ a₂ b₂)
    (D₃ : SignChangeCycleData Φ a₃ b₃) (D₄ : SignChangeCycleData Φ a₄ b₄)
    (h12 : b₁ < a₂) (h23 : b₂ < a₃) (h34 : b₃ < a₄) :
    4 ≤ HilbertNumber 2 := by
  obtain ⟨y₁, hy₁, hf₁, hc₁⟩ := D₁.exists_limitCycle hf hinj
  obtain ⟨y₂, hy₂, hf₂, hc₂⟩ := D₂.exists_limitCycle hf hinj
  obtain ⟨y₃, hy₃, hf₃, hc₃⟩ := D₃.exists_limitCycle hf hinj
  obtain ⟨y₄, hy₄, hf₄, hc₄⟩ := D₄.exists_limitCycle hf hinj
  have mem {a b y : ℝ} (D : SignChangeCycleData Φ a b) (h : y ∈ Ioo a b) : y ∈ Φ.domain :=
    D.subset ⟨h.1.le, h.2.le⟩
  have dist := fun {y z : ℝ} (hy : y ∈ Φ.domain) (hz : z ∈ Φ.domain)
      (hfy : Φ.P y = y) (hfz : Φ.P z = z) (hne : y ≠ z) =>
    Φ.distinct_orbits_of_distinct_fixedPoints hf hy hz hfy hfz hne hinj
  have n12 : y₁ ≠ y₂ := by
    intro h
    linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2, hy₃.1, hy₃.2, hy₄.1, hy₄.2,
      D₁.lt, D₂.lt, D₃.lt, D₄.lt]
  have n13 : y₁ ≠ y₃ := by
    intro h
    linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2, hy₃.1, hy₃.2, hy₄.1, hy₄.2,
      D₁.lt, D₂.lt, D₃.lt, D₄.lt]
  have n14 : y₁ ≠ y₄ := by
    intro h
    linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2, hy₃.1, hy₃.2, hy₄.1, hy₄.2,
      D₁.lt, D₂.lt, D₃.lt, D₄.lt]
  have n23 : y₂ ≠ y₃ := by
    intro h
    linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2, hy₃.1, hy₃.2, hy₄.1, hy₄.2,
      D₁.lt, D₂.lt, D₃.lt, D₄.lt]
  have n24 : y₂ ≠ y₄ := by
    intro h
    linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2, hy₃.1, hy₃.2, hy₄.1, hy₄.2,
      D₁.lt, D₂.lt, D₃.lt, D₄.lt]
  have n34 : y₃ ≠ y₄ := by
    intro h
    linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2, hy₃.1, hy₃.2, hy₄.1, hy₄.2,
      D₁.lt, D₂.lt, D₃.lt, D₄.lt]
  have hnum : 4 ≤ F.numLimitCycles :=
    PlanarPolyVectorField.four_le_numLimitCycles hc₁ hc₂ hc₃ hc₄
      (dist (mem D₁ hy₁) (mem D₂ hy₂) hf₁ hf₂ n12) (dist (mem D₁ hy₁) (mem D₃ hy₃) hf₁ hf₃ n13)
      (dist (mem D₁ hy₁) (mem D₄ hy₄) hf₁ hf₄ n14) (dist (mem D₂ hy₂) (mem D₃ hy₃) hf₂ hf₃ n23)
      (dist (mem D₂ hy₂) (mem D₄ hy₄) hf₂ hf₄ n24) (dist (mem D₃ hy₃) (mem D₄ hy₄) hf₃ hf₄ n34)
  exact le_trans hnum (PlanarPolyVectorField.le_HilbertNumber hdeg)

/-- The statement that the computer-assisted proof for the Yu–Zeng system
must establish: a Poincaré map on `{x = 0}` with certificate data on the
four rational brackets found by the rigorous external computation
(`cert/endpoint_certificate.json`). This is a `Prop`, not an axiom.

**Deprecated (M0): this statement is false** (`not_yuZengCertificate` in
`Hilbert16.PoincareFlaw`). The corrected target is `YuZengCertificate'` in
`Hilbert16.YuZengTarget`. -/
def YuZengCertificate : Prop :=
  ∃ Φ : PoincareMap yuZengSystem.toFun (verticalSection 0),
    SignChangeCycleData Φ (341 / 100000) (193 / 50000) ∧
    SignChangeCycleData Φ (279 / 50000) (63 / 10000) ∧
    SignChangeCycleData Φ (37 / 1250) (311 / 10000) ∧
    SignChangeCycleData Φ (27 / 625) (447 / 10000)

/-- If the Yu–Zeng certificate holds, then `H(2) ≥ 4`. Proved, no `sorry`. -/
theorem hilbertNumber_two_ge_four_of_yuZengCertificate (h : YuZengCertificate) :
    4 ≤ HilbertNumber 2 := by
  obtain ⟨Φ, D₁, D₂, D₃, D₄⟩ := h
  exact four_le_hilbertNumber_two_of_signChangeData yuZengSystem_degree_le_two
    yuZengSystem_locallyLipschitz Φ (injOn_verticalSection 0 Φ.domain) D₁ D₂ D₃ D₄
    (by norm_num) (by norm_num) (by norm_num)

end
