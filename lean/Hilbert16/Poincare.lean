/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.ODE.Transform
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Poincaré return maps for autonomous vector fields

This file develops a first-return / Poincaré map API on top of Mathlib's
integral-curve language (`IsIntegralCurve`, uniqueness). It is written so
that it can later be proposed to Mathlib, after a port to the current
module system and after adapting names to
[mathlib4#40062](https://github.com/leanprover-community/mathlib4/pull/40062)
if that PR is merged.

**Survey, before starting.** PR #40062 (open as of 2026, with merge
conflicts) only restates Picard–Lindelöf and the Grönwall uniqueness
lemmas in the `IsIntegralCurveOn` / `IsIntegralCurveAt` language, and
adds `IsIntegralCurveOn.eqOn_inter`. It does **not** introduce
transversal sections, return times, or Poincaré maps. Mathlib's
`Dynamics.Flow` is a continuous monoid action, not an ODE first-return
construction. We therefore add that layer here, aligned with the
existing `IsIntegralCurve` API, without duplicating #40062.

The field is autonomous, `f : E → E`, packaged as `aut f` to match the
time-dependent type `ℝ → E → E` used by Mathlib.

## Main definitions

* `aut f`: time-independent field as a Mathlib vector field.
* `IsTransverseTo f σ t` / `IsTransversalSection f σ I`.
* `IsFirstReturnTime γ S T`.
* `PoincareMap f σ`: first-return data (`P`, `τ`, `orbit`) on a
  parametrized section.
* `PoincareMap.IsIsolatedFixedPoint`, `PoincareMap.IsMonotoneOn`.
* `verticalSection x₀`, the standard line `{x = x₀}` in the plane.

## Main results (proved, no `sorry`)

* Uniqueness of the first-return time.
* Global uniqueness of integral curves of a locally Lipschitz field
  (`IsIntegralCurve.eq_of_locallyLipschitz`).
* A fixed point of `P` yields a periodic orbit of primitive period `τ y`.
* Conversely, if a primitive period is a first-return time to the section
  and `σ` is injective on the domain, then the parameter is a fixed point
  of `P`.
* An isolated fixed point of `P` yields a limit cycle, under the explicit
  additional hypothesis that every nearby periodic orbit hits the section
  near that parameter (`NearbyOrbitsHitSection`). No Jordan-curve
  theorem is used; that hitting property is left as a hypothesis.
* **Sign-change lemma:** if `P` is continuous on `[a,b]` and `P − id`
  changes sign, then there is a periodic orbit crossing the section in
  `(a,b)` (intermediate value theorem).
* Four sign changes on pairwise disjoint parameter intervals give four
  geometrically distinct periodic orbits; with isolation and the hitting
  hypothesis, four limit cycles.

## What is *not* proved here

* Continuity or differentiability of `P` from a flow plus the implicit
  function theorem. Continuity is a *hypothesis* of the sign-change
  lemmas. For a vertical section, `P` is the second coordinate of the
  return point, so it is continuous as soon as `y ↦ orbit y (τ y)` is
  (`continuousOn_P_of_vertical`). A Mathlib-ready derivation of that
  continuous dependence should use
  `IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn`
  and `implicitFunction`.
* Monotonicity of a *global* Poincaré map on a long planar segment. This
  is not automatic (the Songling section is a standard example where `P`
  need not even be continuous on the whole segment). We record
  monotonicity as the predicate `IsMonotoneOn`, not as a theorem.
* Existence of a Poincaré map, or of four sign changes, for a concrete
  field such as Shi's. That is an analytic / computer-assisted fact.
-/

open scoped Topology
open Set Function

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The time-independent vector field `f` in the form expected by
Mathlib's `IsIntegralCurve` API. -/
def aut (f : E → E) : ℝ → E → E := fun _ => f

@[simp] theorem aut_apply (f : E → E) (t : ℝ) (x : E) : aut f t x = f x := rfl

@[simp] theorem aut_eq_vectorField (F : PlanarPolyVectorField) :
    aut F.toFun = F.vectorField := rfl

/-- The parametrized curve `σ` is **transverse** to the autonomous field `f`
at the parameter `t` if `σ` is differentiable there and the two vectors
`σ' t` and `f (σ t)` are linearly independent. In the plane this is the
usual non-vanishing of the signed determinant. -/
def IsTransverseTo (f : E → E) (σ : ℝ → E) (t : ℝ) : Prop :=
  ∃ σ' : E, HasDerivAt σ σ' t ∧ LinearIndependent ℝ ![σ', f (σ t)]

/-- `σ`, restricted to the parameter set `I`, is a transversal section for
`f`. -/
def IsTransversalSection (f : E → E) (σ : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, IsTransverseTo f σ t

/-- `T > 0` is a **first-return time** of the curve `γ` to the set `S`:
`γ` meets `S` at time `T`, and at no earlier positive time.

The time `0` is excluded even if `γ 0 ∈ S`, which is the usual situation
for a Poincaré section. -/
def IsFirstReturnTime (γ : ℝ → E) (S : Set E) (T : ℝ) : Prop :=
  0 < T ∧ γ T ∈ S ∧ ∀ t ∈ Ioo 0 T, γ t ∉ S

/-- A first-return time, when it exists, is unique. This is purely
order-theoretic and does not use uniqueness of ODE solutions. -/
theorem IsFirstReturnTime.unique {γ : ℝ → E} {S : Set E} {T₁ T₂ : ℝ}
    (h₁ : IsFirstReturnTime γ S T₁) (h₂ : IsFirstReturnTime γ S T₂) :
    T₁ = T₂ := by
  rcases h₁ with ⟨hT₁, hmem₁, hmin₁⟩
  rcases h₂ with ⟨hT₂, hmem₂, hmin₂⟩
  apply le_antisymm
  · exact le_of_not_gt fun hlt => hmin₁ T₂ ⟨hT₂, hlt⟩ hmem₂
  · exact le_of_not_gt fun hlt => hmin₂ T₁ ⟨hT₁, hlt⟩ hmem₁

theorem IsFirstReturnTime.pos {γ : ℝ → E} {S : Set E} {T : ℝ}
    (h : IsFirstReturnTime γ S T) : 0 < T :=
  h.1

/-- Two global integral curves of a locally Lipschitz autonomous field
that agree at one time agree everywhere.

This is the “orbits do not cross” fact, obtained by restricting to a
compact time interval, upgrading local Lipschitz continuity to a
Lipschitz bound on the compact image, and applying Mathlib's
`ODE_solution_unique_of_mem_Icc`. -/
theorem IsIntegralCurve.eq_of_locallyLipschitz
    {f : E → E} (hf : LocallyLipschitz f) {γ γ' : ℝ → E}
    (hγ : IsIntegralCurve γ (aut f)) (hγ' : IsIntegralCurve γ' (aut f))
    {t₀ : ℝ} (heq : γ t₀ = γ' t₀) : γ = γ' := by
  ext t
  let a : ℝ := min t₀ t - 1
  let b : ℝ := max t₀ t + 1
  have ht₀ : t₀ ∈ Ioo a b := by
    dsimp [a, b]
    constructor <;> linarith [min_le_left t₀ t, le_max_left t₀ t]
  have ht : t ∈ Icc a b := by
    dsimp [a, b]
    constructor <;> linarith [min_le_right t₀ t, le_max_right t₀ t]
  have hγc : Continuous γ :=
    continuous_iff_continuousAt.mpr fun x => (hγ x).continuousAt
  have hγ'c : Continuous γ' :=
    continuous_iff_continuousAt.mpr fun x => (hγ' x).continuousAt
  let Kset : Set E := γ '' Icc a b ∪ γ' '' Icc a b
  have hK : IsCompact Kset :=
    (isCompact_Icc.image hγc).union (isCompact_Icc.image hγ'c)
  obtain ⟨L, hL⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK hf.locallyLipschitzOn
  have hmemγ : ∀ u ∈ Icc a b, γ u ∈ Kset := fun u hu => Or.inl ⟨u, hu, rfl⟩
  have hmemγ' : ∀ u ∈ Icc a b, γ' u ∈ Kset := fun u hu => Or.inr ⟨u, hu, rfl⟩
  have := ODE_solution_unique_of_mem_Icc
    (s := fun _ => Kset) (v := aut f) (K := L) (a := a) (b := b) (t₀ := t₀)
    (fun _ _ => hL) ht₀
    hγc.continuousOn (fun u _ => hγ u)
    (fun u hu => hmemγ u (Ioo_subset_Icc_self hu))
    hγ'c.continuousOn (fun u _ => hγ' u)
    (fun u hu => hmemγ' u (Ioo_subset_Icc_self hu)) heq
  exact this ht

/-- The standard vertical section `{x = x₀}` in the plane, parametrized by
the `y`-coordinate. This is the section used by Shi and by Galias–Tucker
(`x₀ = 0`). -/
def verticalSection (x₀ : ℝ) : ℝ → ℝ × ℝ := fun y => (x₀, y)

@[simp] theorem verticalSection_apply (x₀ y : ℝ) :
    verticalSection x₀ y = (x₀, y) := rfl

theorem injective_verticalSection (x₀ : ℝ) : Injective (verticalSection x₀) := by
  intro a b h
  simpa [verticalSection] using congrArg Prod.snd h

theorem injOn_verticalSection (x₀ : ℝ) (I : Set ℝ) :
    InjOn (verticalSection x₀) I :=
  (injective_verticalSection x₀).injOn

/-- Signed area (determinant) of a pair of planar vectors. In the plane,
`IsTransverseTo` is equivalent to this quantity being nonzero. -/
def wedge (v w : ℝ × ℝ) : ℝ := v.1 * w.2 - v.2 * w.1

@[simp] theorem wedge_apply (v w : ℝ × ℝ) : wedge v w = v.1 * w.2 - v.2 * w.1 :=
  rfl

/-- Two vectors in the plane are linearly independent if their signed
determinant is nonzero. -/
theorem linearIndependent_of_wedge_ne_zero {v w : ℝ × ℝ} (h : wedge v w ≠ 0) :
    LinearIndependent ℝ ![v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hv : g 0 • v + g 1 • w = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have hx : g 0 * v.1 + g 1 * w.1 = 0 := by
    have := congrArg Prod.fst hv
    simpa [smul_eq_mul] using this
  have hy : g 0 * v.2 + g 1 * w.2 = 0 := by
    have := congrArg Prod.snd hv
    simpa [smul_eq_mul] using this
  have hg0 : g 0 * wedge v w = 0 := by
    dsimp [wedge]
    have : g 0 * (v.1 * w.2 - v.2 * w.1) =
        (g 0 * v.1 + g 1 * w.1) * w.2 - (g 0 * v.2 + g 1 * w.2) * w.1 := by
      ring
    rw [this, hx, hy]
    ring
  have hg1 : g 1 * wedge v w = 0 := by
    dsimp [wedge]
    have : g 1 * (v.1 * w.2 - v.2 * w.1) =
        v.1 * (g 0 * v.2 + g 1 * w.2) - v.2 * (g 0 * v.1 + g 1 * w.1) := by
      ring
    rw [this, hx, hy]
    ring
  have h0 : g 0 = 0 := (eq_zero_or_eq_zero_of_mul_eq_zero hg0).resolve_right h
  have h1 : g 1 = 0 := (eq_zero_or_eq_zero_of_mul_eq_zero hg1).resolve_right h
  exact Fin.forall_fin_two.mpr ⟨h0, h1⟩

/-- A **Poincaré (first-return) map** for the autonomous field `f` on the
parametrized section `σ`.

* `domain` is the set of section parameters on which the first return is
  defined;
* `τ y` is the first-return time of the orbit starting at `σ y`;
* `P y` is the section parameter of the return point, so
  `orbit y (τ y) = σ (P y)`;
* `orbit y` is a global integral curve of `f` with `orbit y 0 = σ y`.

The map is *data*: existence of such a structure for a concrete field is
a separate (often computer-assisted) theorem. -/
structure PoincareMap (f : E → E) (σ : ℝ → E) where
  domain : Set ℝ
  P : ℝ → ℝ
  τ : ℝ → ℝ
  orbit : ℝ → ℝ → E
  mapsTo_P : MapsTo P domain domain
  isIntegralCurve : ∀ y ∈ domain, IsIntegralCurve (orbit y) (aut f)
  init : ∀ y ∈ domain, orbit y 0 = σ y
  firstReturn : ∀ y ∈ domain, IsFirstReturnTime (orbit y) (σ '' domain) (τ y)
  return_eq : ∀ y ∈ domain, orbit y (τ y) = σ (P y)

namespace PoincareMap

variable {f : E → E} {σ : ℝ → E} (Φ : PoincareMap f σ)

/-- The geometric section, as a subset of the ambient space. -/
def sectionSet : Set E := σ '' Φ.domain

theorem mem_sectionSet_init {y : ℝ} (hy : y ∈ Φ.domain) : σ y ∈ Φ.sectionSet :=
  ⟨y, hy, rfl⟩

theorem mem_domain_P {y : ℝ} (hy : y ∈ Φ.domain) : Φ.P y ∈ Φ.domain :=
  Φ.mapsTo_P hy

/-- A fixed point of the Poincaré map produces a periodic orbit, of
primitive period equal to the first-return time.

No injectivity of `σ` is required: an earlier return to the starting
point would already be an earlier hit of the section. -/
theorem isPeriodicOrbit_core {y : ℝ} (hy : y ∈ Φ.domain) (hfix : Φ.P y = y) :
    0 < Φ.τ y ∧
      IsIntegralCurve (Φ.orbit y) (aut f) ∧
      Φ.orbit y (Φ.τ y) = Φ.orbit y 0 ∧
      (∀ t, 0 < t → t < Φ.τ y → Φ.orbit y t ≠ Φ.orbit y 0) := by
  have hτ := Φ.firstReturn y hy
  refine ⟨hτ.1, Φ.isIntegralCurve y hy, ?_, ?_⟩
  · calc
      Φ.orbit y (Φ.τ y) = σ (Φ.P y) := Φ.return_eq y hy
      _ = σ y := by rw [hfix]
      _ = Φ.orbit y 0 := (Φ.init y hy).symm
  · intro t ht0 htτ hteq
    have hmem : Φ.orbit y t ∈ σ '' Φ.domain := by
      rw [hteq, Φ.init y hy]
      exact ⟨y, hy, rfl⟩
    exact hτ.2.2 t ⟨ht0, htτ⟩ hmem

/-- Specialization to a planar polynomial vector field. -/
theorem _root_.PlanarPolyVectorField.isPeriodicOrbit_of_poincare_fixedPoint
    {F : PlanarPolyVectorField} {σ : ℝ → ℝ × ℝ} (Φ : PoincareMap F.toFun σ)
    {y : ℝ} (hy : y ∈ Φ.domain) (hfix : Φ.P y = y) :
    F.IsPeriodicOrbit (Φ.orbit y) (Φ.τ y) := by
  have h := Φ.isPeriodicOrbit_core hy hfix
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2⟩
  simpa [aut_eq_vectorField] using h.2.1

/-- If a primitive periodic orbit starts on the section and its primitive
period is a first-return time to the section, and if `σ` is injective on
the domain, then the starting parameter is a fixed point of `P`. -/
theorem fixedPoint_of_isPeriodicOrbit {y T : ℝ} (hy : y ∈ Φ.domain)
    (hper_pos : 0 < T)
    (hper_int : IsIntegralCurve (Φ.orbit y) (aut f))
    (hper_ret : Φ.orbit y T = Φ.orbit y 0)
    (hper_prim : ∀ t, 0 < t → t < T → Φ.orbit y t ≠ Φ.orbit y 0)
    (hfirst : IsFirstReturnTime (Φ.orbit y) Φ.sectionSet T)
    (hinj : InjOn σ Φ.domain) :
    Φ.P y = y ∧ Φ.τ y = T := by
  let _ := hper_pos
  let _ := hper_int
  let _ := hper_prim
  have hτ := Φ.firstReturn y hy
  have hTeq : Φ.τ y = T := hτ.unique hfirst
  refine ⟨?_, hTeq⟩
  have : σ (Φ.P y) = σ y := by
    calc
      σ (Φ.P y) = Φ.orbit y (Φ.τ y) := (Φ.return_eq y hy).symm
      _ = Φ.orbit y T := by rw [hTeq]
      _ = Φ.orbit y 0 := hper_ret
      _ = σ y := Φ.init y hy
  exact hinj (Φ.mem_domain_P hy) hy this

/-- `y` is an **isolated fixed point** of the Poincaré map. -/
def IsIsolatedFixedPoint (y : ℝ) : Prop :=
  y ∈ Φ.domain ∧ Φ.P y = y ∧
    ∃ V : Set ℝ, IsOpen V ∧ y ∈ V ∧ ∀ z ∈ V ∩ Φ.domain, Φ.P z = z → z = y

/-- Predicate: `P` is monotone on a set of parameters. This is recorded as
data / a hypothesis, not as a theorem. A global Poincaré map on a long
planar segment need not be monotone or even continuous (orbits can escape,
as in the Songling example). Local monotonicity in a flow box would
require a flow-box theorem or a Jordan argument, which Mathlib does not
currently provide for this use. -/
def IsMonotoneOn (J : Set ℝ) : Prop := MonotoneOn Φ.P J

/-- Hypothesis used to upgrade an isolated fixed point of `P` to a limit
cycle: every periodic orbit that remains in a neighbourhood `U` of the
cycle hits the section at `σ z` for some parameter `z` near the fixed
point, and the time of that orbit is a first-return time to the section.

In the plane this is the standard “nearby orbits meet a transversal”
fact. It is *not* proved here.

**Deprecated, and unsatisfiable as stated (M0 finding).** It demands
`γ' 0 = σ z` for *every* periodic `γ'` in `U`, including the cycle restarted
half a period later. See `PoincareMap.not_nearbyOrbitsHitSection` in
`Hilbert16.PoincareFlaw`. Use `LocalPoincareMap` / `BracketCert` in
`Hilbert16.LocalPoincare` instead. -/
def NearbyOrbitsHitSection (y : ℝ) (U : Set E) (V : Set ℝ) : Prop :=
  y ∈ V ∧
  ∀ (γ' : ℝ → E) (T' : ℝ),
    0 < T' →
    IsIntegralCurve γ' (aut f) →
    γ' T' = γ' 0 →
    (∀ t, 0 < t → t < T' → γ' t ≠ γ' 0) →
    range γ' ⊆ U →
    ∃ z ∈ V ∩ Φ.domain, γ' 0 = σ z ∧ IsFirstReturnTime γ' Φ.sectionSet T'

/-- An isolated fixed point of `P` yields a limit cycle of a planar
polynomial field, granted:

* `LocallyLipschitz F.toFun` (true for C¹, hence for polynomial, fields;
  not unfolded here);
* injectivity of the section parametrization;
* the hitting hypothesis `NearbyOrbitsHitSection`.

No Jordan-curve theorem is used. -/
theorem _root_.PlanarPolyVectorField.isLimitCycle_of_isolated_fixedPoint
    {F : PlanarPolyVectorField} {σ : ℝ → ℝ × ℝ} (Φ : PoincareMap F.toFun σ)
    {y : ℝ} (hiso : Φ.IsIsolatedFixedPoint y)
    (hf : LocallyLipschitz F.toFun) (hinj : InjOn σ Φ.domain)
    {U : Set (ℝ × ℝ)} {V : Set ℝ}
    (hUo : IsOpen U) (hUsub : range (Φ.orbit y) ⊆ U)
    (hhit : Φ.NearbyOrbitsHitSection y U V)
    (hViso : ∀ z ∈ V ∩ Φ.domain, Φ.P z = z → z = y) :
    F.IsLimitCycle (Φ.orbit y) (Φ.τ y) := by
  rcases hiso with ⟨hy, hfix, _⟩
  refine ⟨PlanarPolyVectorField.isPeriodicOrbit_of_poincare_fixedPoint Φ hy hfix, ?_⟩
  refine ⟨U, hUo, hUsub, ?_⟩
  intro γ' T' hper hsub
  have hγ'ic : IsIntegralCurve γ' (aut F.toFun) := by
    simpa [aut_eq_vectorField] using hper.2.1
  have hhit' := hhit.2 γ' T' hper.1 hγ'ic hper.2.2.1 hper.2.2.2 hsub
  rcases hhit' with ⟨z, hzV, hstart, hfirst⟩
  have hz : z ∈ Φ.domain := hzV.2
  -- Uniqueness of integral curves: `γ'` is the packaged orbit of `z`.
  have hγeq : γ' = Φ.orbit z :=
    IsIntegralCurve.eq_of_locallyLipschitz hf hγ'ic
      (Φ.isIntegralCurve z hz) (by rw [hstart, Φ.init z hz])
  -- Hence `z` is a fixed point of `P`.
  have hfixz : Φ.P z = z := by
    have hpair := Φ.fixedPoint_of_isPeriodicOrbit hz hper.1
      (hγeq ▸ hγ'ic)
      (by simpa [hγeq] using hper.2.2.1)
      (by simpa [hγeq] using hper.2.2.2)
      (by simpa [hγeq] using hfirst) hinj
    exact hpair.1
  have hzy : z = y := hViso z hzV hfixz
  rw [hγeq, hzy]

/-- **Sign-change lemma.** If the Poincaré map is continuous on the
closed interval `[a, b]` and `P − id` changes sign at the endpoints,
then `P` has a fixed point in the open interval `(a, b)`, and the
corresponding orbit is periodic.

This is the intermediate value theorem applied to `P − id`. Isolation
(hence a limit cycle, rather than a band of periodic orbits) is *not*
claimed. -/
theorem exists_fixedPoint_of_sign_change {a b : ℝ} (hab : a < b)
    (hI : Icc a b ⊆ Φ.domain) (hC : ContinuousOn Φ.P (Icc a b))
    (hsgn : (Φ.P a - a) * (Φ.P b - b) < 0) :
    ∃ y ∈ Ioo a b, Φ.P y = y := by
  let _ := hI -- records that `[a, b]` lies in the domain of `P`
  let g : ℝ → ℝ := fun y => Φ.P y - y
  have hg : ContinuousOn g (Icc a b) := hC.sub continuousOn_id
  have haI : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hbI : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hcases : 0 < g a ∧ g b < 0 ∨ g a < 0 ∧ 0 < g b := by
    simpa [g] using (mul_neg_iff.mp hsgn)
  have hy_of : ∀ {y}, y ∈ Icc a b → g y = 0 → y ∈ Ioo a b ∧ Φ.P y = y := by
    intro y hyI hg0
    have hyeq : Φ.P y = y := sub_eq_zero.mp hg0
    have hy0 : y ≠ a := by
      intro h
      have : g a = 0 := by simpa [g, h] using hg0
      rcases hcases with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith
    have hyb : y ≠ b := by
      intro h
      have : g b = 0 := by simpa [g, h] using hg0
      rcases hcases with ⟨_, hb⟩ | ⟨_, hb⟩ <;> linarith
    exact ⟨⟨lt_of_le_of_ne hyI.1 (Ne.symm hy0), lt_of_le_of_ne hyI.2 hyb⟩, hyeq⟩
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · -- 0 < g a and g b < 0
    have h0 : (0 : ℝ) ∈ Icc (g b) (g a) := ⟨hb.le, ha.le⟩
    obtain ⟨y, hyI, hy0⟩ := (intermediate_value_Icc' hab.le hg) h0
    exact ⟨y, (hy_of hyI (by exact hy0)).1, (hy_of hyI (by exact hy0)).2⟩
  · -- g a < 0 and 0 < g b
    have h0 : (0 : ℝ) ∈ Icc (g a) (g b) := ⟨ha.le, hb.le⟩
    obtain ⟨y, hyI, hy0⟩ := (intermediate_value_Icc hab.le hg) h0
    exact ⟨y, (hy_of hyI (by exact hy0)).1, (hy_of hyI (by exact hy0)).2⟩

/-- A sign change of a continuous Poincaré map produces a periodic orbit
of the underlying planar polynomial field. -/
theorem _root_.PlanarPolyVectorField.exists_periodicOrbit_of_sign_change
    {F : PlanarPolyVectorField} {σ : ℝ → ℝ × ℝ} (Φ : PoincareMap F.toFun σ)
    {a b : ℝ} (hab : a < b) (hI : Icc a b ⊆ Φ.domain)
    (hC : ContinuousOn Φ.P (Icc a b))
    (hsgn : (Φ.P a - a) * (Φ.P b - b) < 0) :
    ∃ y ∈ Ioo a b, F.IsPeriodicOrbit (Φ.orbit y) (Φ.τ y) := by
  obtain ⟨y, hy, hfix⟩ := Φ.exists_fixedPoint_of_sign_change hab hI hC hsgn
  exact ⟨y, hy, PlanarPolyVectorField.isPeriodicOrbit_of_poincare_fixedPoint Φ
    (hI ⟨hy.1.le, hy.2.le⟩) hfix⟩

end PoincareMap

/-- Time translation of an integral curve of an autonomous field remains an
integral curve of the same field. -/
theorem isIntegralCurve_aut_comp_add {f : E → E} {γ : ℝ → E}
    (hγ : IsIntegralCurve γ (aut f)) (dt : ℝ) :
    IsIntegralCurve (γ ∘ (· + dt)) (aut f) := by
  convert hγ.comp_add dt
  funext t x
  simp [aut]

theorem isIntegralCurve_aut_comp_sub {f : E → E} {γ : ℝ → E}
    (hγ : IsIntegralCurve γ (aut f)) (dt : ℝ) :
    IsIntegralCurve (γ ∘ (· - dt)) (aut f) := by
  convert hγ.comp_sub dt
  funext t x
  simp [aut]

namespace PoincareMap

variable {f : E → E} {σ : ℝ → E} (Φ : PoincareMap f σ)

/-- Shifting the time origin of a periodic first-return orbit by one period
does not change the curve, once the field is locally Lipschitz. -/
theorem orbit_shift_period (hf : LocallyLipschitz f) {z : ℝ}
    (hz : z ∈ Φ.domain) (hfix : Φ.P z = z) :
    (fun u => Φ.orbit z (u + Φ.τ z)) = Φ.orbit z := by
  refine IsIntegralCurve.eq_of_locallyLipschitz hf
    (isIntegralCurve_aut_comp_add (Φ.isIntegralCurve z hz) (Φ.τ z))
    (Φ.isIntegralCurve z hz) (t₀ := 0) ?_
  -- agree at time 0: `orbit (0 + τ z) = orbit 0`
  simpa using (Φ.isPeriodicOrbit_core hz hfix).2.2.1

theorem orbit_shift_period_neg (hf : LocallyLipschitz f) {z : ℝ}
    (hz : z ∈ Φ.domain) (hfix : Φ.P z = z) :
    (fun u => Φ.orbit z (u - Φ.τ z)) = Φ.orbit z := by
  refine IsIntegralCurve.eq_of_locallyLipschitz hf
    (isIntegralCurve_aut_comp_sub (Φ.isIntegralCurve z hz) (Φ.τ z))
    (Φ.isIntegralCurve z hz) (t₀ := Φ.τ z) ?_
  -- agree at time `τ z`: left is `orbit (τ z - τ z) = orbit 0`
  show Φ.orbit z (Φ.τ z - Φ.τ z) = Φ.orbit z (Φ.τ z)
  simp [(Φ.isPeriodicOrbit_core hz hfix).2.2.1]

theorem orbit_add_nat_mul_period (hf : LocallyLipschitz f) {z : ℝ}
    (hz : z ∈ Φ.domain) (hfix : Φ.P z = z) (n : ℕ) (u : ℝ) :
    Φ.orbit z (u + n * Φ.τ z) = Φ.orbit z u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have hrw : ((n + 1 : ℕ) : ℝ) * Φ.τ z = n * Φ.τ z + Φ.τ z := by
      rw [Nat.cast_succ, add_mul, one_mul]
    calc
      Φ.orbit z (u + (n + 1 : ℕ) * Φ.τ z)
          = Φ.orbit z ((u + n * Φ.τ z) + Φ.τ z) := by
            rw [hrw, add_assoc]
      _ = Φ.orbit z (u + n * Φ.τ z) := by
            simpa using congrArg (fun g : ℝ → E => g (u + n * Φ.τ z))
              (Φ.orbit_shift_period hf hz hfix)
      _ = Φ.orbit z u := ih u

theorem orbit_sub_nat_mul_period (hf : LocallyLipschitz f) {z : ℝ}
    (hz : z ∈ Φ.domain) (hfix : Φ.P z = z) (n : ℕ) (u : ℝ) :
    Φ.orbit z (u - n * Φ.τ z) = Φ.orbit z u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have hrw : ((n + 1 : ℕ) : ℝ) * Φ.τ z = n * Φ.τ z + Φ.τ z := by
      rw [Nat.cast_succ, add_mul, one_mul]
    calc
      Φ.orbit z (u - (n + 1 : ℕ) * Φ.τ z)
          = Φ.orbit z ((u - n * Φ.τ z) - Φ.τ z) := by
            rw [hrw, sub_add_eq_sub_sub]
      _ = Φ.orbit z (u - n * Φ.τ z) := by
            simpa using congrArg (fun g : ℝ → E => g (u - n * Φ.τ z))
              (Φ.orbit_shift_period_neg hf hz hfix)
      _ = Φ.orbit z u := ih u

theorem orbit_add_int_mul_period (hf : LocallyLipschitz f) {z : ℝ}
    (hz : z ∈ Φ.domain) (hfix : Φ.P z = z) (n : ℤ) (u : ℝ) :
    Φ.orbit z (u + n * Φ.τ z) = Φ.orbit z u := by
  cases n with
  | ofNat k =>
    simpa using Φ.orbit_add_nat_mul_period hf hz hfix k u
  | negSucc k =>
    -- `negSucc k = -(k+1)`
    have : (Int.negSucc k : ℝ) * Φ.τ z = -((k + 1 : ℕ) : ℝ) * Φ.τ z := by
      simp
    -- `u + nτ = u - (k+1)τ`
    have hrew : u + (Int.negSucc k : ℝ) * Φ.τ z = u - (k + 1 : ℕ) * Φ.τ z := by
      simp [sub_eq_add_neg]
      ring
    rw [hrew]
    exact Φ.orbit_sub_nat_mul_period hf hz hfix (k + 1) u

/-- The only section point on a first-return periodic orbit is the starting
point of that orbit. -/
theorem sectionSet_inter_orbit_eq (hf : LocallyLipschitz f) {z : ℝ}
    (hz : z ∈ Φ.domain) (hfix : Φ.P z = z) :
    range (Φ.orbit z) ∩ Φ.sectionSet = {σ z} := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨⟨t, rfl⟩, ⟨w, hw, hσ⟩⟩
    -- Reduce `t` into `[0, τ z)` by subtracting `⌊t/τ⌋ • τ`.
    have hτpos : 0 < Φ.τ z := (Φ.isPeriodicOrbit_core hz hfix).1
    let n : ℤ := Int.floor (t / Φ.τ z)
    let r : ℝ := t - n * Φ.τ z
    have hr0 : 0 ≤ r := by
      have hle : (n : ℝ) ≤ t / Φ.τ z := Int.floor_le _
      have := mul_le_mul_of_nonneg_right hle hτpos.le
      dsimp [r]
      linarith [div_mul_cancel₀ t hτpos.ne']
    have hrτ : r < Φ.τ z := by
      have hlt : t / Φ.τ z < (n : ℝ) + 1 := Int.lt_floor_add_one _
      have := mul_lt_mul_of_pos_right hlt hτpos
      have hre : (t / Φ.τ z) * Φ.τ z = t := div_mul_cancel₀ t hτpos.ne'
      have hre2 : ((n : ℝ) + 1) * Φ.τ z = n * Φ.τ z + Φ.τ z := by ring
      dsimp [r]
      linarith
    have htr : Φ.orbit z t = Φ.orbit z r := by
      have : t = r + n * Φ.τ z := by dsimp [r]; ring
      rw [this]
      exact Φ.orbit_add_int_mul_period hf hz hfix n r
    -- `hσ : σ w = orbit z t`, so `orbit z r = σ w ∈ sectionSet`.
    have hpt : Φ.orbit z r = σ w := by
      rw [← htr, ← hσ]
    have : r = 0 := by
      by_contra hrne
      have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrne)
      exact (Φ.firstReturn z hz).2.2 r ⟨hrpos, hrτ⟩ (by
        rw [hpt]
        exact ⟨w, hw, rfl⟩)
    -- r = 0 ⇒ orbit z t = orbit z 0 = σ z
    apply mem_singleton_iff.mpr
    calc
      Φ.orbit z t = Φ.orbit z r := htr
      _ = Φ.orbit z 0 := by rw [this]
      _ = σ z := Φ.init z hz
  · intro hx
    rw [mem_singleton_iff] at hx
    subst x
    exact ⟨⟨0, Φ.init z hz⟩, ⟨z, hz, rfl⟩⟩

/-- Distinct fixed points of an injective section's Poincaré map give
geometrically distinct periodic orbits. -/
theorem distinct_orbits_of_distinct_fixedPoints
    (hf : LocallyLipschitz f) {y z : ℝ}
    (hy : y ∈ Φ.domain) (hz : z ∈ Φ.domain)
    (hfy : Φ.P y = y) (hfz : Φ.P z = z)
    (hne : y ≠ z) (hinj : InjOn σ Φ.domain) :
    range (Φ.orbit y) ≠ range (Φ.orbit z) := by
  let _ := hfy
  intro hrange
  have hσy : σ y ∈ range (Φ.orbit z) ∩ Φ.sectionSet := by
    refine ⟨?_, ⟨y, hy, rfl⟩⟩
    rw [← hrange]
    exact ⟨0, Φ.init y hy⟩
  have : σ y = σ z := by
    have := (Φ.sectionSet_inter_orbit_eq hf hz hfz).subset hσy
    simpa using this
  exact hne (hinj hy hz this)

/-- Four sign changes of a continuous Poincaré map, on pairwise disjoint
parameter intervals, produce four geometrically distinct periodic orbits. -/
theorem four_sign_changes_four_periodicOrbits
    (hf : LocallyLipschitz f) (hinj : InjOn σ Φ.domain)
    {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (h₃ : a₃ < b₃) (h₄ : a₄ < b₄)
    (hI₁ : Icc a₁ b₁ ⊆ Φ.domain) (hI₂ : Icc a₂ b₂ ⊆ Φ.domain)
    (hI₃ : Icc a₃ b₃ ⊆ Φ.domain) (hI₄ : Icc a₄ b₄ ⊆ Φ.domain)
    (hd12 : Disjoint (Icc a₁ b₁) (Icc a₂ b₂))
    (hd13 : Disjoint (Icc a₁ b₁) (Icc a₃ b₃))
    (hd14 : Disjoint (Icc a₁ b₁) (Icc a₄ b₄))
    (hd23 : Disjoint (Icc a₂ b₂) (Icc a₃ b₃))
    (hd24 : Disjoint (Icc a₂ b₂) (Icc a₄ b₄))
    (hd34 : Disjoint (Icc a₃ b₃) (Icc a₄ b₄))
    (hC : ContinuousOn Φ.P (Icc a₁ b₁ ∪ Icc a₂ b₂ ∪ Icc a₃ b₃ ∪ Icc a₄ b₄))
    (s₁ : (Φ.P a₁ - a₁) * (Φ.P b₁ - b₁) < 0)
    (s₂ : (Φ.P a₂ - a₂) * (Φ.P b₂ - b₂) < 0)
    (s₃ : (Φ.P a₃ - a₃) * (Φ.P b₃ - b₃) < 0)
    (s₄ : (Φ.P a₄ - a₄) * (Φ.P b₄ - b₄) < 0) :
    ∃ y₁ y₂ y₃ y₄,
      y₁ ∈ Ioo a₁ b₁ ∧ y₂ ∈ Ioo a₂ b₂ ∧ y₃ ∈ Ioo a₃ b₃ ∧ y₄ ∈ Ioo a₄ b₄ ∧
      Φ.P y₁ = y₁ ∧ Φ.P y₂ = y₂ ∧ Φ.P y₃ = y₃ ∧ Φ.P y₄ = y₄ ∧
      range (Φ.orbit y₁) ≠ range (Φ.orbit y₂) ∧
      range (Φ.orbit y₁) ≠ range (Φ.orbit y₃) ∧
      range (Φ.orbit y₁) ≠ range (Φ.orbit y₄) ∧
      range (Φ.orbit y₂) ≠ range (Φ.orbit y₃) ∧
      range (Φ.orbit y₂) ≠ range (Φ.orbit y₄) ∧
      range (Φ.orbit y₃) ≠ range (Φ.orbit y₄) := by
  have hC₁ : ContinuousOn Φ.P (Icc a₁ b₁) :=
    hC.mono (fun _ hx => .inl <| .inl <| .inl hx)
  have hC₂ : ContinuousOn Φ.P (Icc a₂ b₂) :=
    hC.mono (fun _ hx => .inl <| .inl <| .inr hx)
  have hC₃ : ContinuousOn Φ.P (Icc a₃ b₃) :=
    hC.mono (fun _ hx => .inl <| .inr hx)
  have hC₄ : ContinuousOn Φ.P (Icc a₄ b₄) :=
    hC.mono (fun _ hx => .inr hx)
  obtain ⟨y₁, hy₁, hf₁⟩ := Φ.exists_fixedPoint_of_sign_change h₁ hI₁ hC₁ s₁
  obtain ⟨y₂, hy₂, hf₂⟩ := Φ.exists_fixedPoint_of_sign_change h₂ hI₂ hC₂ s₂
  obtain ⟨y₃, hy₃, hf₃⟩ := Φ.exists_fixedPoint_of_sign_change h₃ hI₃ hC₃ s₃
  obtain ⟨y₄, hy₄, hf₄⟩ := Φ.exists_fixedPoint_of_sign_change h₄ hI₄ hC₄ s₄
  have memIcc {a b y : ℝ} (h : y ∈ Ioo a b) : y ∈ Icc a b := ⟨h.1.le, h.2.le⟩
  have ne_of {A B : Set ℝ} (hd : Disjoint A B) {y z : ℝ}
      (hy : y ∈ A) (hz : z ∈ B) : y ≠ z := by
    intro h; subst h; exact disjoint_left.mp hd hy hz
  have n12 := ne_of hd12 (memIcc hy₁) (memIcc hy₂)
  have n13 := ne_of hd13 (memIcc hy₁) (memIcc hy₃)
  have n14 := ne_of hd14 (memIcc hy₁) (memIcc hy₄)
  have n23 := ne_of hd23 (memIcc hy₂) (memIcc hy₃)
  have n24 := ne_of hd24 (memIcc hy₂) (memIcc hy₄)
  have n34 := ne_of hd34 (memIcc hy₃) (memIcc hy₄)
  exact ⟨y₁, y₂, y₃, y₄, hy₁, hy₂, hy₃, hy₄, hf₁, hf₂, hf₃, hf₄,
    Φ.distinct_orbits_of_distinct_fixedPoints hf (hI₁ (memIcc hy₁)) (hI₂ (memIcc hy₂))
      hf₁ hf₂ n12 hinj,
    Φ.distinct_orbits_of_distinct_fixedPoints hf (hI₁ (memIcc hy₁)) (hI₃ (memIcc hy₃))
      hf₁ hf₃ n13 hinj,
    Φ.distinct_orbits_of_distinct_fixedPoints hf (hI₁ (memIcc hy₁)) (hI₄ (memIcc hy₄))
      hf₁ hf₄ n14 hinj,
    Φ.distinct_orbits_of_distinct_fixedPoints hf (hI₂ (memIcc hy₂)) (hI₃ (memIcc hy₃))
      hf₂ hf₃ n23 hinj,
    Φ.distinct_orbits_of_distinct_fixedPoints hf (hI₂ (memIcc hy₂)) (hI₄ (memIcc hy₄))
      hf₂ hf₄ n24 hinj,
    Φ.distinct_orbits_of_distinct_fixedPoints hf (hI₃ (memIcc hy₃)) (hI₄ (memIcc hy₄))
      hf₃ hf₄ n34 hinj⟩

end PoincareMap

namespace PoincareMap

variable {f : ℝ × ℝ → ℝ × ℝ} {σ : ℝ → ℝ × ℝ} (Φ : PoincareMap f σ)

/-- For a vertical section `σ y = (x₀, y)`, the Poincaré map is the
`y`-coordinate of the return point. Consequently `P` is continuous on
any set on which the return point `y ↦ orbit y (τ y)` is continuous.

This is the only continuity statement proved in this file; the general
IFT-plus-flow argument is not formalized here. -/
theorem P_eq_snd_of_vertical {x₀ : ℝ} (hσ : σ = verticalSection x₀)
    {y : ℝ} (hy : y ∈ Φ.domain) :
    Φ.P y = (Φ.orbit y (Φ.τ y)).2 := by
  have hret := Φ.return_eq y hy
  -- `orbit y (τ y) = σ (P y) = (x₀, P y)`
  have : Φ.orbit y (Φ.τ y) = (x₀, Φ.P y) := by
    simpa [hσ, verticalSection] using hret
  exact (congrArg Prod.snd this).symm

theorem continuousOn_P_of_vertical {x₀ : ℝ} (hσ : σ = verticalSection x₀)
    {J : Set ℝ} (hJ : J ⊆ Φ.domain)
    (hret : ContinuousOn (fun y => Φ.orbit y (Φ.τ y)) J) :
    ContinuousOn Φ.P J := by
  have hfun : ∀ z ∈ J, Φ.P z = (Φ.orbit z (Φ.τ z)).2 :=
    fun z hz => Φ.P_eq_snd_of_vertical hσ (hJ hz)
  have hcomp : ContinuousOn (fun z => (Φ.orbit z (Φ.τ z)).2) J :=
    continuous_snd.comp_continuousOn hret
  exact hcomp.congr hfun

end PoincareMap
