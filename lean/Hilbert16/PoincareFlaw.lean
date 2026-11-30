/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.ShiFamily

/-!
# The old hitting hypothesis is unsatisfiable (formal record of a flaw)

`PoincareMap.NearbyOrbitsHitSection y U V` asks that **every** periodic
integral curve `γ'` with range in `U` *starts* on the section, `γ' 0 = σ z`.
The cycle through a fixed point, re-parametrized to start half a period later,
is such a curve and does not start on the section, because the first-return
property forbids section hits on `(0, τ)`.

Consequently:

* `PoincareMap.not_nearbyOrbitsHitSection`: the hypothesis fails at every
  fixed point, for every `U ⊇ range (orbit y)`;
* `SignChangeCycleData.false`: the old per-bracket data is uninhabitable;
* `not_yuZengCertificate`: the old target `YuZengCertificate` is **false**.
  The old reduction `hilbertNumber_two_ge_four_of_yuZengCertificate` is
  correct but vacuous.
* The statement left as `sorry` in an earlier route, not in this release
  (`shi_poincare_certificate`), is **false** for the same reason; that route proved it
  (`shi_poincare_certificate_statement_false`).

The replacement interface is in `Hilbert16.LocalPoincare` and
`Hilbert16.YuZengTarget`.
-/

open Set Function

namespace PoincareMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → E} {σ : ℝ → E} (Φ : PoincareMap f σ)

/-- **The flaw.** For a locally Lipschitz field, at any fixed point `y` of the
Poincaré map and for any `U` containing the cycle, `NearbyOrbitsHitSection`
fails: the time-shifted cycle `t ↦ orbit y (t + τ/2)` is a counterexample. -/
theorem not_nearbyOrbitsHitSection (hf : LocallyLipschitz f) {y : ℝ}
    (hy : y ∈ Φ.domain) (hfix : Φ.P y = y) {U : Set E} {V : Set ℝ}
    (hU : range (Φ.orbit y) ⊆ U) : ¬ Φ.NearbyOrbitsHitSection y U V := by
  rintro ⟨-, hhit⟩
  have core := Φ.isPeriodicOrbit_core hy hfix
  set τ := Φ.τ y with hτdef
  have hτ : 0 < τ := core.1
  have hic := Φ.isIntegralCurve y hy
  let γ' : ℝ → E := fun t => Φ.orbit y (t + τ / 2)
  have hγ'ic : IsIntegralCurve γ' (aut f) := isIntegralCurve_aut_comp_add hic (τ / 2)
  have hshift := Φ.orbit_shift_period hf hy hfix
  have hper : γ' τ = γ' 0 := by
    show Φ.orbit y (τ + τ / 2) = Φ.orbit y (0 + τ / 2)
    rw [zero_add, add_comm]
    exact congrFun hshift (τ / 2)
  have hprim : ∀ t, 0 < t → t < τ → γ' t ≠ γ' 0 := by
    intro t ht0 htτ heq
    -- the curves `u ↦ orbit (u + t)` and `orbit` agree at `u = τ/2`
    have hc : (fun u => Φ.orbit y (u + t)) = Φ.orbit y :=
      IsIntegralCurve.eq_of_locallyLipschitz hf (isIntegralCurve_aut_comp_add hic t) hic
        (t₀ := τ / 2) (by simpa [γ', add_comm] using heq)
    have h0 : Φ.orbit y t = Φ.orbit y 0 := by
      simpa using congrArg (fun g : ℝ → E => g 0) hc
    exact core.2.2.2 t ht0 htτ h0
  have hrange : range γ' ⊆ U := by
    rintro _ ⟨t, rfl⟩
    exact hU ⟨t + τ / 2, rfl⟩
  obtain ⟨z, hz, h0, -⟩ := hhit γ' τ hτ hγ'ic hper hprim hrange
  have hmem : Φ.orbit y (τ / 2) ∈ σ '' Φ.domain := by
    refine ⟨z, hz.2, ?_⟩
    simpa [γ'] using h0.symm
  exact (Φ.firstReturn y hy).2.2 (τ / 2) ⟨by linarith, by linarith⟩ hmem

end PoincareMap

/-- The old per-bracket certificate data can never be supplied. -/
theorem SignChangeCycleData.false {F : PlanarPolyVectorField} {σ : ℝ → ℝ × ℝ}
    {Φ : PoincareMap F.toFun σ} {a b : ℝ} (hD : SignChangeCycleData Φ a b)
    (hf : LocallyLipschitz F.toFun) : False := by
  obtain ⟨y, hy, hfix⟩ := Φ.exists_fixedPoint_of_sign_change hD.lt hD.subset hD.cont hD.sign
  obtain ⟨U, -, hUsub, hhit⟩ := hD.hit y hy hfix
  exact Φ.not_nearbyOrbitsHitSection hf (hD.subset ⟨hy.1.le, hy.2.le⟩) hfix hUsub hhit

/-- **The old target is false.** `YuZengCertificate` (in `ShiFamily.lean`)
cannot be proved; the route through it is retired. -/
theorem not_yuZengCertificate : ¬ YuZengCertificate := by
  rintro ⟨Φ, D₁, -, -, -⟩
  exact D₁.false yuZengSystem_locallyLipschitz

