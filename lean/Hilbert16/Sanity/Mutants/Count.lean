import Hilbert16.Sanity.Definitions
import Hilbert16.Sanity.OneCycle

/-! # Mutation control for counting parametrized cycles -/

open Set

namespace Mutant.C1

/-- C1: count pairs consisting of a parametrization and a period, not orbit images. -/
def limitCycleSet (F : PlanarPolyVectorField) : Set ((ℝ → ℝ × ℝ) × ℝ) :=
  {c | F.IsLimitCycle c.1 c.2}

/-- Count cycles according to the mutant set. -/
noncomputable def numLimitCycles (F : PlanarPolyVectorField) : ℕ∞ :=
  (limitCycleSet F).encard

/-- Two time shifts of the same unit circle give different entries in the mutant count. -/
theorem c1_kills_cubicOneCycle_numLimitCycles : numLimitCycles cubicOneCycle ≠ 1 := by
  let γ : ℝ → ℝ × ℝ := fun t ↦ (Real.cos t, Real.sin t)
  let T : ℝ := 2 * Real.pi
  let S : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1}
  have hS : S ∈ cubicOneCycle.limitCycleSet := by
    rw [cubicOneCycle_limitCycleSet]
    exact mem_singleton _
  obtain ⟨γ₀, T₀, h₀, hr₀⟩ := hS
  have hr : range γ = S := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      change Real.cos t ^ 2 + Real.sin t ^ 2 = 1
      rw [add_comm]
      exact Real.sin_sq_add_cos_sq t
    · intro hp
      obtain ⟨t, hx, hy⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one hp
      exact ⟨t, Prod.ext hx hy⟩
  have hc : linearCenter.IsPeriodicOrbit γ T := linearCenter_isPeriodicOrbit_unitCircle
  have hper : cubicOneCycle.IsPeriodicOrbit γ T := by
    refine ⟨hc.1, ?_, hc.2.2⟩
    intro t
    have hv : cubicOneCycle.toFun (γ t) = linearCenter.toFun (γ t) := by
      rw [cubicOneCycle_toFun, linearCenter_toFun]
      have hs : γ t ∈ S := hr ▸ (mem_range_self t)
      change (γ t).1 ^ 2 + (γ t).2 ^ 2 = 1 at hs
      have hfactor : 1 - (γ t).1 ^ 2 - (γ t).2 ^ 2 = 0 := by linarith
      simp [hfactor]
    change HasDerivAt γ (cubicOneCycle.toFun (γ t)) t
    rw [hv]
    exact hc.2.1 t
  have hl : cubicOneCycle.IsLimitCycle γ T := h₀.of_range_eq hper (hr.trans hr₀)
  obtain ⟨hshift, hshiftRange⟩ := hper.comp_add Real.pi
  have hlshift : cubicOneCycle.IsLimitCycle (fun t ↦ γ (t + Real.pi)) T :=
    hl.of_range_eq hshift hshiftRange
  have hne : (γ, T) ≠ ((fun t ↦ γ (t + Real.pi)), T) := by
    intro heq
    have hx := congrArg (fun c : (ℝ → ℝ × ℝ) × ℝ ↦ (c.1 0).1) heq
    norm_num [γ, Real.cos_pi] at hx
  have hlt : 1 < (limitCycleSet cubicOneCycle).encard :=
    one_lt_encard_iff.mpr ⟨(γ, T), (fun t ↦ γ (t + Real.pi), T), hl, hlshift, hne⟩
  exact ne_of_gt hlt

end Mutant.C1

#print axioms Mutant.C1.c1_kills_cubicOneCycle_numLimitCycles
