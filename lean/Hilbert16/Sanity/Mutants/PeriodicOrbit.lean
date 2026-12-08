import Hilbert16.Sanity.Definitions

/-! # Mutation controls for the periodic-orbit definition -/

open Set

namespace Mutant

private theorem center_at_origin :
    IsIntegralCurve (fun _ : ℝ => ((0 : ℝ), (0 : ℝ))) linearCenter.vectorField := by
  intro t
  change HasDerivAt _ (linearCenter.toFun (0, 0)) t
  simpa only [linearCenter_toFun, neg_zero, Prod.zero_eq_mk] using
    hasDerivAt_const t ((0 : ℝ), (0 : ℝ))

namespace P1

/-- Drop the requirement that the period be positive. -/
def IsPeriodicOrbit (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  IsIntegralCurve γ F.vectorField ∧
  γ T = γ 0 ∧
  (∀ t, 0 < t → t < T → γ t ≠ γ 0)

variable (F : PlanarPolyVectorField)

/-- The original isolation definition, evaluated with the mutant periodic orbit. -/
def IsLimitCycle (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  IsPeriodicOrbit F γ T ∧
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
    ∀ (γ' : ℝ → ℝ × ℝ) (T' : ℝ),
      IsPeriodicOrbit F γ' T' → range γ' ⊆ U → range γ' = range γ

/-- Geometric images of limit cycles under this mutant. -/
def limitCycleSet : Set (Set (ℝ × ℝ)) :=
  {C | ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsLimitCycle F γ T ∧ C = range γ}

/-- The count by image, as in the original definition. -/
noncomputable def numLimitCycles : ℕ∞ := (limitCycleSet F).encard

/-- Without positivity, the equilibrium with period zero refutes G4. -/
theorem p1_kills_G4 :
    ¬ (∀ (F : PlanarPolyVectorField) (p : ℝ × ℝ) (T : ℝ),
      ¬ IsPeriodicOrbit F (fun _ => p) T) := by
  intro h
  apply h linearCenter (0, 0) 0
  exact ⟨center_at_origin, rfl, fun t ht hlt => (not_lt_of_ge ht.le hlt).elim⟩

end P1

namespace P2

/-- Drop the requirement that there be no earlier positive return. -/
def IsPeriodicOrbit (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  0 < T ∧
  IsIntegralCurve γ F.vectorField ∧
  γ T = γ 0

variable (F : PlanarPolyVectorField)

/-- The original isolation definition, evaluated with the mutant periodic orbit. -/
def IsLimitCycle (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  IsPeriodicOrbit F γ T ∧
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
    ∀ (γ' : ℝ → ℝ × ℝ) (T' : ℝ),
      IsPeriodicOrbit F γ' T' → range γ' ⊆ U → range γ' = range γ

/-- Geometric images of limit cycles under this mutant. -/
def limitCycleSet : Set (Set (ℝ × ℝ)) :=
  {C | ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsLimitCycle F γ T ∧ C = range γ}

/-- The count by image, as in the original definition. -/
noncomputable def numLimitCycles : ℕ∞ := (limitCycleSet F).encard

/-- Without primitivity, the equilibrium with period one refutes G4. -/
theorem p2_kills_G4 :
    ¬ (∀ (F : PlanarPolyVectorField) (p : ℝ × ℝ) (T : ℝ),
      ¬ IsPeriodicOrbit F (fun _ => p) T) := by
  intro h
  exact h linearCenter (0, 0) 1 ⟨zero_lt_one, center_at_origin, rfl⟩

/-- Without primitivity, the unit circle with period `4π` refutes G2. -/
theorem p2_kills_G2 :
    ¬ (∀ (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) (T : ℝ),
      IsPeriodicOrbit F γ T → InjOn γ (Ico 0 T)) := by
  intro h
  let γ : ℝ → ℝ × ℝ := fun t => (Real.cos t, Real.sin t)
  have hγ : IsPeriodicOrbit linearCenter γ (4 * Real.pi) := by
    refine ⟨by positivity, linearCenter_isPeriodicOrbit_unitCircle.2.1, ?_⟩
    have he : 4 * Real.pi = 2 * Real.pi + 2 * Real.pi := by ring
    simp [γ, he]
  have h0 : (0 : ℝ) ∈ Ico 0 (4 * Real.pi) := ⟨le_rfl, by positivity⟩
  have h2 : 2 * Real.pi ∈ Ico 0 (4 * Real.pi) := by
    exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  have heq : γ 0 = γ (2 * Real.pi) := linearCenter_isPeriodicOrbit_unitCircle.2.2.1.symm
  have htimes := h linearCenter γ (4 * Real.pi) hγ h0 h2 heq
  linarith [Real.pi_pos]

end P2

namespace P3

/-- Drop the requirement that the curve return at time T. -/
def IsPeriodicOrbit (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  0 < T ∧
  IsIntegralCurve γ F.vectorField ∧
  (∀ t, 0 < t → t < T → γ t ≠ γ 0)

variable (F : PlanarPolyVectorField)

/-- The original isolation definition, evaluated with the mutant periodic orbit. -/
def IsLimitCycle (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  IsPeriodicOrbit F γ T ∧
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
    ∀ (γ' : ℝ → ℝ × ℝ) (T' : ℝ),
      IsPeriodicOrbit F γ' T' → range γ' ⊆ U → range γ' = range γ

/-- Geometric images of limit cycles under this mutant. -/
def limitCycleSet : Set (Set (ℝ × ℝ)) :=
  {C | ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsLimitCycle F γ T ∧ C = range γ}

/-- The count by image, as in the original definition. -/
noncomputable def numLimitCycles : ℕ∞ := (limitCycleSet F).encard

/-- Without the return clause, the horizontal translation refutes G1. -/
theorem p3_kills_G1 :
    ¬ (∀ (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) (T : ℝ),
      IsPeriodicOrbit F γ T → ∀ t : ℝ, γ (t + T) = γ t) := by
  intro h
  let F : PlanarPolyVectorField := ⟨1, 0⟩
  let γ : ℝ → ℝ × ℝ := fun t => (t, 0)
  have hγ : IsPeriodicOrbit F γ 1 := by
    refine ⟨zero_lt_one, ?_, ?_⟩
    · intro t
      change HasDerivAt γ (F.toFun (γ t)) t
      simpa [F, γ, PlanarPolyVectorField.toFun] using
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
    · intro t ht _ heq
      exact ht.ne' (congrArg Prod.fst heq)
  have heq := congrArg Prod.fst (h F γ 1 hγ 0)
  change (0 : ℝ) + 1 = 0 at heq
  norm_num at heq

end P3

namespace P4

/-- Require an integral curve only on `Icc 0 T`, not on all of ℝ. -/
def IsPeriodicOrbit (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  0 < T ∧
  IsIntegralCurveOn γ F.vectorField (Icc 0 T) ∧
  γ T = γ 0 ∧
  (∀ t, 0 < t → t < T → γ t ≠ γ 0)

variable (F : PlanarPolyVectorField)

/-- The original isolation definition, evaluated with the mutant periodic orbit. -/
def IsLimitCycle (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  IsPeriodicOrbit F γ T ∧
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
    ∀ (γ' : ℝ → ℝ × ℝ) (T' : ℝ),
      IsPeriodicOrbit F γ' T' → range γ' ⊆ U → range γ' = range γ

/-- Geometric images of limit cycles under this mutant. -/
def limitCycleSet : Set (Set (ℝ × ℝ)) :=
  {C | ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsLimitCycle F γ T ∧ C = range γ}

/-- The count by image, as in the original definition. -/
noncomputable def numLimitCycles : ℕ∞ := (limitCycleSet F).encard

/-- With only a one-lap integral curve, an altered continuation refutes G1. -/
theorem p4_kills_G1 :
    ¬ (∀ (F : PlanarPolyVectorField) (γ : ℝ → ℝ × ℝ) (T : ℝ),
      IsPeriodicOrbit F γ T → ∀ t : ℝ, γ (t + T) = γ t) := by
  intro h
  classical
  let T := 2 * Real.pi
  let c : ℝ → ℝ × ℝ := fun t => (Real.cos t, Real.sin t)
  let γ : ℝ → ℝ × ℝ := fun t => if t ∈ Icc 0 T then c t else (0, 0)
  have hc : linearCenter.IsPeriodicOrbit c T := linearCenter_isPeriodicOrbit_unitCircle
  have heq : EqOn γ c (Icc 0 T) := fun t ht => ite_eq_left ht
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hc.1.le⟩
  have hT : T ∈ Icc 0 T := ⟨hc.1.le, le_rfl⟩
  have hγ : IsPeriodicOrbit linearCenter γ T := by
    refine ⟨hc.1, ?_, ?_, ?_⟩
    · intro t ht
      rw [heq ht]
      exact (hc.2.1.isIntegralCurveOn _ t ht).congr_of_mem (fun _ hs => heq hs) ht
    · rw [heq hT, heq hz]
      exact hc.2.2.1
    · intro t ht0 htT he
      rw [heq ⟨ht0.le, htT.le⟩, heq hz] at he
      exact hc.2.2.2 t ht0 htT he
  have hout : T + T ∉ Icc 0 T := fun ht => (not_le_of_gt (by linarith [hc.1])) ht.2
  have hval : γ (T + T) = (0, 0) := ite_eq_right hout
  have hvalT : γ T = (1, 0) := by
    rw [heq hT, hc.2.2.1]
    simp [c]
  have he := h linearCenter γ T hγ T
  rw [hval, hvalT] at he
  exact zero_ne_one (congrArg Prod.fst he)

end P4

end Mutant

#print axioms Mutant.P1.p1_kills_G4
#print axioms Mutant.P2.p2_kills_G4
#print axioms Mutant.P2.p2_kills_G2
#print axioms Mutant.P3.p3_kills_G1
#print axioms Mutant.P4.p4_kills_G1
