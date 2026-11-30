/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.ShiFamily
import Hilbert16.PoincareFlaw

/-!
# The old Shi certificate, stated as a `Prop` and refuted in the active library

An earlier route, not in this release, kept the original `sorry`-ed theorem
`shi_poincare_certificate` and proved its statement false. This file gives the same refutation
inside the active library:

* `OldPoincareCertificate f σ`: the statement of `shi_poincare_certificate`, verbatim, for an
  arbitrary field `f` and section `σ` (a `Prop`, not a theorem);
* `not_oldPoincareCertificate`: it is false for **every** `f` and `σ`. It asks for
  `NearbyOrbitsHitSection` at a fixed point of a locally Lipschitz field, which
  `PoincareMap.not_nearbyOrbitsHitSection` refutes (the time-shifted cycle is a counterexample);
* `oldShiField`: Shi's system `shiFamily δ ε λ` with the parameter values given by Galias and
  Tucker (2022), who cite Shi (Sci. Sinica 1980): `δ = −10⁻¹³`, `ε = −10⁻⁵²`, `λ = −10⁻²⁰⁰`. The
  1979 Chinese edition prints smaller values;
* `OldShiPoincareCertificate := OldPoincareCertificate oldShiField.toFun (verticalSection 0)`, the
  legacy statement itself, and `not_oldShiPoincareCertificate`.
-/

open Set Function

/-- The statement of the legacy `shi_poincare_certificate`, for any field `f` and section `σ`. -/
def OldPoincareCertificate (f : ℝ × ℝ → ℝ × ℝ) (σ : ℝ → ℝ × ℝ) : Prop :=
  ∃ (Φ : PoincareMap f σ)
    (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ)
    (U₁ U₂ U₃ U₄ : Set (ℝ × ℝ)) (V₁ V₂ V₃ V₄ : Set ℝ),
    LocallyLipschitz f ∧
    a₁ < b₁ ∧ a₂ < b₂ ∧ a₃ < b₃ ∧ a₄ < b₄ ∧
    Icc a₁ b₁ ⊆ Φ.domain ∧ Icc a₂ b₂ ⊆ Φ.domain ∧
    Icc a₃ b₃ ⊆ Φ.domain ∧ Icc a₄ b₄ ⊆ Φ.domain ∧
    Disjoint (Icc a₁ b₁) (Icc a₂ b₂) ∧
    Disjoint (Icc a₁ b₁) (Icc a₃ b₃) ∧
    Disjoint (Icc a₁ b₁) (Icc a₄ b₄) ∧
    Disjoint (Icc a₂ b₂) (Icc a₃ b₃) ∧
    Disjoint (Icc a₂ b₂) (Icc a₄ b₄) ∧
    Disjoint (Icc a₃ b₃) (Icc a₄ b₄) ∧
    ContinuousOn Φ.P (Icc a₁ b₁ ∪ Icc a₂ b₂ ∪ Icc a₃ b₃ ∪ Icc a₄ b₄) ∧
    (Φ.P a₁ - a₁) * (Φ.P b₁ - b₁) < 0 ∧
    (Φ.P a₂ - a₂) * (Φ.P b₂ - b₂) < 0 ∧
    (Φ.P a₃ - a₃) * (Φ.P b₃ - b₃) < 0 ∧
    (Φ.P a₄ - a₄) * (Φ.P b₄ - b₄) < 0 ∧
    (∃ y₁ ∈ Ioo a₁ b₁, Φ.IsIsolatedFixedPoint y₁ ∧
      IsOpen U₁ ∧ range (Φ.orbit y₁) ⊆ U₁ ∧
      Φ.NearbyOrbitsHitSection y₁ U₁ V₁ ∧
      (∀ z ∈ V₁ ∩ Φ.domain, Φ.P z = z → z = y₁)) ∧
    (∃ y₂ ∈ Ioo a₂ b₂, Φ.IsIsolatedFixedPoint y₂ ∧
      IsOpen U₂ ∧ range (Φ.orbit y₂) ⊆ U₂ ∧
      Φ.NearbyOrbitsHitSection y₂ U₂ V₂ ∧
      (∀ z ∈ V₂ ∩ Φ.domain, Φ.P z = z → z = y₂)) ∧
    (∃ y₃ ∈ Ioo a₃ b₃, Φ.IsIsolatedFixedPoint y₃ ∧
      IsOpen U₃ ∧ range (Φ.orbit y₃) ⊆ U₃ ∧
      Φ.NearbyOrbitsHitSection y₃ U₃ V₃ ∧
      (∀ z ∈ V₃ ∩ Φ.domain, Φ.P z = z → z = y₃)) ∧
    (∃ y₄ ∈ Ioo a₄ b₄, Φ.IsIsolatedFixedPoint y₄ ∧
      IsOpen U₄ ∧ range (Φ.orbit y₄) ⊆ U₄ ∧
      Φ.NearbyOrbitsHitSection y₄ U₄ V₄ ∧
      (∀ z ∈ V₄ ∩ Φ.domain, Φ.P z = z → z = y₄))

/-- **The old certificate statement is false, for every field and section.** -/
theorem not_oldPoincareCertificate (f : ℝ × ℝ → ℝ × ℝ) (σ : ℝ → ℝ × ℝ) :
    ¬ OldPoincareCertificate f σ := by
  rintro ⟨Φ, a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄, U₁, U₂, U₃, U₄, V₁, V₂, V₃, V₄, hf,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨y₁, -, hiso₁, -, hUsub₁, hhit₁, -⟩, -⟩
  exact Φ.not_nearbyOrbitsHitSection hf hiso₁.1 hiso₁.2.1 hUsub₁ hhit₁

/-- Shi's system with the parameter values given by Galias and Tucker (2022), who cite Shi
(Sci. Sinica 1980): `δ = −10⁻¹³`, `ε = −10⁻⁵²`, `λ = −10⁻²⁰⁰`. The 1979 Chinese edition prints
smaller values. -/
noncomputable def oldShiField : PlanarPolyVectorField :=
  shiFamily (-((10 : ℝ) ^ 13)⁻¹) (-((10 : ℝ) ^ 52)⁻¹) (-((10 : ℝ) ^ 200)⁻¹)

/-- The legacy statement `shi_poincare_certificate`, as a `Prop` in the active library. -/
def OldShiPoincareCertificate : Prop :=
  OldPoincareCertificate oldShiField.toFun (verticalSection 0)

/-- **The legacy `shi_poincare_certificate` cannot be proved.** -/
theorem not_oldShiPoincareCertificate : ¬ OldShiPoincareCertificate :=
  not_oldPoincareCertificate _ _
