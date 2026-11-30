/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.ShiFamily
import Hilbert16.LocalPoincare

/-!
# The corrected computer-assisted target for the Yu–Zeng system (milestone M0)

This file replaces `YuZengCertificate` from `ShiFamily.lean`. That target is
**false**: see `not_yuZengCertificate` in `Hilbert16.PoincareFlaw`.

The section is the line `{x = 0}`, parametrized by `y` (`verticalSection 0`).
The window is `J = (0, 1)`: returns are first hits of the open segment
`{0} × (0, 1)`.

The brackets are narrow, centred on the numerically located fixed points:

| cycle | bracket               | `P − id` at the ends (Arb/Lohner) | `[P]` |
|-------|-----------------------|-----------------------------------|-------|
| 1     | [0.0034525, 0.0034545] | −9.7e-14 / +7.4e-14              | > 1   |
| 2     | [0.0058762, 0.0058782] | +2.7e-13 / −2.7e-13              | < 1   |
| 3     | [0.030561, 0.030581]   | −4.2e-8 / +4.1e-8                | > 1   |
| 4     | [0.0444261, 0.0444281] | +1.0e-6 / −9.6e-7                | ∈ (0, 1) |

These are untrusted sanity numbers from `cert/probe_m0_brackets.py`, recorded
in `cert/m0_brackets.json`. Later phases have Lean's kernel re-derive them.
-/

open Set

/-- The section window used for every bracket: `{0} × (0, 1)`. -/
def yzWindow : Set ℝ := Ioo 0 1

/-- **The corrected target.** For each of the four brackets there is a local
first-return map of the Yu–Zeng field to the window `{0} × (0, 1)`, with
bracket certificate data (`BracketCert`).

Each conjunct is a statement about one bracket. It has no global existence
requirement and no self-map requirement, and it does not assume isolation:
isolation is *proved* in `BracketCert.exists_limitCycle`. -/
def YuZengCertificate' : Prop :=
  (∃ Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (34525 / 10000000) (34545 / 10000000), BracketCert Φ) ∧
  (∃ Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (58762 / 10000000) (58782 / 10000000), BracketCert Φ) ∧
  (∃ Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (30561 / 1000000) (30581 / 1000000), BracketCert Φ) ∧
  (∃ Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (444261 / 10000000) (444281 / 10000000), BracketCert Φ)

/-- **Reduction (M0), no `sorry`.** The corrected Yu–Zeng certificate implies
`H(2) ≥ 4`. -/
theorem hilbertNumber_two_ge_four_of_yuZengCertificate' (h : YuZengCertificate') :
    4 ≤ HilbertNumber 2 := by
  obtain ⟨⟨Φ₁, D₁⟩, ⟨Φ₂, D₂⟩, ⟨Φ₃, D₃⟩, ⟨Φ₄, D₄⟩⟩ := h
  exact four_le_hilbertNumber_two_of_bracketCerts yuZengSystem_degree_le_two
    yuZengSystem_locallyLipschitz (injOn_verticalSection 0 yzWindow) D₁ D₂ D₃ D₄
    (by norm_num) (by norm_num) (by norm_num)
