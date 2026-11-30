/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.YuZengMain
import Hilbert16.Ode.YuZengBracketCerts
import Hilbert16.Ode.YuZengC4

/-!
# The final theorems (milestone M8)

The four bracket certificates (cycles 1–3: `Ode/YuZengBracketCerts.lean`; cycle 4:
`Ode/YuZengC4.lean`) prove `YuZengCertificate'`. Applied to the three statements of
`YuZengMain`, they give, without hypotheses:

1. `yuZeng_four_distinct_limitCycles`: the Yu–Zeng field has four limit cycles with pairwise
   distinct images;
2. `yuZeng_numLimitCycles_ge_four`: `4 ≤ yuZengSystem.numLimitCycles`;
3. `four_le_hilbertNumber_two`: `4 ≤ HilbertNumber 2`.
-/

open Set

/-- **The corrected Yu–Zeng certificate holds.** -/
theorem yuZengCertificate'_holds : YuZengCertificate' :=
  ⟨H16Num.yzC1_bracketCert, H16Num.yzC2_bracketCert, H16Num.yzC3_bracketCert,
    H16Num.yzC4_bracketCert⟩

/-- **Level 1.** The Yu–Zeng field has four limit cycles with pairwise distinct images. -/
theorem yuZeng_four_distinct_limitCycles :
    ∃ γ : Fin 4 → ℝ → ℝ × ℝ, ∃ T : Fin 4 → ℝ,
      (∀ i, yuZengSystem.IsLimitCycle (γ i) (T i)) ∧
      Pairwise (fun i j => range (γ i) ≠ range (γ j)) :=
  yuZeng_four_distinct_limitCycles_of_cert yuZengCertificate'_holds

/-- **Level 2.** The Yu–Zeng field has at least four limit cycles. -/
theorem yuZeng_numLimitCycles_ge_four : 4 ≤ yuZengSystem.numLimitCycles :=
  yuZeng_numLimitCycles_ge_four_of_cert yuZengCertificate'_holds

/-- **Level 3.** `H(2) ≥ 4`. -/
theorem four_le_hilbertNumber_two : 4 ≤ HilbertNumber 2 :=
  four_le_hilbertNumber_two_of_cert yuZengCertificate'_holds
