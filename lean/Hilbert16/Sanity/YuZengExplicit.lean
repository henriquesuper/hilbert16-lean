/-
Copyright (c) 2026 Hilbert16 project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hilbert16 project
-/
import Hilbert16.ShiFamily

/-!
# Definition sanity theorems: the Yu–Zeng system written out

Y1: the field of the main theorem with every coefficient a literal; Y2: its degree is exactly 2.

The statements are copied verbatim from `publication/reviews/fable-sanity-statements.md`
(SHA-256 `a465ae78…6e37`), as approved; only the proofs may change. This module is outside
the closure of `four_le_hilbertNumber_two`: nothing under `Hilbert16.YuZengFinal` imports it.
-/

noncomputable section

/-- Y1 (recommended). The field of the main theorem, with every coefficient a literal. -/
theorem yuZengSystem_toFun_explicit (x y : ℝ) :
    yuZengSystem.toFun (x, y) =
      ((-1 / 50000000) * x - y - 10 * x ^ 2 + (5 + (-1 / 10)) * (x * y) + y ^ 2,
       x + x ^ 2 + (-25 + 8 * (-1 / 1000) - 9 * (-1 / 10)) * (x * y)) := by
  rw [yuZengSystem, shiFamily_toFun]
  simp only [yzδ, yzε, yzLam]
  push_cast
  refine Prod.ext ?_ ?_ <;> ring

/-- Y2 (optional). The degree is exactly two. -/
theorem yuZengSystem_degree : yuZengSystem.degree = 2 := by
  refine le_antisymm yuZengSystem_degree_le_two ?_
  refine le_trans ?_ (le_max_right _ _)
  have hmem : Finsupp.single (0 : Fin 2) 2 ∈ yuZengSystem.Q.support := by
    rw [MvPolynomial.mem_support_iff]
    simp [yuZengSystem, shiFamily, shiFamQ, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X,
      MvPolynomial.coeff_mul_X', Finsupp.single_eq_single_iff]
  have := MvPolynomial.le_totalDegree hmem
  simpa using this

end
