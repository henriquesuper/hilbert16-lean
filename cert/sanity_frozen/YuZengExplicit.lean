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
       x + x ^ 2 + (-25 + 8 * (-1 / 1000) - 9 * (-1 / 10)) * (x * y)) := sorry

/-- Y2 (optional). The degree is exactly two. -/
theorem yuZengSystem_degree : yuZengSystem.degree = 2 := sorry

end
