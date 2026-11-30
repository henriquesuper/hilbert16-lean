/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.C4Slice.C4L2QB
import Hilbert16.Ode.C4Slice.C4L3QB
import Hilbert16.Ode.TimeScale

/-!
# Cycle 4, legs 2 and 3: the generator's ball coefficients enclose the conjugated, scaled field

Legs 2 and 3 are integrated in `u = (−y, x)` (`σ23`) with the field `κ⁻¹ • F`, `κ = 256` (leg 2)
and `κ = 2048` (leg 3). The generator emits the coefficients as literal rational balls
`c4L{2,3}QB` (`B.ofRat 128 n d`). These lemmas prove that they enclose
`(yzQ.scale κ).conj σ23`, so every checker run with `c4L{n}QB` is about the real Yu–Zeng field.
-/

open Set

namespace H16Num

-- `convert` closes some coefficients by itself and leaves one goal for the others, so `<;>` is
-- needed; the unused-tactic linter only looks at one case.
set_option linter.unusedTactic false in
theorem c4L2QB_encl : QF.Encl 128 c4L2QB ((yzQ.scale 256).conj σ23) := by
  unfold QF.Encl
  simp only [c4L2QB, QF.conj, QF.conjG, σ23, yzQ, QF.scale, sgnA, Bool.cond_true,
    Bool.cond_false, Bool.xor_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (convert B.mem_ofRat 128 _ _ using 1 <;> norm_num)

set_option linter.unusedTactic false in
theorem c4L3QB_encl : QF.Encl 128 c4L3QB ((yzQ.scale 2048).conj σ23) := by
  unfold QF.Encl
  simp only [c4L3QB, QF.conj, QF.conjG, σ23, yzQ, QF.scale, sgnA, Bool.cond_true,
    Bool.cond_false, Bool.xor_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (convert B.mem_ofRat 128 _ _ using 1 <;> norm_num)

end H16Num
