/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.C4Slice.C4L1QB
import Hilbert16.Ode.C4Slice.C4L4QB
import Hilbert16.Ode.C4Slice.C4L5QB
import Hilbert16.Ode.C4Slice.C4L6QB
import Hilbert16.Ode.C4Slice.C4L7QB
import Hilbert16.Ode.C4Slice.C4L8QB
import Hilbert16.Ode.C4Slice.C4L9QB
import Hilbert16.Ode.TimeScale

/-!
# Cycle 4, legs 1 and 4–9: the generator's ball coefficients enclose the conjugated, scaled field

Leg `n` is integrated in `u = σₙ z` with the field `(yzQ.scale κₙ).conj σₙ` (`notes/c4_formats.md`
§1.2). The generator emits the coefficients as rational balls `c4L{n}QB` (`B.ofRat 128 n d`);
these lemmas prove that they enclose that field, as `c4L{2,3}QB_encl` do for legs 2–3.
-/

open Set

namespace H16Num

-- `convert` closes some coefficients by itself, so `<;>` is needed; the linters only look at one
-- case. The simp list is shared by the three signed permutations; not every entry is used by each.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false in
theorem c4L1QB_encl : QF.Encl 128 c4L1QB ((yzQ.scale (2 ^ 5)).conj σ23) := by
  unfold QF.Encl
  simp only [c4L1QB, QF.conj, QF.conjG, σ23, yzQ, QF.scale, sgnA, Bool.cond_true,
    Bool.cond_false, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (convert B.mem_ofRat 128 _ _ using 1 <;> norm_num)

set_option linter.unusedTactic false in
theorem c4L4QB_encl : QF.Encl 128 c4L4QB ((yzQ.scale 8192).conj ⟨false, true, true⟩) := by
  unfold QF.Encl
  simp only [c4L4QB, QF.conj, QF.conjG, σ23, yzQ, QF.scale, sgnA, Bool.cond_true,
    Bool.cond_false, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (convert B.mem_ofRat 128 _ _ using 1 <;> norm_num)

set_option linter.unusedTactic false in
theorem c4L5QB_encl : QF.Encl 128 c4L5QB ((yzQ.scale 8192).conj ⟨true, false, true⟩) := by
  unfold QF.Encl
  simp only [c4L5QB, QF.conj, QF.conjG, σ23, yzQ, QF.scale, sgnA, Bool.cond_true,
    Bool.cond_false, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (convert B.mem_ofRat 128 _ _ using 1 <;> norm_num)

set_option linter.unusedTactic false in
theorem c4L6QB_encl : QF.Encl 128 c4L6QB ((yzQ.scale 2048).conj ⟨true, false, true⟩) := by
  unfold QF.Encl
  simp only [c4L6QB, QF.conj, QF.conjG, σ23, yzQ, QF.scale, sgnA, Bool.cond_true,
    Bool.cond_false, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (convert B.mem_ofRat 128 _ _ using 1 <;> norm_num)

set_option linter.unusedTactic false in
theorem c4L7QB_encl : QF.Encl 128 c4L7QB ((yzQ.scale 1024).conj ⟨false, false, false⟩) := by
  unfold QF.Encl
  simp only [c4L7QB, QF.conj, QF.conjG, σ23, yzQ, QF.scale, sgnA, Bool.cond_true,
    Bool.cond_false, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (convert B.mem_ofRat 128 _ _ using 1 <;> norm_num)

set_option linter.unusedTactic false in
theorem c4L8QB_encl : QF.Encl 128 c4L8QB ((yzQ.scale 128).conj ⟨false, false, false⟩) := by
  unfold QF.Encl
  simp only [c4L8QB, QF.conj, QF.conjG, σ23, yzQ, QF.scale, sgnA, Bool.cond_true,
    Bool.cond_false, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (convert B.mem_ofRat 128 _ _ using 1 <;> norm_num)

set_option linter.unusedTactic false in
theorem c4L9QB_encl : QF.Encl 128 c4L9QB ((yzQ.scale 32).conj ⟨false, false, false⟩) := by
  unfold QF.Encl
  simp only [c4L9QB, QF.conj, QF.conjG, σ23, yzQ, QF.scale, sgnA, Bool.cond_true,
    Bool.cond_false, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (convert B.mem_ofRat 128 _ _ using 1 <;> norm_num)

end H16Num
