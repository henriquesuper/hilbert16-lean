/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.YuZengC1Tube
import Hilbert16.Ode.YuZengC2Tube
import Hilbert16.Ode.YuZengC3Tube

/-!
# Axiom audit for the M7 tube certificates (arc ⊆ U)

Every theorem below must depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

open H16Num

#print axioms fieldB_sound
#print axioms wcB_sound
#print axioms B.mem_halves
#print axioms wSignRec_sound
#print axioms x0okB_sound
#print axioms tubeOK_sound
#print axioms checkChainAff_sound_E
#print axioms ACross.check_sound_E
#print axioms yz_seg_return_E
#print axioms orbit_mem_tubeBoxes
#print axioms arc_W0_of_boxes
#print axioms arc_W1_of_boxes
#print axioms arc_W0_of_tubeOK
#print axioms arc_W1_of_tubeOK
#print axioms yuZengC1B0_tubeOK
#print axioms yuZengC2B0_tubeOK
#print axioms yuZengC3B0_tubeOK
#print axioms yuZengC3B1_tubeOK
#print axioms yuZengC3B2_tubeOK
#print axioms yuZengC3B3_tubeOK
#print axioms yuZengC3B4_tubeOK
#print axioms yuZengC3B5_tubeOK
#print axioms yuZengC3B6_tubeOK
#print axioms yuZengC3B7_tubeOK
#print axioms yuZengC3B0_arcMem
#print axioms yuZengC3B1_arcMem
#print axioms yuZengC3B2_arcMem
#print axioms yuZengC3B3_arcMem
#print axioms yuZengC3B4_arcMem
#print axioms yuZengC3B5_arcMem
#print axioms yuZengC3B6_arcMem
#print axioms yuZengC3B7_arcMem
#print axioms yuZengC1B0_arcMem
#print axioms yuZengC2B0_arcMem
#print axioms yzC1_arcW
#print axioms yzC2_arcW
#print axioms yzC3_arcW
