/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.C4Slice23

/-!
# Axiom audit for the cycle-4 slice (legs 2 and 3)

Every theorem below must depend only on `propext`, `Classical.choice` and `Quot.sound`.
Not imported by `Hilbert16.lean`.
-/

open H16Num

#print axioms exists_eq_mul_sub_of_hasDerivWithinAt
#print axioms windowGen
#print axioms windowGen_example
#print axioms SPerm.inv_app
#print axioms SPerm.app_inv
#print axioms QF.conj_field
#print axioms IsIntegralCurveOn.conj
#print axioms IsIntegralCurveOn.of_conj
#print axioms QF.Encl.conj
#print axioms QF.scale_field
#print axioms IsIntegralCurveOn.unscale
#print axioms QF.conj_scale
#print axioms IsIntegralCurveOn.of_conj_scale
#print axioms yzQBs_encl
#print axioms DDOn.strictMonoOn
#print axioms DDOn.mapsTo
#print axioms DDOn.comp
#print axioms DDOn.comp_of_endpoints
#print axioms legs23_example
#print axioms c4L2QB_encl
#print axioms c4L3QB_encl
#print axioms ACrossL.check_sound
#print axioms ACrossL.check_sound_E
#print axioms mem_segBoxL
#print axioms pmem_pairSegQL
#print axioms mem2_appB
#print axioms winMissB_sound
#print axioms legWinOK_sound
#print axioms aboveLevelB_sound
#print axioms firstHit_unique
#print axioms yz_leg_return_E
#print axioms LegMap.comp
#print axioms sec_not_mem_window
#print axioms winGenB_sound
#print axioms yz_leg_divDiffQ
#print axioms firstHit_bound_of_run
#print axioms legMap_of_certs
#print axioms c4L2B_winOK
#print axioms c4L3B_winOK
#print axioms c4L2D0_win
#print axioms c4L3D0_win
#print axioms c4L2D0_time
#print axioms c4L3D0_time
#print axioms c4L2_lo_bound
#print axioms c4L2_hi_bound
#print axioms c4L3_lo_bound
#print axioms c4L3_hi_bound
#print axioms c4_leg2
#print axioms c4_leg3
#print axioms c4_slice23
#print axioms c4_slice23_bounds
