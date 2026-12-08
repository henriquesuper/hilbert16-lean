import Hilbert16Robust

/-! `#print axioms` of the 26 v1.1.0 theorems listed in `cert/robust_names.txt`, in its order.
Run from `lean/`: `lake env lean ../cert/robust_axiom_audit.lean`. -/

#print axioms yuZengFourPerkoCycles
#print axioms four_le_numPerkoLimitCycles
#print axioms yuZengFourMeetsCycles
#print axioms four_le_numMeetsLimitCycles
#print axioms OpenAIDefinitionEquivalence.isPeriodicOrbitOAI_iff
#print axioms OpenAIDefinitionEquivalence.limitCycleSet_eq
#print axioms OpenAIDefinitionEquivalence.numLimitCycles_eq
#print axioms PrimitivePeriodEquivalence.image_iff_periodic_nonconstant
#print axioms MeetsImpliesContains.isLimitCycle_of_meets
#print axioms SamePeriodMutation.unit_not_limit_cycle
#print axioms SamePeriodMutation.unit_mutant_limit_cycle
#print axioms SamePeriodMutation.numLimitCycles_eq_zero
#print axioms Hilbert16MutationControls.Drain.sink_numLimitCycles_eq_zero
#print axioms Hilbert16MutationControls.Drain.sink_mutant_limitCycleSet_eq_singleton
#print axioms Hilbert16MutationControls.Drain.sink_mutant_numLimitCycles_eq_one
#print axioms AttractingCircleControl.attracting_orbit_is_limit_cycle
#print axioms AttractingCircleControl.time_shifted_orbits_count_once
#print axioms Mutant.P1.p1_kills_G4
#print axioms Mutant.P2.p2_kills_G4
#print axioms Mutant.P2.p2_kills_G2
#print axioms Mutant.P3.p3_kills_G1
#print axioms Mutant.P4.p4_kills_G1
#print axioms Mutant.L1.l1_kills_linearCenter_numLimitCycles
#print axioms Mutant.L2.l2_kills_linearCenter_numLimitCycles
#print axioms Mutant.L3.l3_kills_linearCenter_numLimitCycles
#print axioms Mutant.C1.c1_kills_cubicOneCycle_numLimitCycles
