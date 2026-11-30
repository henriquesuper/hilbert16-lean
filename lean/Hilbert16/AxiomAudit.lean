import Hilbert16.Basic
import Hilbert16.Poincare
import Hilbert16.IntervalArith
import Hilbert16.Enclosure
import Hilbert16.ShiFamily
import Hilbert16.Taylor
import Hilbert16.ShiTaylor
import Hilbert16.LocalPoincare
import Hilbert16.PoincareFlaw
import Hilbert16.YuZengTarget
import Hilbert16.Num.Demo
import Hilbert16.Ode.YuZengChain
import Hilbert16.Ode.YuZengCycle3
import Hilbert16.Ode.YuZengC3LPM
import Hilbert16.Ode.YuZengCycle12
import Hilbert16.Ode.YuZengCycle12LPM
import Hilbert16.Ode.DividedDiff
import Hilbert16.Ode.PairBasic
import Hilbert16.Ode.PairStep
import Hilbert16.Ode.PairChain
import Hilbert16.Ode.PairSeg

-- Basic layer (no sorry)
#print axioms PlanarPolyVectorField.four_le_numLimitCycles
#print axioms PlanarPolyVectorField.le_HilbertNumber

-- Poincaré layer (no sorry)
#print axioms IsFirstReturnTime.unique
#print axioms IsIntegralCurve.eq_of_locallyLipschitz
#print axioms linearIndependent_of_wedge_ne_zero
#print axioms PlanarPolyVectorField.isPeriodicOrbit_of_poincare_fixedPoint
#print axioms PoincareMap.fixedPoint_of_isPeriodicOrbit
#print axioms PlanarPolyVectorField.isLimitCycle_of_isolated_fixedPoint
#print axioms PoincareMap.exists_fixedPoint_of_sign_change
#print axioms PlanarPolyVectorField.exists_periodicOrbit_of_sign_change
#print axioms PoincareMap.sectionSet_inter_orbit_eq
#print axioms PoincareMap.distinct_orbits_of_distinct_fixedPoints
#print axioms PoincareMap.four_sign_changes_four_periodicOrbits
#print axioms PoincareMap.continuousOn_P_of_vertical

-- Certificate infrastructure (no sorry)
#print axioms QI.mem_add
#print axioms QI.mem_sub
#print axioms QI.mem_mul
#print axioms IsIntegralCurve.coord_bounds_of_inBox
#print axioms IsIntegralCurve.euler_enclosure
#print axioms shiFamily_degree_le_two
#print axioms shiFamily_locallyLipschitz
#print axioms shiFamily_section_transverse
#print axioms shiFamily_box_bounds
#print axioms yuZengSystem_degree_le_two
#print axioms yuZengSystem_locallyLipschitz
#print axioms yuZeng_leaves_section_341
#print axioms SignChangeCycleData.exists_limitCycle
#print axioms four_le_hilbertNumber_two_of_signChangeData
#print axioms hilbertNumber_two_ge_four_of_yuZengCertificate
#print axioms yuZeng_box_341

-- Taylor step layer (no sorry)
#print axioms chainPoly_hasDerivAt
#print axioms le_of_hasDerivAt_le
#print axioms taylor_chain_bounds
#print axioms shiFamily_hasDerivAt_field_fst
#print axioms shiFamily_taylor2_fst
#print axioms shiD2x_mem
#print axioms yuZeng_taylor2_step_341

-- M0: flaw in the old route (no sorry)
#print axioms PoincareMap.not_nearbyOrbitsHitSection
#print axioms SignChangeCycleData.false
#print axioms not_yuZengCertificate

-- M0: local Poincaré maps, isolation proved, corrected target (no sorry)
#print axioms exists_periodic_extension
#print axioms IsIntegralCurveOn.eqOn_Icc_of_locallyLipschitz
#print axioms iterate_fixed_of_strictMonoOn
#print axioms LocalPoincareMap.exists_cycle
#print axioms LocalPoincareMap.arc_inter_window
#print axioms LocalPoincareMap.fixedPoint_of_periodic_in_tube
#print axioms LocalPoincareMap.isolation
#print axioms BracketCert.strictMonoOn
#print axioms BracketCert.continuousOn
#print axioms BracketCert.unique
#print axioms BracketCert.exists_fixedPoint
#print axioms BracketCert.exists_limitCycle
#print axioms four_le_hilbertNumber_two_of_bracketCerts
#print axioms hilbertNumber_two_ge_four_of_yuZengCertificate'

-- M1: certified number library (reference FI, fast balls, reflection checkers, demos)
#print axioms H16Num.FI.mem_add
#print axioms H16Num.FI.mem_neg
#print axioms H16Num.FI.mem_sub
#print axioms H16Num.FI.mem_mul
#print axioms H16Num.FI.mem_mulInt
#print axioms H16Num.FI.mem_divNat
#print axioms H16Num.FI.mem_ofInt
#print axioms H16Num.FI.mem_ofRat
#print axioms H16Num.FI.mem_ofRatBox
#print axioms H16Num.FI.mem_npow
#print axioms H16Num.FI.mem_hull_left
#print axioms H16Num.FI.mem_of_subsetB
#print axioms H16Num.FI.neg_of_negB
#print axioms H16Num.FI.pos_of_posB
#print axioms H16Num.FI.le_of_leB
#print axioms H16Num.FI.ge_of_geB
#print axioms H16Num.FI.le_of_leRatB
#print axioms H16Num.FI.ge_of_geRatB
#print axioms H16Num.IExpr.evalI_sound
#print axioms H16Num.IExpr.checkNeg_sound
#print axioms H16Num.IExpr.checkPos_sound
#print axioms H16Num.IExpr.checkLe_sound
#print axioms H16Num.IExpr.checkGe_sound
#print axioms H16Num.IExpr.checkIn_sound
#print axioms H16Num.IExpr.checkLeRat_sound
#print axioms H16Num.IExpr.checkGeRat_sound
#print axioms H16Num.IExpr.checkAll_mem
#print axioms H16Num.IExpr.evalR_horner
#print axioms H16Num.B.mem_add
#print axioms H16Num.B.mem_neg
#print axioms H16Num.B.mem_sub
#print axioms H16Num.B.mem_mul
#print axioms H16Num.B.mem_divNat
#print axioms H16Num.B.mem_ofInt
#print axioms H16Num.B.mem_ofRat
#print axioms H16Num.B.mem_npow
#print axioms H16Num.B.mem_ofFI
#print axioms H16Num.B.mem_toFI
#print axioms H16Num.B.pos_of_posB
#print axioms H16Num.B.neg_of_negB
#print axioms H16Num.B.le_of_leRatB
#print axioms H16Num.B.ge_of_geRatB
#print axioms H16Num.IExpr.evalB_sound
#print axioms H16Num.IExpr.inBoxesB_ofFI
#print axioms H16Num.IExpr.checkNegB_sound
#print axioms H16Num.IExpr.checkPosB_sound
#print axioms H16Num.IExpr.checkLeRatB_sound
#print axioms H16Num.IExpr.checkGeRatB_sound
#print axioms H16Num.yuZeng_fx_neg_on_box341
#print axioms H16Num.yuZeng_field_bounds_box341
#print axioms H16Num.expPoly16_bounds
#print axioms H16Num.yuZeng_field_bounds_box341_ball
#print axioms H16Num.expPoly16_bounds_ball

-- M2: jets, Taylor step with remainder, a-priori enclosure, chains, Yu–Zeng cycle-3 chain
#print axioms H16Num.Ar.jets_prefix
#print axioms H16Num.rx_succ
#print axioms H16Num.ry_succ
#print axioms H16Num.rx_one
#print axioms H16Num.ry_one
#print axioms H16Num.horner_jets
#print axioms H16Num.jets_rel
#print axioms H16Num.horner_rel
#print axioms H16Num.cprod_deriv_identity
#print axioms H16Num.seq_hasDerivWithinAt
#print axioms H16Num.jet_hasDerivWithinAt
#print axioms H16Num.taylor_chain_bounds_Icc
#print axioms H16Num.taylor_step_real
#print axioms H16Num.exists_sol_closedBall
#print axioms H16Num.mem_of_inclB
#print axioms H16Num.StepCert.check_sound
#print axioms H16Num.IsIntegralCurveOn.shift
#print axioms H16Num.IsIntegralCurveOn.glue
#print axioms H16Num.checkChain_append
#print axioms H16Num.checkChain_sound
#print axioms H16Num.yzQB_encl
#print axioms H16Num.yzQ_field
#print axioms H16Num.yuZeng_chain_sound
#print axioms H16Num.chainTime_uniform
#print axioms H16Num.mem2_start
#print axioms H16Num.yzCycle3_check
#print axioms H16Num.yzCycle3_sound

-- M3: fast jets, crossing, avoidance, certified returns (no sorry)
#print axioms H16Num.Ar.convF_eq
#print axioms H16Num.Ar.jetsF_eq
#print axioms H16Num.jets_relF
#print axioms H16Num.StepCert.mem_outAt
#print axioms H16Num.x_strictAntiOn
#print axioms H16Num.x_strictMonoOn
#print axioms H16Num.StepCert.avoid_sound
#print axioms H16Num.checkChainA_avoid
#print axioms H16Num.CrossData.check_sound
#print axioms H16Num.return_sound
#print axioms H16Num.LocalPoincareMap.eq_of_return
#print axioms H16Num.chainTime_sameDen
#print axioms H16Num.yz_return_of_cert
#print axioms H16Num.yzC3L_check
#print axioms H16Num.yzC3L_crossChk
#print axioms H16Num.yzC3L_return
#print axioms H16Num.yzC3L_endpoint
#print axioms H16Num.yzC3R_check
#print axioms H16Num.yzC3R_crossChk
#print axioms H16Num.yzC3R_return
#print axioms H16Num.yzC3R_endpoint
#print axioms H16Num.yzC3_sign
#print axioms H16Num.yzC3_displacements
#print axioms H16Num.yzC3_τ_endpoints

-- M4: affine forms, whole-bracket returns, cycle-3 local Poincaré map, cycles 1–2 endpoints
#print axioms H16Num.Ar.jets_relG
#print axioms H16Num.Ar.horner_relG
#print axioms H16Num.affAr_sound
#print axioms H16Num.AF.mem_hull
#print axioms H16Num.StepCert.apriori_sound
#print axioms H16Num.StepCert.avoid_of
#print axioms H16Num.AStep.mem_outAt
#print axioms H16Num.AStep.check_sound
#print axioms H16Num.checkChainAff_sound
#print axioms H16Num.ACross.check_sound
#print axioms H16Num.mem_segBox
#print axioms H16Num.yz_seg_return
#print axioms H16Num.exists_localPoincareMap_of_returns
#print axioms H16Num.τ_lb_of_returns
#print axioms H16Num.yuZengC3B0_box
#print axioms H16Num.yuZengC3B1_box
#print axioms H16Num.yuZengC3B2_box
#print axioms H16Num.yuZengC3B3_box
#print axioms H16Num.yuZengC3B4_box
#print axioms H16Num.yuZengC3B5_box
#print axioms H16Num.yuZengC3B6_box
#print axioms H16Num.yuZengC3B7_box
#print axioms H16Num.yuZengC3_returns
#print axioms H16Num.yzC3_localPoincareMap
#print axioms H16Num.yzC3_τ_lb
#print axioms H16Num.yzC3_partialBracketCert
#print axioms H16Num.yzC1L_return
#print axioms H16Num.yzC1R_return
#print axioms H16Num.yzC2L_return
#print axioms H16Num.yzC2R_return
#print axioms H16Num.yzC1_sign
#print axioms H16Num.yzC2_sign
#print axioms H16Num.yzC12_displacements

-- M5: cycles 1, 2 whole brackets; divided-difference foundations
#print axioms H16Num.yuZengC1B0_check
#print axioms H16Num.yuZengC1B0_crossChk
#print axioms H16Num.yuZengC1B0_box
#print axioms H16Num.yuZengC1_returns
#print axioms H16Num.yuZengC2B0_check
#print axioms H16Num.yuZengC2B0_crossChk
#print axioms H16Num.yuZengC2B0_box
#print axioms H16Num.yuZengC2_returns
#print axioms H16Num.yzC1_localPoincareMap
#print axioms H16Num.yzC2_localPoincareMap
#print axioms H16Num.yzC1_τ_lb
#print axioms H16Num.yzC2_τ_lb
#print axioms H16Num.yzC1_partialBracketCert
#print axioms H16Num.yzC2_partialBracketCert
#print axioms H16Num.Ar.jets_rel2
#print axioms H16Num.Ar.horner_rel2
#print axioms H16Num.pairAr_jx
#print axioms H16Num.kAr_sound
#print axioms H16Num.kAr_jx
#print axioms H16Num.QF.field_divDiff
#print axioms H16Num.hasDerivAt_divDiff
#print axioms H16Num.DDOn.glue
#print axioms H16Num.DDOn.of_cuts
-- M5 round 2: pair steps, pair chains, divided-difference window, segment theorem
#print axioms H16Num.barrier_norm
#print axioms H16Num.taylor_seq_real
#print axioms H16Num.window_divDiff
#print axioms H16Num.PStep.sound
#print axioms H16Num.PStep.check_sound
#print axioms H16Num.checkChainP_sound
#print axioms H16Num.PCross.sound
#print axioms H16Num.yz_seg_return2
#print axioms H16Num.DDOn.mono
#print axioms H16Num.yz_seg_divDiff
