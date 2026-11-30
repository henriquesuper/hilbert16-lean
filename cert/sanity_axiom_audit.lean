import Hilbert16.Sanity.Definitions
import Hilbert16.Sanity.YuZengExplicit
import Hilbert16.Sanity.OneCycle

/-! `#print axioms` of the 19 sanity theorems. Run from `lean/`: `lake env lean ../cert/sanity_axiom_audit.lean`. -/

#print axioms PlanarPolyVectorField.IsPeriodicOrbit.apply_add_period
#print axioms PlanarPolyVectorField.IsPeriodicOrbit.injOn_Ico
#print axioms PlanarPolyVectorField.IsPeriodicOrbit.toFun_ne_zero
#print axioms PlanarPolyVectorField.not_isPeriodicOrbit_const
#print axioms PlanarPolyVectorField.IsPeriodicOrbit.comp_add
#print axioms PlanarPolyVectorField.IsPeriodicOrbit.range_eq_of_inter_nonempty
#print axioms PlanarPolyVectorField.IsLimitCycle.of_range_eq
#print axioms linearCenter_toFun
#print axioms linearCenter_isPeriodicOrbit_unitCircle
#print axioms linearCenter_isPeriodicOrbit_circle
#print axioms linearCenter_not_isLimitCycle
#print axioms linearCenter_numLimitCycles
#print axioms hilbertNumber_mono
#print axioms hilbertNumber_zero
#print axioms yuZengSystem_toFun_explicit
#print axioms yuZengSystem_degree
#print axioms cubicOneCycle_toFun
#print axioms cubicOneCycle_limitCycleSet
#print axioms cubicOneCycle_numLimitCycles
