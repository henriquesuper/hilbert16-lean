/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.YuZengTube
import Hilbert16.Ode.YuZengBracketCerts

/-!
# Axiom audit for milestone M7 (`tube`, angular route), cycles 1–3

Every theorem below must depend only on `propext`, `Classical.choice` and `Quot.sound`.
The box-level theorems are audited in `Hilbert16.AxiomAuditTube`. The last lines audit the
complete bracket certificates of `Hilbert16.Ode.YuZengBracketCerts`.
-/

open H16Num

#print axioms Angular.exists_mem_ray_of_periodic_of_cross
#print axioms Angular.exists_mem_ray_of_isIntegralCurve_of_cross
#print axioms Angular.hhit_of_angular
#print axioms Angular.isOpen_U₀
#print axioms Angular.mem_Ioo_of_section_mem_U₀
#print axioms Angular.hhit_U₀
#print axioms Angular.tube_of_arc_subset_U₀
#print axioms W₀_yuZeng_eq_wc
#print axioms arc_subset_U₀_of_arcW
#print axioms yzC1_arcW
#print axioms yzC2_arcW
#print axioms yzC3_arcW
#print axioms yzC1_tube
#print axioms yzC2_tube
#print axioms yzC3_tube
#print axioms yzC1_bracketCert_noTube
#print axioms yzC2_bracketCert_noTube
#print axioms yzC1_bracketCert
#print axioms yzC2_bracketCert
#print axioms yzC3_divDiff
#print axioms yzC3_bracketCert_noTube
#print axioms yzC3_bracketCert
