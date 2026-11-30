/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16

/-!
# Axiom audit of the final statements (milestone M8)

Every theorem below must depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

-- the final theorems, without hypotheses
#print axioms yuZeng_four_distinct_limitCycles
#print axioms yuZeng_numLimitCycles_ge_four
#print axioms four_le_hilbertNumber_two

-- the certificate and its four brackets
#print axioms yuZengCertificate'_holds
#print axioms H16Num.yzC1_bracketCert
#print axioms H16Num.yzC2_bracketCert
#print axioms H16Num.yzC3_bracketCert
#print axioms H16Num.yzC4_bracketCert

-- cycle 4, quantitative corollaries (manuscript §7.2)
#print axioms H16Num.yzC4_returnMap
#print axioms H16Num.yzC4_returnMap_rounded
#print axioms H16Num.yzC4_fixedPoint
#print axioms H16Num.c4_bracketCert_of_legs_bounds
#print axioms BracketCert.exists_limitCycle_at

-- the conditional versions

#print axioms yuZeng_four_distinct_limitCycles_of_cert
#print axioms yuZeng_numLimitCycles_ge_four_of_cert
#print axioms four_le_hilbertNumber_two_of_cert
#print axioms hilbertNumber_two_ge_four_of_yuZengCertificate'

-- the legacy Shi certificate statement is refuted in the active library
#print axioms not_oldPoincareCertificate
#print axioms not_oldShiPoincareCertificate
