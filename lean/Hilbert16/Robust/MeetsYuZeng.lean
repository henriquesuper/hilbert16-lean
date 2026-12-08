import Hilbert16.Robust.MeetsAssembly
import Hilbert16.YuZengFinal

/-! # Meeting isolation for the four certified Yu–Zeng cycles -/

/-- The four certified orbits are isolated among periodic orbits meeting a neighbourhood. -/
theorem yuZengFourMeetsCycles : YuZengFourMeetsCycles :=
  MeetsAssembly.yuZengFourMeetsCycles_of_cert yuZengCertificate'_holds

/-- The Yu–Zeng system has at least four distinct meeting-isolated orbit images. -/
theorem four_le_numMeetsLimitCycles : 4 ≤ yuZengSystem.numMeetsLimitCycles :=
  MeetsAssembly.four_le_numMeetsLimitCycles_of_target yuZengFourMeetsCycles

#print axioms yuZengFourMeetsCycles
#print axioms four_le_numMeetsLimitCycles
