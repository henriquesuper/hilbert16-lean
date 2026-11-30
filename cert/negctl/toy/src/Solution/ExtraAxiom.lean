/-- A non-standard axiom. -/
axiom toy_ax : 2 + 2 = 4

/-- Control: the challenge's statement, proved from `toy_ax`. Expected: refused (axiom). -/
theorem toy_thm : 2 + 2 = 4 := toy_ax
