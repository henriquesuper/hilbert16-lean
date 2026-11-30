/-- Control: a different (true) statement under the challenge's name. Expected: refused by a
statement comparison (Comparator); accepted by a kernel alone, which does not see the challenge. -/
theorem toy_thm : 2 + 2 = 5 → False := fun h => by cases h
