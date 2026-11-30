/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.YuZengTube
import Hilbert16.Ode.YuZengC1DDivDiff
import Hilbert16.Ode.YuZengC2DDivDiff
import Hilbert16.Ode.YuZengC3DDivDiff

/-!
# Complete bracket certificates for cycles 1, 2 and 3

`yzC{k}_bracketCert_noTube` (M5: `lt`, `sign`, `divDiff`, `τ_lb`) together with `yzC{k}_tube`
(M7, angular route) give a full `BracketCert` for one genuine local Poincaré map of the Yu–Zeng
field on each bracket. (Cycle 3's `divDiff` comes from the order-2 segment certificates of
a private branch, glued in `Hilbert16.Ode.YuZengC3DDivDiff`.)
-/

open Set

namespace H16Num

/-- **Cycle 1: a complete bracket certificate.** -/
theorem yzC1_bracketCert :
    ∃ Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (34525 / 10000000) (34545 / 10000000), BracketCert Φ := by
  obtain ⟨Φ, hlt, hs, hdd, hτ⟩ := yzC1_bracketCert_noTube
  exact ⟨Φ, ⟨hlt, hs, hdd, hτ, yzC1_tube Φ⟩⟩

/-- **Cycle 2: a complete bracket certificate.** -/
theorem yzC2_bracketCert :
    ∃ Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (58762 / 10000000) (58782 / 10000000), BracketCert Φ := by
  obtain ⟨Φ, hlt, hs, hdd, hτ⟩ := yzC2_bracketCert_noTube
  exact ⟨Φ, ⟨hlt, hs, hdd, hτ, yzC2_tube Φ⟩⟩

/-- **Cycle 3: a complete bracket certificate.** -/
theorem yzC3_bracketCert :
    ∃ Φ : LocalPoincareMap yuZengSystem.toFun (verticalSection 0) yzWindow
      (30561 / 1000000) (30581 / 1000000), BracketCert Φ := by
  obtain ⟨Φ, hlt, hs, hdd, hτ⟩ := yzC3_bracketCert_noTube
  exact ⟨Φ, ⟨hlt, hs, hdd, hτ, yzC3_tube Φ⟩⟩

end H16Num
