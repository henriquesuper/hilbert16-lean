import Hilbert16.Robust.PerkoCertifiedWitnesses
import Hilbert16.Robust.PerkoAssembly
import Hilbert16.Ode.YuZengBracketCerts
import Hilbert16.Ode.YuZengC4Bounds

/-!
# Perko witnesses for the four certified Yu–Zeng cycles

The expanding brackets (1 and 3) yield backward witnesses, and the
contracting brackets (2 and 4) yield forward witnesses. Each divided
difference bound is used on the same return map as its bracket certificate.
-/

open Set PerkoLimitCycles PerkoAssembly

namespace PerkoYuZeng

private theorem section_fst_ne_zero {y : ℝ} (hy : y ∈ yzWindow) :
    (yuZengSystem.toFun (0, y)).1 ≠ 0 := by
  change y ∈ Ioo (0 : ℝ) 1 at hy
  change ((shiFamily yzδ yzε yzLam).toFun (0, y)).1 ≠ 0
  rw [shiFamily_on_section]
  exact mul_ne_zero hy.1.ne' (sub_ne_zero.mpr hy.2.ne)

/-- Cycle 1 has a backward limit-set witness. -/
theorem cycle1 : BracketWitness 0 (HasAlphaWitness yuZengSystem) := by
  obtain ⟨Φ, D⟩ := H16Num.yzC1_bracketCert
  have hdd := H16Num.yzC1_DDOn Φ
  obtain ⟨y, hy, γ, T, hγ, hsection, hw⟩ :=
    D.exists_perko_alpha yuZengSystem_locallyLipschitz
      (fun _ hy ↦ section_fst_ne_zero (Φ.subset hy))
      (by norm_num : (1 : ℝ) < 1000000080476381638855627 / 1000000000000000000000000)
      (fun x hx y hy hxy ↦ (hdd x hx y hy hxy).1)
  exact ⟨y, γ, T, hy, hγ, hsection, hw⟩

/-- Cycle 2 has a forward limit-set witness. -/
theorem cycle2 : BracketWitness 1 (HasOmegaWitness yuZengSystem) := by
  obtain ⟨Φ, D⟩ := H16Num.yzC2_bracketCert
  have hdd := H16Num.yzC2_DDOn Φ
  obtain ⟨y, hy, γ, T, hγ, hsection, hw⟩ :=
    D.exists_perko_omega yuZengSystem_locallyLipschitz
      (fun _ hy ↦ section_fst_ne_zero (Φ.subset hy))
      (by norm_num : (999999793226710802718147 : ℝ) / 1000000000000000000000000 < 1)
      (fun x hx y hy hxy ↦ (hdd x hx y hy hxy).2)
  exact ⟨y, γ, T, hy, hγ, hsection, hw⟩

/-- Cycle 3 has a backward limit-set witness. -/
theorem cycle3 : BracketWitness 2 (HasAlphaWitness yuZengSystem) := by
  obtain ⟨Φ, D⟩ := H16Num.yzC3_bracketCert
  have hdd := H16Num.yzC3_DDOn Φ
  obtain ⟨y, hy, γ, T, hγ, hsection, hw⟩ :=
    D.exists_perko_alpha yuZengSystem_locallyLipschitz
      (fun _ hy ↦ section_fst_ne_zero (Φ.subset hy))
      (by norm_num : (1 : ℝ) < 1001986917322415602700498 / 1000000000000000000000000)
      (fun x hx y hy hxy ↦ (hdd x hx y hy hxy).1)
  exact ⟨y, γ, T, hy, hγ, hsection, hw⟩

/-- Cycle 4 has a forward limit-set witness. -/
theorem cycle4 : BracketWitness 3 (HasOmegaWitness yuZengSystem) := by
  obtain ⟨Φ, D, -, hdd⟩ := H16Num.yzC4_returnMap_rounded
  obtain ⟨y, hy, γ, T, hγ, hsection, hw⟩ :=
    D.exists_perko_omega yuZengSystem_locallyLipschitz
      (fun _ hy ↦ section_fst_ne_zero (Φ.subset hy))
      (by norm_num : (155320804303438384668 : ℝ) / 10 ^ 24 < 1)
      (fun x hx y hy hxy ↦ (hdd x hx y hy hxy).2)
  exact ⟨y, γ, T, hy, hγ, hsection, hw⟩

end PerkoYuZeng

/-- The four certified Yu–Zeng cycles have the asserted Perko witnesses. -/
theorem yuZengFourPerkoCycles : YuZengFourPerkoCycles :=
  PerkoAssembly.yuZengFourPerkoCycles_of_brackets
    PerkoYuZeng.cycle1 PerkoYuZeng.cycle2 PerkoYuZeng.cycle3 PerkoYuZeng.cycle4

/-- The Yu–Zeng system has at least four distinct cycles in Perko's sense. -/
theorem four_le_numPerkoLimitCycles : 4 ≤ yuZengSystem.numPerkoLimitCycles :=
  PerkoAssembly.four_le_numPerkoLimitCycles_of_yuZengFourPerkoCycles yuZengFourPerkoCycles

#print axioms PerkoYuZeng.cycle1
#print axioms PerkoYuZeng.cycle2
#print axioms PerkoYuZeng.cycle3
#print axioms PerkoYuZeng.cycle4
#print axioms yuZengFourPerkoCycles
#print axioms four_le_numPerkoLimitCycles
