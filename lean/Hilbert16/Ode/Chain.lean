/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.Step

/-!
# Chains of certified steps (milestone M2)

A chain is an initial box `X₀` and a list of steps. Step `k` starts from the output box of
step `k − 1`. `checkChain` is the conjunction of the step checks. `checkChain_sound`: for every
initial point in `X₀`
* a solution exists on `[0, T]`, where `T` is the sum of the step sizes (solutions glued), and
* every solution on `[0, T]` starting in `X₀` stays in the union of the a-priori boxes and
  ends in the last output box.
-/

open Set

namespace H16Num

/-- A step without its input box (the input is the previous output). -/
structure StepData where
  N : ℕ
  hn : ℕ
  hd : ℕ
  A : ℕ
  E : B × B
  X₁ : B × B
  deriving Repr

def StepData.cert (X₀ : B × B) (s : StepData) : StepCert := ⟨s.N, s.hn, s.hd, s.A, X₀, s.E, s.X₁⟩

noncomputable def StepData.h (s : StepData) : ℝ := (s.hn : ℝ) / s.hd

def checkChain (p : ℕ) (QB : QF B) : B × B → List StepData → Bool
  | _, [] => true
  | X₀, s :: ss => (s.cert X₀).check p QB && checkChain p QB s.X₁ ss

def chainLast : B × B → List StepData → B × B
  | X, [] => X
  | _, s :: ss => chainLast s.X₁ ss

noncomputable def chainTime : List StepData → ℝ
  | [] => 0
  | s :: ss => s.h + chainTime ss

lemma checkChain_append (p : ℕ) (QB : QF B) :
    ∀ (X : B × B) (ss₁ ss₂ : List StepData),
      checkChain p QB X (ss₁ ++ ss₂) = (checkChain p QB X ss₁ && checkChain p QB (chainLast X ss₁) ss₂)
  | X, [], ss₂ => by simp [checkChain, chainLast]
  | X, s :: ss₁, ss₂ => by
    simp only [List.cons_append, checkChain, chainLast, checkChain_append p QB s.X₁ ss₁ ss₂,
      Bool.and_assoc]

lemma chainLast_append : ∀ (X : B × B) (ss₁ ss₂ : List StepData),
    chainLast X (ss₁ ++ ss₂) = chainLast (chainLast X ss₁) ss₂
  | _, [], _ => rfl
  | _, s :: ss₁, ss₂ => chainLast_append s.X₁ ss₁ ss₂

/-- Combining independently checked chunks. -/
lemma checkChain_append_of {p : ℕ} {QB : QF B} {X Y : B × B} {ss₁ ss₂ : List StepData}
    (h₁ : checkChain p QB X ss₁ = true) (hl : chainLast X ss₁ = Y)
    (h₂ : checkChain p QB Y ss₂ = true) : checkChain p QB X (ss₁ ++ ss₂) = true := by
  rw [checkChain_append, h₁, hl, h₂]; rfl

lemma chainLast_append_of {X Y : B × B} {ss₁ ss₂ : List StepData} (hl : chainLast X ss₁ = Y) :
    chainLast X (ss₁ ++ ss₂) = chainLast Y ss₂ := by
  rw [chainLast_append, hl]

lemma chainTime_nonneg : ∀ ss : List StepData, 0 ≤ chainTime ss
  | [] => le_rfl
  | s :: ss => add_nonneg (by unfold StepData.h; positivity) (chainTime_nonneg ss)

/-- Time shift for an autonomous field. -/
lemma IsIntegralCurveOn.shift {f : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {h T : ℝ} (hh : 0 ≤ h)
    (hγ : IsIntegralCurveOn γ (aut f) (Icc 0 (h + T))) :
    IsIntegralCurveOn (fun t => γ (h + t)) (aut f) (Icc 0 T) := by
  intro t ht
  have hmap : MapsTo (fun t => h + t) (Icc 0 T) (Icc 0 (h + T)) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have := (hγ (h + t) (hmap ht)).scomp t ((hasDerivAt_id t).const_add h).hasDerivWithinAt hmap
  simpa [Function.comp_def, aut] using this

/-- Gluing two solutions end to start. -/
lemma IsIntegralCurveOn.glue {f : ℝ × ℝ → ℝ × ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ} {a T : ℝ} (ha : 0 ≤ a)
    (hT : 0 ≤ T) (h₁ : IsIntegralCurveOn γ₁ (aut f) (Icc 0 a))
    (h₂ : IsIntegralCurveOn γ₂ (aut f) (Icc 0 T)) (hm : γ₂ 0 = γ₁ a) :
    IsIntegralCurveOn (fun t => if t ≤ a then γ₁ t else γ₂ (t - a)) (aut f) (Icc 0 (a + T)) := by
  have d₂ : IsIntegralCurveOn (fun t => γ₂ (t - a)) (aut f) (Icc a (a + T)) := by
    intro t ht
    have hst : MapsTo (fun s : ℝ => s - a) (Icc a (a + T)) (Icc 0 T) :=
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hh : HasDerivWithinAt (fun s : ℝ => s - a) 1 (Icc a (a + T)) t :=
      ((hasDerivAt_id t).sub_const a).hasDerivWithinAt
    have hg : HasDerivWithinAt γ₂ (f (γ₂ (t - a))) (Icc 0 T) (t - a) := h₂ (t - a) (hst ht)
    have := HasDerivWithinAt.scomp (h := fun s : ℝ => s - a) (t' := Icc 0 T) t hg hh hst
    rw [one_smul] at this
    exact this
  have e₁ : EqOn (fun t => if t ≤ a then γ₁ t else γ₂ (t - a)) γ₁ (Icc 0 a) :=
    fun t ht => by simp [ht.2]
  have e₂ : EqOn (fun t => if t ≤ a then γ₁ t else γ₂ (t - a)) (fun t => γ₂ (t - a))
      (Icc a (a + T)) := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with heq | hlt
    · subst heq; simp [hm]
    · simp [not_le.mpr hlt]
  intro t ht
  have hu : Icc 0 (a + T) = Icc 0 a ∪ Icc a (a + T) :=
    (Icc_union_Icc_eq_Icc ha (by linarith)).symm
  rw [hu]
  refine HasDerivWithinAt.union ?_ ?_
  · by_cases ht1 : t ∈ Icc 0 a
    · have := (h₁ t ht1).congr_of_mem (fun s hs => e₁ hs) ht1
      simpa [aut, e₁ ht1] using this
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [closure_Icc])
  · by_cases ht2 : t ∈ Icc a (a + T)
    · have := (d₂ t ht2).congr_of_mem (fun s hs => e₂ hs) ht2
      simpa [aut, e₂ ht2] using this
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [closure_Icc])

/-- The point lies in one of the a-priori boxes of the chain. -/
def InChainE (p : ℕ) (ss : List StepData) (q : ℝ × ℝ) : Prop := ∃ s ∈ ss, Mem2 p s.E q

/-- **Soundness of a chain of certified steps.** -/
theorem checkChain_sound {p : ℕ} {QB : QF B} {Q : QF ℝ} (hQ : QF.Encl p QB Q) :
    ∀ (ss : List StepData) (X₀ : B × B), checkChain p QB X₀ ss = true →
    (∀ q, Mem2 p X₀ q → ∃ γ : ℝ → ℝ × ℝ, γ 0 = q ∧
        IsIntegralCurveOn γ (aut Q.field) (Icc 0 (chainTime ss))) ∧
    (∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (aut Q.field) (Icc 0 (chainTime ss)) →
        Mem2 p X₀ (γ 0) →
        (ss ≠ [] → ∀ t ∈ Icc 0 (chainTime ss), InChainE p ss (γ t)) ∧
        Mem2 p (chainLast X₀ ss) (γ (chainTime ss)))
  | [], X₀, _ => by
    refine ⟨fun q hq => ⟨fun _ => q, rfl, fun t ht => ?_⟩, fun γ _ h0 => ⟨fun h => absurd rfl h, ?_⟩⟩
    · have ht0 : Icc (0 : ℝ) (chainTime []) = {0} := by simp [chainTime]
      rw [ht0] at ht ⊢
      obtain rfl : t = 0 := ht
      refine HasFDerivWithinAt.of_not_accPt ?_
      rw [accPt_iff_clusterPt, Filter.inf_principal]
      simp [ClusterPt]
    · simpa [chainTime, chainLast] using h0
  | s :: ss, X₀, hc => by
    simp only [checkChain, Bool.and_eq_true] at hc
    obtain ⟨hstep, hrest⟩ := hc
    obtain ⟨ex₁, all₁⟩ := StepCert.check_sound hQ hstep
    obtain ⟨exR, allR⟩ := checkChain_sound hQ ss s.X₁ hrest
    have hh : 0 ≤ s.h := by unfold StepData.h; positivity
    have hT := chainTime_nonneg ss
    have hcs : (s.cert X₀).h = s.h := rfl
    rw [hcs] at ex₁ all₁
    constructor
    · intro q hq
      obtain ⟨γ₁, h0₁, hγ₁⟩ := ex₁ q hq
      have hend := (all₁ γ₁ hγ₁ (by rw [h0₁]; exact hq)).2
      obtain ⟨γ₂, h0₂, hγ₂⟩ := exR (γ₁ s.h) (hend : Mem2 p s.X₁ (γ₁ s.h))
      refine ⟨_, ?_, IsIntegralCurveOn.glue hh hT hγ₁ hγ₂ h0₂⟩
      simp [hh, h0₁]
    · intro γ hγ h0
      have hγ₁ : IsIntegralCurveOn γ (aut Q.field) (Icc 0 s.h) :=
        hγ.mono (Icc_subset_Icc le_rfl (by simp [chainTime]; linarith))
      obtain ⟨inE, hend⟩ := all₁ γ hγ₁ h0
      have hγ₂ := IsIntegralCurveOn.shift hh hγ
      obtain ⟨inR, hlast⟩ := allR _ hγ₂ (by simpa using (show Mem2 p s.X₁ (γ s.h) from hend))
      refine ⟨fun _ t ht => ?_, by simpa [chainLast, chainTime] using hlast⟩
      by_cases hts : t ≤ s.h
      · exact ⟨s, List.mem_cons_self .., inE t ⟨ht.1, hts⟩⟩
      · have hne : ss ≠ [] := by
          rintro rfl; simp [chainTime] at ht; exact hts ht.2
        obtain ⟨s', hs', hm⟩ := inR hne (t - s.h)
          ⟨by linarith [not_le.mp hts], by simp [chainTime] at ht; linarith [ht.2]⟩
        exact ⟨s', List.mem_cons_of_mem _ hs', by simpa using hm⟩

end H16Num
