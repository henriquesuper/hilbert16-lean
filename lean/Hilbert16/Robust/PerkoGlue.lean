import Hilbert16.Basic
import Mathlib.Tactic.Linarith

/-!
# Gluing autonomous solution arcs on a half-line

A uniform positive bound on the arc lengths prevents the joins from
accumulating at a finite time.
-/

namespace PerkoGlue
open Filter Set
open scoped Topology

/-- Cumulative elapsed time at the start of each arc. -/
def arcTime (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => arcTime d n + d n

lemma arcTime_tendsto_atTop {d : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hd : ∀ n, δ ≤ d n) : Tendsto (arcTime d) atTop atTop := by
  have hb (n : ℕ) : δ * (n : ℝ) ≤ arcTime d n := by
    induction n with
    | zero => simp [arcTime]
    | succ n ih =>
      simp only [Nat.cast_succ, arcTime]
      linarith [hd n]
  have ht : Tendsto (fun n : ℕ => δ * (n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hδ
  exact tendsto_atTop.2 (fun b => ((tendsto_atTop.1 ht) b).mono
    (fun n hn => hn.trans (hb n)))

private theorem translated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {s T : Set ℝ} {t b : ℝ}
    (hf : HasDerivWithinAt f v T (t - b))
    (hm : MapsTo (fun u : ℝ => u - b) s T) :
    HasDerivWithinAt (fun u : ℝ => f (u - b)) v s t := by
  have harg : HasDerivWithinAt (fun u : ℝ => u - b) 1 s t :=
    ((hasDerivAt_id t).sub_const b).hasDerivWithinAt
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, Function.comp_def] using
    (hf.hasFDerivWithinAt.comp_hasDerivWithinAt t harg hm)

/-- Glue matching arcs into a forward integral curve, retaining every arc verbatim. -/
theorem exists_glued_forward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {a : ℕ → ℝ → E} {d : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hd : ∀ n, δ ≤ d n)
    (ha : ∀ n, IsIntegralCurveOn (a n) (fun _ => v) (Icc 0 (d n)))
    (hj : ∀ n, a n (d n) = a (n + 1) 0) :
    ∃ (z : ℝ → E) (s : ℕ → ℝ),
      IsIntegralCurveOn z (fun _ => v) (Ici 0) ∧ s 0 = 0 ∧
      Tendsto s atTop atTop ∧ (∀ n, s (n + 1) = s n + d n) ∧
      ∀ n u, u ∈ Icc 0 (d n) → z (s n + u) = a n u := by
  classical
  let s := arcTime d
  have hrec (n : ℕ) : s (n + 1) = s n + d n := rfl
  have hst : Tendsto s atTop atTop := arcTime_tendsto_atTop hδ hd
  have hs : StrictMono s := strictMono_nat_of_lt_succ (fun n => by
    rw [hrec]
    exact lt_add_of_pos_right _ (hδ.trans_le (hd n)))
  have hseg {t : ℝ} (ht : 0 ≤ t) : ∃ n, t ∈ Ico (s n) (s (n + 1)) := by
    have hex : ∃ n, t < s n := (hst.eventually (eventually_gt_atTop t)).exists
    have hm := Nat.find_spec hex
    cases he : Nat.find hex with
    | zero =>
      rw [he] at hm
      exact (ht.not_gt hm).elim
    | succ n =>
      refine ⟨n, le_of_not_gt (Nat.find_min hex ?_), he ▸ hm⟩
      rw [he]
      exact Nat.lt_succ_self n
  let z := fun t : ℝ => if ht : 0 ≤ t then
    a (Classical.choose (hseg ht)) (t - s (Classical.choose (hseg ht))) else 0
  have hzone (n : ℕ) {t : ℝ} (ht : t ∈ Ico (s n) (s (n + 1))) : z t = a n (t - s n) := by
    have hz0 : 0 ≤ t := (hs.monotone (Nat.zero_le n)).trans ht.1
    let m := Classical.choose (hseg hz0)
    have hm : t ∈ Ico (s m) (s (m + 1)) := Classical.choose_spec (hseg hz0)
    have he : m = n := by
      rcases lt_trichotomy m n with h | h | h
      · exact (not_lt_of_ge ((hs.monotone h).trans ht.1) hm.2).elim
      · exact h
      · exact (not_lt_of_ge ((hs.monotone h).trans hm.1) ht.2).elim
    simp [z, hz0, ← he, m]
  have hclosed (n : ℕ) {t : ℝ} (ht : t ∈ Icc (s n) (s (n + 1))) :
      z t = a n (t - s n) := by
    rcases ht.2.lt_or_eq with h | rfl
    · exact hzone n ⟨ht.1, h⟩
    · rw [hzone (n + 1) ⟨le_rfl, hs (Nat.lt_succ_self _)⟩, sub_self]
      rw [hrec]
      simpa using (hj n).symm
  have hder (n : ℕ) {t : ℝ} (ht : t ∈ Icc (s n) (s (n + 1))) :
      HasDerivWithinAt z (v (z t)) (Icc (s n) (s (n + 1))) t := by
    have hm : MapsTo (fun u => u - s n) (Icc (s n) (s (n + 1))) (Icc 0 (d n)) := by
      intro u hu
      rw [mem_Icc, hrec] at hu
      exact ⟨sub_nonneg.mpr hu.1, sub_le_iff_le_add'.mpr hu.2⟩
    have hh := translated (ha n (t - s n) (hm ht)) hm
    rw [← hclosed n ht] at hh
    exact hh.congr_of_mem (fun u hu => hclosed n hu) ht
  refine ⟨z, s, ?_, rfl, hst, hrec, ?_⟩
  · intro t ht
    obtain ⟨n, hn⟩ := hseg ht
    by_cases hlt : s n < t
    · exact (hder n ⟨hn.1, hn.2.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hlt hn.2))
    have he : t = s n := le_antisymm (le_of_not_gt hlt) hn.1
    cases n with
    | zero =>
      apply (hder 0 ⟨hn.1, hn.2.le⟩).mono_of_mem_nhdsWithin
      exact Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hn.2))
        (fun _ p => ⟨p.1, p.2.le⟩)
    | succ n =>
      have hl : HasDerivWithinAt z (v (z t)) (Icc (s n) (s (n + 1))) t :=
        hder n ⟨he ▸ (hs (Nat.lt_succ_self n)).le, he.le⟩
      have hr := hder (n + 1) (t := t) ⟨hn.1, hn.2.le⟩
      apply (hl.union hr).mono_of_mem_nhdsWithin
      rw [Icc_union_Icc_eq_Icc (hs.monotone (Nat.le_succ n))
        (hs.monotone (Nat.le_succ (n + 1)))]
      exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds
        ((hs (Nat.lt_succ_self n)).trans_le hn.1) hn.2)
  · intro n u hu
    have h : s n + u ∈ Icc (s n) (s (n + 1)) := by
      rw [mem_Icc, hrec]
      constructor <;> linarith [hu.1, hu.2]
    simpa using hclosed n h

#print axioms exists_glued_forward
end PerkoGlue
