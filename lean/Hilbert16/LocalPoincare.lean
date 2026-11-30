/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Poincare

/-!
# Local Poincaré maps on a bracket, and isolation proved (not assumed)

This file replaces the global `PoincareMap` route, which needed a self-map of
the domain, globally defined orbits, and the unsatisfiable hypothesis
`NearbyOrbitsHitSection` (see `Hilbert16.PoincareFlaw`).

## Setting

* `σ : ℝ → E` parametrizes a section line, `J` is a *section window* (for
  Yu–Zeng: `σ = verticalSection 0`, `J = Ioo 0 1`). Returns are first hits
  of `σ '' J`.
* `LocalPoincareMap f σ J a b`: for every `y ∈ [a, b] ⊆ J`, a solution arc
  `orbit y` on `[0, τ y]` only (`IsIntegralCurveOn`, no global existence),
  starting at `σ y`, avoiding `σ '' J` on `(0, τ y)`, and ending at
  `σ (P y)` with `P y ∈ J`. No `MapsTo P [a,b] [a,b]` (false near unstable
  cycles).

## Main results (no `sorry`)

* `exists_periodic_extension`: a closed solution arc extends to a global
  periodic integral curve.
* `IsIntegralCurveOn.eqOn_Icc_of_locallyLipschitz`: uniqueness on `[a, b]`.
* `iterate_fixed_of_strictMonoOn`: a strictly increasing map has no periodic
  points of period `> 1`.
* `LocalPoincareMap.fixedPoint_of_periodic_in_tube`: a periodic orbit lying in
  a tube `U` that meets the window only inside `(a, b)` and that hits the
  window, hits it at a fixed point of `P` (provided `P` is strictly increasing
  and `τ` is bounded below).
* `BracketCert` and `BracketCert.exists_limitCycle`: computational bracket
  data give a limit cycle crossing the window exactly once, inside `(a, b)`.
* `four_le_hilbertNumber_two_of_bracketCerts`: four bracket certificates give
  `4 ≤ H(2)`.
-/

open Set Function Filter
open scoped Topology

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Calculus helpers -/

theorem hasDerivWithinAt_Ici_comp_sub {γ : ℝ → E} {g' : E} {x c : ℝ}
    (h : HasDerivWithinAt γ g' (Ici (x - c)) (x - c)) :
    HasDerivWithinAt (fun s => γ (s - c)) g' (Ici x) x := by
  have hh : HasDerivWithinAt (fun s : ℝ => s - c) 1 (Ici x) x :=
    ((hasDerivAt_id x).sub_const c).hasDerivWithinAt
  have hst : MapsTo (fun s : ℝ => s - c) (Ici x) (Ici (x - c)) := by
    intro s hs; simp only [mem_Ici] at hs ⊢; linarith
  have := HasDerivWithinAt.scomp (h := fun s : ℝ => s - c) (t' := Ici (x - c)) x h hh hst
  rw [one_smul] at this
  exact this

theorem hasDerivWithinAt_Iic_comp_sub {γ : ℝ → E} {g' : E} {x c : ℝ}
    (h : HasDerivWithinAt γ g' (Iic (x - c)) (x - c)) :
    HasDerivWithinAt (fun s => γ (s - c)) g' (Iic x) x := by
  have hh : HasDerivWithinAt (fun s : ℝ => s - c) 1 (Iic x) x :=
    ((hasDerivAt_id x).sub_const c).hasDerivWithinAt
  have hst : MapsTo (fun s : ℝ => s - c) (Iic x) (Iic (x - c)) := by
    intro s hs; simp only [mem_Iic] at hs ⊢; linarith
  have := HasDerivWithinAt.scomp (h := fun s : ℝ => s - c) (t' := Iic (x - c)) x h hh hst
  rw [one_smul] at this
  exact this

/-- Periodic extension of a closed solution arc. -/
theorem exists_periodic_extension {f : E → E} {γ : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hd : IsIntegralCurveOn γ (aut f) (Icc 0 T)) (hper : γ T = γ 0) :
    ∃ Γ : ℝ → E, IsIntegralCurve Γ (aut f) ∧ EqOn Γ γ (Icc 0 T) ∧ (∀ t, Γ (t + T) = Γ t) ∧
      range Γ = γ '' Icc 0 T := by
  let Γ : ℝ → E := fun t => γ (toIcoMod hT 0 t)
  have key : ∀ k : ℤ, ∀ u ∈ Icc 0 T, Γ (u + k • T) = γ u := by
    intro k u hu
    rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h]
      have : toIcoMod hT 0 (T + k • T) = 0 := by
        rw [toIcoMod_eq_iff]
        refine ⟨by simp [hT], k + 1, ?_⟩
        simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one]; ring
      simp only [Γ, this, hper]
    · have : toIcoMod hT 0 (u + k • T) = u := by
        rw [toIcoMod_eq_iff]
        exact ⟨⟨hu.1, by simpa using h⟩, k, rfl⟩
      simp only [Γ, this]
  have hEq : EqOn Γ γ (Icc 0 T) := fun u hu => by simpa using key 0 u hu
  refine ⟨Γ, ?_, hEq, ?_, ?_⟩
  · intro t
    set n := toIcoDiv hT 0 t
    set r := toIcoMod hT 0 t
    have hr : r ∈ Ico 0 T := by simpa using toIcoMod_mem_Ico hT 0 t
    have htr : t = r + n • T := by
      have := self_sub_toIcoDiv_zsmul hT 0 t
      simp only [zsmul_eq_mul] at this ⊢
      linarith
    -- right derivative
    have hR : HasDerivWithinAt Γ (f (Γ t)) (Ici t) t := by
      have hγr : HasDerivWithinAt γ (f (γ r)) (Ici r) r := by
        have h1 := hd r (Ico_subset_Icc_self hr)
        exact h1.mono_of_mem_nhdsWithin
          (mem_of_superset (Icc_mem_nhdsGE hr.2) (Icc_subset_Icc_left hr.1))
      have hs : HasDerivWithinAt (fun s => γ (s - n • T)) (f (γ r)) (Ici t) t := by
        apply hasDerivWithinAt_Ici_comp_sub
        have : t - n • T = r := by rw [htr]; abel
        rw [this]; exact hγr
      have hΓt : Γ t = γ r := rfl
      rw [hΓt]
      refine hs.congr_of_eventuallyEq ?_ (by
        show γ r = γ (t - n • T)
        congr 1)
      have hmem : Icc t (t + (T - r)) ∈ 𝓝[≥] t := Icc_mem_nhdsGE (by linarith [hr.2])
      filter_upwards [hmem] with s hs'
      have hu : s - n • T ∈ Icc 0 T := by
        have e : t - n • T = r := by rw [htr]; abel
        constructor
        · have := sub_le_sub_right hs'.1 (n • T); rw [e] at this; linarith [hr.1]
        · have := sub_le_sub_right hs'.2 (n • T)
          have e2 : t + (T - r) - n • T = T := by rw [htr]; abel
          rw [e2] at this; exact this
      have := key n (s - n • T) hu
      rw [sub_add_cancel] at this
      exact this
    -- left derivative
    have hL : HasDerivWithinAt Γ (f (Γ t)) (Iic t) t := by
      obtain ⟨k, ρ, hρ, htρ⟩ : ∃ k : ℤ, ∃ ρ ∈ Ioc 0 T, t = ρ + k • T := by
        rcases eq_or_lt_of_le hr.1 with h0 | hpos
        · refine ⟨n - 1, T, ⟨hT, le_rfl⟩, ?_⟩
          rw [htr, ← h0, sub_smul, one_smul]; abel
        · exact ⟨n, r, ⟨hpos, hr.2.le⟩, htr⟩
      have hγρ : HasDerivWithinAt γ (f (γ ρ)) (Iic ρ) ρ := by
        have h1 := hd ρ (Ioc_subset_Icc_self hρ)
        exact h1.mono_of_mem_nhdsWithin
          (mem_of_superset (Icc_mem_nhdsLE hρ.1) (Icc_subset_Icc_right hρ.2))
      have hs : HasDerivWithinAt (fun s => γ (s - k • T)) (f (γ ρ)) (Iic t) t := by
        apply hasDerivWithinAt_Iic_comp_sub
        have : t - k • T = ρ := by rw [htρ]; abel
        rw [this]; exact hγρ
      have hΓt : Γ t = γ ρ := by rw [htρ]; exact key k ρ (Ioc_subset_Icc_self hρ)
      rw [hΓt]
      refine hs.congr_of_eventuallyEq ?_ (by
        rw [hΓt]; congr 1; rw [htρ]; abel)
      have hmem : Icc (t - ρ) t ∈ 𝓝[≤] t := Icc_mem_nhdsLE (by linarith [hρ.1])
      filter_upwards [hmem] with s hs'
      have hu : s - k • T ∈ Icc 0 T := by
        have e : t - k • T = ρ := by rw [htρ]; abel
        constructor
        · have := sub_le_sub_right hs'.1 (k • T)
          have e2 : t - ρ - k • T = 0 := by rw [htρ]; abel
          rw [e2] at this; exact this
        · have := sub_le_sub_right hs'.2 (k • T); rw [e] at this; linarith [hρ.2]
      have := key k (s - k • T) hu
      rw [sub_add_cancel] at this
      exact this
    have := hL.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    exact this
  · intro t
    show γ (toIcoMod hT 0 (t + T)) = γ (toIcoMod hT 0 t)
    rw [toIcoMod_add_right]
  · apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      exact ⟨toIcoMod hT 0 t, Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico hT 0 t), rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, hEq hu⟩

/-- **Uniqueness on a closed interval** for a locally Lipschitz autonomous
field: two solution arcs on `[a, b]` with the same value at `a` agree. -/
theorem IsIntegralCurveOn.eqOn_Icc_of_locallyLipschitz {f : E → E} (hf : LocallyLipschitz f)
    {γ γ' : ℝ → E} {a b : ℝ}
    (hγ : IsIntegralCurveOn γ (aut f) (Icc a b)) (hγ' : IsIntegralCurveOn γ' (aut f) (Icc a b))
    (h : γ a = γ' a) : EqOn γ γ' (Icc a b) := by
  have hγc : ContinuousOn γ (Icc a b) := fun t ht => (hγ t ht).continuousWithinAt
  have hγ'c : ContinuousOn γ' (Icc a b) := fun t ht => (hγ' t ht).continuousWithinAt
  let K : Set E := γ '' Icc a b ∪ γ' '' Icc a b
  have hK : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn hγc).union (isCompact_Icc.image_of_continuousOn hγ'c)
  obtain ⟨L, hL⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK hf.locallyLipschitzOn
  have hderiv : ∀ {g : ℝ → E}, IsIntegralCurveOn g (aut f) (Icc a b) →
      ∀ t ∈ Ico a b, HasDerivWithinAt g (aut f t (g t)) (Ici t) t := by
    intro g hg t ht
    exact (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => K) (v := aut f) (K := L)
    (fun _ _ => hL) hγc (hderiv hγ) (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    hγ'c (hderiv hγ') (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) h

/-- A global solution, restarted at time `t₀`, agrees on `[0, T]` with any
solution arc on `[0, T]` that starts at the same point. -/
theorem IsIntegralCurve.eqOn_shift_of_arc {f : E → E} (hf : LocallyLipschitz f)
    {ψ γ : ℝ → E} (hψ : IsIntegralCurve ψ (aut f)) {T t₀ : ℝ}
    (hγ : IsIntegralCurveOn γ (aut f) (Icc 0 T)) (h0 : ψ t₀ = γ 0) :
    ∀ u ∈ Icc 0 T, ψ (u + t₀) = γ u := by
  have hs : IsIntegralCurve (fun u => ψ (u + t₀)) (aut f) := isIntegralCurve_aut_comp_add hψ t₀
  have := IsIntegralCurveOn.eqOn_Icc_of_locallyLipschitz hf (hs.isIntegralCurveOn _) hγ
    (by simpa using h0)
  exact fun u hu => this hu

/-- A periodic point of a strictly increasing map (orbit staying in `S`) is a
fixed point. -/
theorem iterate_fixed_of_strictMonoOn {g : ℝ → ℝ} {S : Set ℝ} (hg : StrictMonoOn g S)
    {w : ℝ} (hS : ∀ k : ℕ, g^[k] w ∈ S) {K : ℕ} (hK : 0 < K) (hcyc : g^[K] w = w) :
    g w = w := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : ∀ n : ℕ, g^[n + 1] w < g^[n] w := by
      intro n
      induction n with
      | zero => simpa using hlt
      | succ n ih =>
        rw [iterate_succ_apply' g (n + 1)]
        conv_rhs => rw [iterate_succ_apply' g n]
        exact hg (hS (n + 1)) (hS n) ih
    have hanti : StrictAnti fun n => g^[n] w := strictAnti_nat_of_succ_lt hstep
    have := hanti hK
    simp only [iterate_zero, id_eq] at this
    rw [hcyc] at this
    exact lt_irrefl _ this
  · have hstep : ∀ n : ℕ, g^[n] w < g^[n + 1] w := by
      intro n
      induction n with
      | zero => simpa using hgt
      | succ n ih =>
        rw [iterate_succ_apply' g (n + 1)]
        conv_lhs => rw [iterate_succ_apply' g n]
        exact hg (hS n) (hS (n + 1)) ih
    have hmono : StrictMono fun n => g^[n] w := strictMono_nat_of_lt_succ hstep
    have := hmono hK
    simp only [iterate_zero, id_eq] at this
    rw [hcyc] at this
    exact lt_irrefl _ this

/-! ### Local Poincaré maps -/

/-- A **local first-return map** on the bracket `[a, b] ⊆ J` of the section
window `σ '' J`. Only solution *arcs* `orbit y` on `[0, τ y]` are required. -/
structure LocalPoincareMap (f : E → E) (σ : ℝ → E) (J : Set ℝ) (a b : ℝ) where
  P : ℝ → ℝ
  τ : ℝ → ℝ
  orbit : ℝ → ℝ → E
  subset : Icc a b ⊆ J
  τ_pos : ∀ y ∈ Icc a b, 0 < τ y
  solves : ∀ y ∈ Icc a b, IsIntegralCurveOn (orbit y) (aut f) (Icc 0 (τ y))
  init : ∀ y ∈ Icc a b, orbit y 0 = σ y
  ret_mem : ∀ y ∈ Icc a b, P y ∈ J
  ret : ∀ y ∈ Icc a b, orbit y (τ y) = σ (P y)
  avoid : ∀ y ∈ Icc a b, ∀ t ∈ Ioo 0 (τ y), orbit y t ∉ σ '' J

namespace LocalPoincareMap

variable {f : E → E} {σ : ℝ → E} {J : Set ℝ} {a b : ℝ} (Φ : LocalPoincareMap f σ J a b)

/-- A fixed point of `P` closes up into a global periodic integral curve
whose range is the arc `orbit y '' [0, τ y]`. -/
theorem exists_cycle {y : ℝ} (hy : y ∈ Icc a b) (hfix : Φ.P y = y) :
    ∃ Γ : ℝ → E, IsIntegralCurve Γ (aut f) ∧ EqOn Γ (Φ.orbit y) (Icc 0 (Φ.τ y)) ∧
      (∀ t, Γ (t + Φ.τ y) = Γ t) ∧ range Γ = Φ.orbit y '' Icc 0 (Φ.τ y) :=
  exists_periodic_extension (Φ.τ_pos y hy) (Φ.solves y hy)
    (by rw [Φ.ret y hy, hfix, Φ.init y hy])

/-- The cycle through a fixed point meets the window only at its start. -/
theorem arc_inter_window {y : ℝ} (hy : y ∈ Icc a b) (hfix : Φ.P y = y) :
    Φ.orbit y '' Icc 0 (Φ.τ y) ∩ σ '' J = {σ y} := by
  apply Subset.antisymm
  · rintro _ ⟨⟨t, ht, rfl⟩, hmem⟩
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · rw [← h0, Φ.init y hy]; rfl
    rcases eq_or_lt_of_le ht.2 with hT | hlt
    · rw [hT, Φ.ret y hy, hfix]; rfl
    exact absurd hmem (Φ.avoid y hy t ⟨hpos, hlt⟩)
  · rintro _ rfl
    exact ⟨⟨0, ⟨le_rfl, (Φ.τ_pos y hy).le⟩, Φ.init y hy⟩, ⟨y, Φ.subset hy, rfl⟩⟩

/-- **Core of isolation.** Let `U` meet the window `σ '' J` only inside
`σ '' (a, b)`, let `P` be strictly increasing on `[a, b]`, and let `τ` be
bounded below by `c > 0`. If a periodic integral curve `ψ` lies in `U` and
starts at `σ w`, `w ∈ J`, then `w ∈ (a, b)` is a fixed point of `P`. -/
theorem fixedPoint_of_periodic_in_tube (hf : LocallyLipschitz f) (hinj : InjOn σ J)
    (hmono : StrictMonoOn Φ.P (Icc a b)) {c : ℝ} (hc : 0 < c)
    (hτc : ∀ y ∈ Icc a b, c ≤ Φ.τ y) {U : Set E}
    (hUsec : ∀ w ∈ J, σ w ∈ U → w ∈ Ioo a b) {ψ : ℝ → E} (hψ : IsIntegralCurve ψ (aut f))
    {T' : ℝ} (hT' : 0 < T') (hper : ψ T' = ψ 0) (hrange : range ψ ⊆ U)
    {w : ℝ} (hw : w ∈ J) (h0 : ψ 0 = σ w) : w ∈ Ioo a b ∧ Φ.P w = w := by
  have hwI : w ∈ Ioo a b := hUsec w hw (h0 ▸ hrange ⟨0, rfl⟩)
  let z : ℕ → ℝ := fun k => Φ.P^[k] w
  let t : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, Φ.τ (z i)
  have hz : ∀ k, z (k + 1) = Φ.P (z k) := fun k => iterate_succ_apply' Φ.P k w
  have ht : ∀ k, t (k + 1) = t k + Φ.τ (z k) := fun k => Finset.sum_range_succ _ k
  -- invariant: the `k`-th section hit is `σ (z k)`, with `z k ∈ (a, b)`
  have claim : ∀ k, z k ∈ Ioo a b ∧ ψ (t k) = σ (z k) := by
    intro k
    induction k with
    | zero => exact ⟨hwI, by simpa [z, t] using h0⟩
    | succ k ih =>
      have hk : z k ∈ Icc a b := Ioo_subset_Icc_self ih.1
      have hEq := hψ.eqOn_shift_of_arc hf (Φ.solves _ hk) (ih.2.trans (Φ.init _ hk).symm)
      have hτmem : Φ.τ (z k) ∈ Icc 0 (Φ.τ (z k)) := ⟨(Φ.τ_pos _ hk).le, le_rfl⟩
      have hval : ψ (t (k + 1)) = σ (z (k + 1)) := by
        rw [ht, add_comm, hEq _ hτmem, Φ.ret _ hk, hz]
      refine ⟨?_, hval⟩
      apply hUsec _ (by rw [hz]; exact Φ.ret_mem _ hk)
      rw [← hval]; exact hrange ⟨_, rfl⟩
  have avoid : ∀ k, ∀ u ∈ Ioo (t k) (t (k + 1)), ψ u ∉ σ '' J := by
    intro k u hu
    have hk : z k ∈ Icc a b := Ioo_subset_Icc_self (claim k).1
    have hEq := hψ.eqOn_shift_of_arc hf (Φ.solves _ hk) ((claim k).2.trans (Φ.init _ hk).symm)
    rw [ht] at hu
    have hmem : u - t k ∈ Ioo 0 (Φ.τ (z k)) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have := hEq _ (Ioo_subset_Icc_self hmem)
    rw [sub_add_cancel] at this
    rw [this]
    exact Φ.avoid _ hk _ hmem
  have hlow : ∀ k : ℕ, (k : ℝ) * c ≤ t k := by
    intro k
    induction k with
    | zero => simp [t]
    | succ k ih =>
      rw [ht]; push_cast
      linarith [hτc _ (Ioo_subset_Icc_self (claim k).1)]
  have hex : ∃ k, T' < t (k + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (T' / c)
    refine ⟨n, lt_of_lt_of_le ?_ (hlow (n + 1))⟩
    have : T' < n * c := by rwa [div_lt_iff₀ hc] at hn
    push_cast; nlinarith
  classical
  let K := Nat.find hex
  have hK1 : T' < t (K + 1) := Nat.find_spec hex
  have hK0 : t K ≤ T' := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h]; simp only [t, Finset.range_zero, Finset.sum_empty]; exact hT'.le
    · have := Nat.find_min hex (show K - 1 < K by omega)
      have e : K - 1 + 1 = K := by omega
      rw [e] at this
      exact le_of_not_gt this
  have hψT' : ψ T' ∈ σ '' J := ⟨w, hw, by rw [hper, h0]⟩
  have hKT : t K = T' := by
    by_contra hne
    exact avoid K T' ⟨lt_of_le_of_ne hK0 hne, hK1⟩ hψT'
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · exfalso; rw [h] at hKT; simp [t] at hKT; linarith
    · exact h
  have hzK : z K = w := by
    have h1 : σ (z K) = σ w := by rw [← (claim K).2, hKT, hper, h0]
    exact hinj (Φ.subset (Ioo_subset_Icc_self (claim K).1)) hw h1
  exact ⟨hwI, iterate_fixed_of_strictMonoOn hmono (fun k => Ioo_subset_Icc_self (claim k).1)
    hKpos hzK⟩

/-- **Isolation, proved.** A fixed point `y`, unique in `[a, b]`, with a tube
`U` around its arc that meets the window only in `σ '' (a, b)` and in which
every periodic orbit hits the window, gives an isolated periodic orbit: every
periodic integral curve in `U` has the same range as the cycle. -/
theorem isolation (hf : LocallyLipschitz f) (hinj : InjOn σ J)
    (hmono : StrictMonoOn Φ.P (Icc a b)) {c : ℝ} (hc : 0 < c)
    (hτc : ∀ y ∈ Icc a b, c ≤ Φ.τ y)
    (huniq : ∀ z ∈ Icc a b, ∀ w ∈ Icc a b, Φ.P z = z → Φ.P w = w → z = w)
    {y : ℝ} (hy : y ∈ Icc a b) (hfix : Φ.P y = y)
    {Γ : ℝ → E} (hΓ : IsIntegralCurve Γ (aut f)) (hΓ0 : Γ 0 = σ y)
    {U : Set E} (hUsec : ∀ w ∈ J, σ w ∈ U → w ∈ Ioo a b)
    (hhit : ∀ γ' : ℝ → E, IsIntegralCurve γ' (aut f) → ∀ T' : ℝ, 0 < T' → γ' T' = γ' 0 →
      range γ' ⊆ U → ∃ s : ℝ, ∃ w ∈ J, γ' s = σ w)
    {γ' : ℝ → E} (hγ' : IsIntegralCurve γ' (aut f)) {T' : ℝ} (hT' : 0 < T')
    (hper : γ' T' = γ' 0) (hrange : range γ' ⊆ U) : range γ' = range Γ := by
  obtain ⟨s, w, hw, hs⟩ := hhit γ' hγ' T' hT' hper hrange
  let ψ : ℝ → E := fun u => γ' (u + s)
  have hψ : IsIntegralCurve ψ (aut f) := isIntegralCurve_aut_comp_add hγ' s
  have hshift : (fun u => γ' (u + T')) = γ' :=
    IsIntegralCurve.eq_of_locallyLipschitz hf (isIntegralCurve_aut_comp_add hγ' T') hγ'
      (t₀ := 0) (by simpa using hper)
  have hψper : ψ T' = ψ 0 := by
    show γ' (T' + s) = γ' (0 + s)
    rw [zero_add, add_comm]; exact congrFun hshift s
  have hψrange : range ψ = range γ' := by
    apply Subset.antisymm
    · rintro _ ⟨u, rfl⟩; exact ⟨u + s, rfl⟩
    · rintro _ ⟨u, rfl⟩; exact ⟨u - s, by simp [ψ]⟩
  obtain ⟨hwI, hwfix⟩ := Φ.fixedPoint_of_periodic_in_tube hf hinj hmono hc hτc hUsec hψ hT'
    hψper (hψrange ▸ hrange) hw (by simpa [ψ] using hs)
  have hwy : w = y := huniq w (Ioo_subset_Icc_self hwI) y hy hwfix hfix
  have hψΓ : ψ = Γ :=
    IsIntegralCurve.eq_of_locallyLipschitz hf hψ hΓ (t₀ := 0)
      (by rw [hΓ0, ← hwy]; simpa [ψ] using hs)
  rw [← hψrange, hψΓ]

end LocalPoincareMap

/-! ### Bracket certificates -/

/-- **What a computer-assisted proof must supply on one bracket `[a, b]`.**
Every field is a concrete, checkable property of the local first-return map:

* `sign`: `P − id` changes sign at the endpoints (two C⁰ endpoint runs);
* `divDiff`: divided-difference bounds `m ≤ (P y₂ − P y₁)/(y₂ − y₁) ≤ M` with
  `m > 0` and `M < 1` or `m > 1` (C¹ divided-difference runs); this gives
  continuity, strict monotonicity of `P`, and uniqueness of the fixed point;
* `τ_lb`: return times bounded below (read off the step enclosures);
* `tube`: around the cycle there is an open tube that meets the window only
  in `σ '' (a, b)` and in which every periodic orbit meets the window
  (Gronwall plus transversality of the crossing, Phase 7). -/
structure BracketCert {f : E → E} {σ : ℝ → E} {J : Set ℝ} {a b : ℝ}
    (Φ : LocalPoincareMap f σ J a b) : Prop where
  lt : a < b
  sign : (Φ.P a - a) * (Φ.P b - b) < 0
  divDiff : ∃ m M : ℝ, 0 < m ∧ (M < 1 ∨ 1 < m) ∧
    ∀ y₁ ∈ Icc a b, ∀ y₂ ∈ Icc a b, y₁ < y₂ →
      m * (y₂ - y₁) ≤ Φ.P y₂ - Φ.P y₁ ∧ Φ.P y₂ - Φ.P y₁ ≤ M * (y₂ - y₁)
  τ_lb : ∃ c > 0, ∀ y ∈ Icc a b, c ≤ Φ.τ y
  tube : ∀ y ∈ Ioo a b, Φ.P y = y →
    ∃ U : Set E, IsOpen U ∧ Φ.orbit y '' Icc 0 (Φ.τ y) ⊆ U ∧
      (∀ w ∈ J, σ w ∈ U → w ∈ Ioo a b) ∧
      ∀ γ' : ℝ → E, IsIntegralCurve γ' (aut f) → ∀ T' : ℝ, 0 < T' → γ' T' = γ' 0 →
        range γ' ⊆ U → ∃ s : ℝ, ∃ w ∈ J, γ' s = σ w

namespace BracketCert

variable {f : E → E} {σ : ℝ → E} {J : Set ℝ} {a b : ℝ} {Φ : LocalPoincareMap f σ J a b}

theorem strictMonoOn (hD : BracketCert Φ) : StrictMonoOn Φ.P (Icc a b) := by
  obtain ⟨m, M, hm, -, hdd⟩ := hD.divDiff
  intro y₁ h₁ y₂ h₂ hlt
  have := (hdd y₁ h₁ y₂ h₂ hlt).1
  nlinarith

theorem continuousOn (hD : BracketCert Φ) : ContinuousOn Φ.P (Icc a b) := by
  obtain ⟨m, M, hm, -, hdd⟩ := hD.divDiff
  have hlip : LipschitzOnWith (Real.toNNReal |M|) Φ.P (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg M)]
    have side : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y →
        |Φ.P x - Φ.P y| ≤ |M| * |x - y| := by
      intro x hx y hy hxy
      obtain ⟨h1, h2⟩ := hdd x hx y hy hxy
      have hd : 0 < y - x := by linarith
      have hpos : 0 ≤ Φ.P y - Φ.P x := by nlinarith
      rw [abs_sub_comm, abs_of_nonneg hpos, abs_sub_comm, abs_of_pos hd]
      calc Φ.P y - Φ.P x ≤ M * (y - x) := h2
        _ ≤ |M| * (y - x) := mul_le_mul_of_nonneg_right (le_abs_self M) hd.le
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact side x hx y hy hxy
    · simp
    · rw [abs_sub_comm, abs_sub_comm x]; exact side y hy x hx hyx
  exact hlip.continuousOn

theorem unique (hD : BracketCert Φ) :
    ∀ z ∈ Icc a b, ∀ w ∈ Icc a b, Φ.P z = z → Φ.P w = w → z = w := by
  obtain ⟨m, M, -, hM, hdd⟩ := hD.divDiff
  have key : ∀ z ∈ Icc a b, ∀ w ∈ Icc a b, z < w → Φ.P z = z → Φ.P w = w → False := by
    intro z hz w hw hzw hfz hfw
    obtain ⟨h1, h2⟩ := hdd z hz w hw hzw
    rw [hfz, hfw] at h1 h2
    rcases hM with hM | hM <;> nlinarith
  intro z hz w hw hfz hfw
  rcases lt_trichotomy z w with h | h | h
  · exact (key z hz w hw h hfz hfw).elim
  · exact h
  · exact (key w hw z hz h hfw hfz).elim

/-- Intermediate value theorem: a fixed point in the open bracket. -/
theorem exists_fixedPoint (hD : BracketCert Φ) : ∃ y ∈ Ioo a b, Φ.P y = y := by
  have hab := hD.lt
  let g : ℝ → ℝ := fun y => Φ.P y - y
  have hg : ContinuousOn g (Icc a b) := hD.continuousOn.sub continuousOn_id
  have hcases : 0 < g a ∧ g b < 0 ∨ g a < 0 ∧ 0 < g b := by
    simpa [g] using (mul_neg_iff.mp hD.sign)
  have hy_of : ∀ {y}, y ∈ Icc a b → g y = 0 → y ∈ Ioo a b ∧ Φ.P y = y := by
    intro y hyI hg0
    have hyeq : Φ.P y = y := sub_eq_zero.mp hg0
    have hya : y ≠ a := by
      rintro rfl; rcases hcases with ⟨ha, _⟩ | ⟨ha, _⟩ <;> simp_all
    have hyb : y ≠ b := by
      rintro rfl; rcases hcases with ⟨_, hb⟩ | ⟨_, hb⟩ <;> simp_all
    exact ⟨⟨lt_of_le_of_ne hyI.1 (Ne.symm hya), lt_of_le_of_ne hyI.2 hyb⟩, hyeq⟩
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨y, hyI, hy0⟩ := (intermediate_value_Icc' hab.le hg) ⟨hb.le, ha.le⟩
    exact ⟨y, hy_of hyI hy0⟩
  · obtain ⟨y, hyI, hy0⟩ := (intermediate_value_Icc hab.le hg) ⟨ha.le, hb.le⟩
    exact ⟨y, hy_of hyI hy0⟩

/-- **One bracket certificate gives one limit cycle**, which meets the
window exactly once, at `σ y` with `y ∈ (a, b)`. -/
theorem exists_limitCycle {F : PlanarPolyVectorField} {σ : ℝ → ℝ × ℝ} {J : Set ℝ} {a b : ℝ}
    {Φ : LocalPoincareMap F.toFun σ J a b} (hD : BracketCert Φ)
    (hf : LocallyLipschitz F.toFun) (hinj : InjOn σ J) :
    ∃ y ∈ Ioo a b, ∃ (Γ : ℝ → ℝ × ℝ) (T : ℝ),
      F.IsLimitCycle Γ T ∧ range Γ ∩ σ '' J = {σ y} := by
  obtain ⟨y, hy, hfix⟩ := hD.exists_fixedPoint
  have hyI : y ∈ Icc a b := Ioo_subset_Icc_self hy
  obtain ⟨Γ, hΓ, hEq, -, hrange⟩ := Φ.exists_cycle hyI hfix
  have hΓ0 : Γ 0 = σ y := by
    rw [hEq ⟨le_rfl, (Φ.τ_pos y hyI).le⟩, Φ.init y hyI]
  have hinter : range Γ ∩ σ '' J = {σ y} := by rw [hrange]; exact Φ.arc_inter_window hyI hfix
  obtain ⟨c, hc, hτc⟩ := hD.τ_lb
  obtain ⟨U, hUo, hUsub, hUsec, hhit⟩ := hD.tube y hy hfix
  refine ⟨y, hy, Γ, Φ.τ y, ⟨⟨Φ.τ_pos y hyI, by simpa [aut_eq_vectorField] using hΓ, ?_, ?_⟩, ?_⟩,
    hinter⟩
  · -- period
    rw [hEq ⟨(Φ.τ_pos y hyI).le, le_rfl⟩, Φ.ret y hyI, hfix, hΓ0]
  · -- primitive
    intro t ht0 htτ heq
    have hmem : Γ t ∈ σ '' J := by rw [heq, hΓ0]; exact ⟨y, Φ.subset hyI, rfl⟩
    rw [hEq ⟨ht0.le, htτ.le⟩] at hmem
    exact Φ.avoid y hyI t ⟨ht0, htτ⟩ hmem
  · -- isolation
    refine ⟨U, hUo, hrange ▸ hUsub, ?_⟩
    intro γ' T' hper hsub
    have hγ' : IsIntegralCurve γ' (aut F.toFun) := by simpa [aut_eq_vectorField] using hper.2.1
    exact Φ.isolation hf hinj hD.strictMonoOn hc hτc hD.unique hyI hfix hΓ hΓ0 hUsec hhit hγ'
      hper.1 hper.2.2.1 hsub

end BracketCert

/-- **Reduction to four bracket certificates.** A quadratic field with a
common section window and four certified, ordered brackets has at least four
limit cycles, hence `4 ≤ H(2)`. -/
theorem four_le_hilbertNumber_two_of_bracketCerts {F : PlanarPolyVectorField}
    (hdeg : F.degree ≤ 2) (hf : LocallyLipschitz F.toFun)
    {σ : ℝ → ℝ × ℝ} {J : Set ℝ} (hinj : InjOn σ J)
    {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    {Φ₁ : LocalPoincareMap F.toFun σ J a₁ b₁} {Φ₂ : LocalPoincareMap F.toFun σ J a₂ b₂}
    {Φ₃ : LocalPoincareMap F.toFun σ J a₃ b₃} {Φ₄ : LocalPoincareMap F.toFun σ J a₄ b₄}
    (D₁ : BracketCert Φ₁) (D₂ : BracketCert Φ₂) (D₃ : BracketCert Φ₃) (D₄ : BracketCert Φ₄)
    (h12 : b₁ < a₂) (h23 : b₂ < a₃) (h34 : b₃ < a₄) :
    4 ≤ HilbertNumber 2 := by
  obtain ⟨y₁, hy₁, Γ₁, T₁, hc₁, hi₁⟩ := D₁.exists_limitCycle hf hinj
  obtain ⟨y₂, hy₂, Γ₂, T₂, hc₂, hi₂⟩ := D₂.exists_limitCycle hf hinj
  obtain ⟨y₃, hy₃, Γ₃, T₃, hc₃, hi₃⟩ := D₃.exists_limitCycle hf hinj
  obtain ⟨y₄, hy₄, Γ₄, T₄, hc₄, hi₄⟩ := D₄.exists_limitCycle hf hinj
  have hJ : ∀ {a b y : ℝ} {Φ : LocalPoincareMap F.toFun σ J a b}, y ∈ Ioo a b → y ∈ J :=
    fun {_ _ _ Φ} hy => Φ.subset (Ioo_subset_Icc_self hy)
  have dist : ∀ {Γ Γ' : ℝ → ℝ × ℝ} {y y' : ℝ}, y ∈ J → y' ∈ J → y ≠ y' →
      range Γ ∩ σ '' J = {σ y} → range Γ' ∩ σ '' J = {σ y'} → range Γ ≠ range Γ' := by
    intro Γ Γ' y y' hy hy' hne hi hi' hEq
    rw [hEq, hi'] at hi
    exact hne (hinj hy hy' (Set.singleton_eq_singleton_iff.mp hi).symm)
  have j₁ := hJ (Φ := Φ₁) hy₁
  have j₂ := hJ (Φ := Φ₂) hy₂
  have j₃ := hJ (Φ := Φ₃) hy₃
  have j₄ := hJ (Φ := Φ₄) hy₄
  have hnum : 4 ≤ F.numLimitCycles :=
    PlanarPolyVectorField.four_le_numLimitCycles hc₁ hc₂ hc₃ hc₄
      (dist j₁ j₂ (by intro h; linarith [hy₁.2, hy₂.1]) hi₁ hi₂)
      (dist j₁ j₃ (by intro h; linarith [hy₁.2, hy₃.1, hy₂.1, hy₂.2]) hi₁ hi₃)
      (dist j₁ j₄ (by intro h; linarith [hy₁.2, hy₄.1, hy₂.1, hy₂.2, hy₃.1, hy₃.2]) hi₁ hi₄)
      (dist j₂ j₃ (by intro h; linarith [hy₂.2, hy₃.1]) hi₂ hi₃)
      (dist j₂ j₄ (by intro h; linarith [hy₂.2, hy₄.1, hy₃.1, hy₃.2]) hi₂ hi₄)
      (dist j₃ j₄ (by intro h; linarith [hy₃.2, hy₄.1]) hi₃ hi₄)
  exact le_trans hnum (PlanarPolyVectorField.le_HilbertNumber hdeg)
