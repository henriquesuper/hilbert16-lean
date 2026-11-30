/-
Copyright (c) 2026 Ricky Alves. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricky Alves
-/
import Hilbert16.Ode.Pair2Chain

/-!
# Start segments on a level line `u₁ = w` (milestone M6, cycle 4)

`segBox m r` (`AffStep`) and `pairSegQ` (`Pair2Seg`) start on the section `x = 0`. In cycle 4,
legs 2 and 3 start on a level `u₁ = w` (`w = −1`, `−10`) of the first coordinate, with the other
coordinate `u₂` running over a segment of centre `zval cneg m / 2^p` and radius `r / 2^p`.

* `segBoxL p w cneg m r`: the affine start box; `mem_segBoxL`.
* `pairSegQL p w cneg m r`: the pair start (midpoint and divided difference: `u₁ = w` with
  divided difference `0`, `u₂` on the segment with divided difference `1`); `pmem_pairSegQL`.

Both reproduce the generator's literals `c4L{2,3}{B,EL,EH}_X0` and `c4L{2,3}D0_Z0`
(checked by `decide` in the slice glue).
-/

open Set

namespace H16Num

/-- Affine start box on the level line `u₁ = w`: `u₁ = w`, `u₂ = c + (r/2^p) δ`, with
`c = zval cneg m / 2^p`. -/
def segBoxL (p : ℕ) (w : ℤ) (cneg : Bool) (m r : ℕ) : AF2 :=
  ((B.ofInt p w, ⟨decide (w < 0), 0, 0⟩), (⟨cneg, m, 0⟩, ⟨false, r, 0⟩))

/-- Pair start on the level line `u₁ = w`. -/
def pairSegQL (p : ℕ) (w : ℤ) (cneg : Bool) (m r : ℕ) : KQ2 :=
  ((Q2.ofB (B.ofInt p w), Q2.z), (Q2.ofAF (⟨cneg, m, 0⟩, ⟨false, r, 0⟩), Q2.ofB ⟨false, 2 ^ p, 0⟩))

/-- Every point `(w, v)` of the segment lies in the start box, for some noise `|δ| ≤ 1`. -/
theorem mem_segBoxL {p : ℕ} {w : ℤ} {cneg : Bool} {m r : ℕ} (hr : 0 < r) {v : ℝ}
    (hv : v ∈ Icc (((zval cneg m : ℤ) : ℝ) / 2 ^ p - (r : ℝ) / 2 ^ p)
      (((zval cneg m : ℤ) : ℝ) / 2 ^ p + (r : ℝ) / 2 ^ p)) :
    ∃ δ : ℝ, |δ| ≤ 1 ∧ AF.Mem2 p δ (segBoxL p w cneg m r) ((w : ℝ), v) := by
  have hu : (0 : ℝ) < 2 ^ p := by positivity
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  set ρ : ℝ := (r : ℝ) / 2 ^ p
  set c : ℝ := ((zval cneg m : ℤ) : ℝ) / 2 ^ p
  have hρ : 0 < ρ := by positivity
  refine ⟨(v - c) / ρ, ?_, ⟨0, ?_, ?_⟩, ⟨ρ, ?_, ?_⟩⟩
  · rw [abs_div, abs_of_pos hρ, div_le_one hρ, abs_le]
    constructor <;> linarith [hv.1, hv.2]
  · have hz : ∀ s : Bool, zval s 0 = 0 := by intro s; cases s <;> rfl
    simp [segBoxL, B.Mem, val, hz]
  · simpa [segBoxL] using B.mem_ofInt p w
  · simp [B.Mem, segBoxL, val, zval, ρ]
  · simp only [B.Mem, segBoxL, val, Nat.cast_zero, zero_div]
    rw [mul_div_cancel₀ _ hρ.ne']
    simp [c]

/-- The pair start encloses the two start points `(w, y₁)`, `(w, y₂)`, with `ε = y₂ − y₁`. -/
theorem pmem_pairSegQL {p : ℕ} {w : ℤ} {cneg : Bool} {m r : ℕ} {δ η ε y₁ y₂ : ℝ}
    (hε : ε = y₂ - y₁) (hε0 : ε ≠ 0)
    (hX : AF.Mem2 p δ (segBoxL p w cneg m r) ((w : ℝ), (y₁ + y₂) / 2)) :
    PMemQ p δ η ε (pairSegQL p w cneg m r) ((w : ℝ), y₁) ((w : ℝ), y₂) := by
  have hu : (0 : ℝ) ≠ 2 ^ p := (by positivity : (0 : ℝ) < 2 ^ p).ne
  refine ⟨⟨?_, ?_⟩, ⟨Q2.mem_ofAF hX.2, ?_⟩⟩
  · have : ((w : ℝ) + w) / 2 = w := by ring
    simp only [pairSegQL]
    rw [this]
    exact Q2.mem_ofB (B.mem_ofInt p w)
  · simp only [pairSegQL, sub_self, zero_div]
    exact Q2.mem_z p δ η
  · have : (y₂ - y₁) / ε = 1 := by rw [← hε]; exact div_self hε0
    change Q2.Mem p δ η (Q2.ofB ⟨false, 2 ^ p, 0⟩) ((y₂ - y₁) / ε)
    rw [this]
    refine Q2.mem_ofB ?_
    simp [B.Mem, val, zval, hu.symm]

/-! ### Kind B: start on a level line of the second coordinate, `u₂ = w` -/

/-- Affine start box on `u₂ = w`: `u₁ = c − (r/2^p) δ`, `c = zval cneg m / 2^p`. The section
parameter is `s = −u₁`. -/
def segBoxL2 (p : ℕ) (w : ℤ) (cneg : Bool) (m r : ℕ) : AF2 :=
  ((⟨cneg, m, 0⟩, ⟨true, r, 0⟩), (B.ofInt p w, ⟨decide (w < 0), 0, 0⟩))

/-- Pair start on `u₂ = w`: `u₁` on the segment with divided difference `−1` (since `s = −u₁`),
`u₂ = w` with divided difference `0`. -/
def pairSegQL2 (p : ℕ) (w : ℤ) (cneg : Bool) (m r : ℕ) : KQ2 :=
  ((Q2.ofAF (⟨cneg, m, 0⟩, ⟨true, r, 0⟩), Q2.ofB ⟨true, 2 ^ p, 0⟩), (Q2.ofB (B.ofInt p w), Q2.z))

/-- Every start point `(−y, w)` with `y` in the parameter segment lies in the start box. -/
theorem mem_segBoxL2 {p : ℕ} {w : ℤ} {cneg : Bool} {m r : ℕ} (hr : 0 < r) {y : ℝ}
    (hy : y ∈ Icc (-(((zval cneg m : ℤ) : ℝ) / 2 ^ p) - (r : ℝ) / 2 ^ p)
      (-(((zval cneg m : ℤ) : ℝ) / 2 ^ p) + (r : ℝ) / 2 ^ p)) :
    ∃ δ : ℝ, |δ| ≤ 1 ∧ AF.Mem2 p δ (segBoxL2 p w cneg m r) (-y, (w : ℝ)) := by
  have hu : (0 : ℝ) < 2 ^ p := by positivity
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  set ρ : ℝ := (r : ℝ) / 2 ^ p
  set c : ℝ := ((zval cneg m : ℤ) : ℝ) / 2 ^ p
  have hρ : 0 < ρ := by positivity
  refine ⟨(c + y) / ρ, ?_, ⟨-ρ, ?_, ?_⟩, ⟨0, ?_, ?_⟩⟩
  · rw [abs_div, abs_of_pos hρ, div_le_one hρ, abs_le]
    constructor <;> linarith [hy.1, hy.2]
  · simp [B.Mem, segBoxL2, val, zval, ρ, neg_div]
  · simp only [B.Mem, segBoxL2, val]
    rw [show -y - -ρ * ((c + y) / ρ) = c by field_simp; ring]
    simp [c]
  · have hz : ∀ s : Bool, zval s 0 = 0 := by intro s; cases s <;> rfl
    simp [segBoxL2, B.Mem, val, hz]
  · simpa [segBoxL2] using B.mem_ofInt p w

/-- The pair start encloses `(−y₁, w)`, `(−y₂, w)`, with `ε = y₂ − y₁`. -/
theorem pmem_pairSegQL2 {p : ℕ} {w : ℤ} {cneg : Bool} {m r : ℕ} {δ η ε y₁ y₂ : ℝ}
    (hε : ε = y₂ - y₁) (hε0 : ε ≠ 0)
    (hX : AF.Mem2 p δ (segBoxL2 p w cneg m r) (-((y₁ + y₂) / 2), (w : ℝ))) :
    PMemQ p δ η ε (pairSegQL2 p w cneg m r) (-y₁, (w : ℝ)) (-y₂, (w : ℝ)) := by
  have hu : (0 : ℝ) ≠ 2 ^ p := (by positivity : (0 : ℝ) < 2 ^ p).ne
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : (-y₁ + -y₂) / 2 = -((y₁ + y₂) / 2) := by ring
    simp only [pairSegQL2]
    rw [this]
    exact Q2.mem_ofAF hX.1
  · have : (-y₂ - -y₁) / ε = -1 := by
      rw [show -y₂ - -y₁ = -ε by rw [hε]; ring, neg_div, div_self hε0]
    simp only [pairSegQL2]
    rw [this]
    refine Q2.mem_ofB ?_
    simp [B.Mem, val, zval, hu.symm]
  · have : ((w : ℝ) + w) / 2 = w := by ring
    simp only [pairSegQL2]
    rw [this]
    exact Q2.mem_ofB (B.mem_ofInt p w)
  · simp only [pairSegQL2, sub_self, zero_div]
    exact Q2.mem_z p δ η

end H16Num
