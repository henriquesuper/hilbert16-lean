import Hilbert16.ShiFamily
import Hilbert16.Taylor

/-!
# Second-order Taylor step for the Shi family, checked in Lean

First concrete use of `taylor_chain_bounds`: along any integral curve of a
Shi-family field, `x'' = (∂ₓP)·P + (∂ᵧP)·Q`; bounding `x''` on an a-priori
box with rational interval arithmetic gives an order-2 enclosure of `x(t)`
with remainder `[m, M]·t²/2`.  For the Yu–Zeng orbit through
`(0, 341/100000)` this pins `x(1/20)` into an interval of width
`≈ 1.5·10⁻⁶`, about 34 times narrower than the Euler box.  No `sorry`.
-/

open Set

/-- `x''` along the flow of the Shi family, as a function of the point. -/
noncomputable def shiD2x (δ ε l : ℝ) (p : ℝ × ℝ) : ℝ :=
  (l - 20 * p.1 + (5 + δ) * p.2) * ((shiFamily δ ε l).toFun p).1 +
    (-1 + (5 + δ) * p.1 + 2 * p.2) * ((shiFamily δ ε l).toFun p).2

theorem shiFamily_hasDerivAt_field_fst {δ ε l : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsIntegralCurve γ (aut (shiFamily δ ε l).toFun)) (t : ℝ) :
    HasDerivAt (fun s => ((shiFamily δ ε l).toFun (γ s)).1) (shiD2x δ ε l (γ t)) t := by
  have hd : HasDerivAt γ ((shiFamily δ ε l).toFun (γ t)) t := hγ t
  have hx : HasDerivAt (fun s => (γ s).1) ((shiFamily δ ε l).toFun (γ t)).1 t := hd.fst
  have hy : HasDerivAt (fun s => (γ s).2) ((shiFamily δ ε l).toFun (γ t)).2 t := hd.snd
  have h := ((((hx.const_mul l).sub hy).sub ((hx.mul hx).const_mul 10)).add
    ((hx.mul hy).const_mul (5 + δ))).add (hy.mul hy)
  have hfun : (fun s => ((shiFamily δ ε l).toFun (γ s)).1) = fun s =>
      l * (γ s).1 - (γ s).2 - 10 * ((γ s).1 * (γ s).1) + (5 + δ) * ((γ s).1 * (γ s).2) +
        (γ s).2 * (γ s).2 := by
    funext s; rw [shiFamily_toFun]
  rw [hfun]
  convert h using 1
  unfold shiD2x
  ring

/-- **Order-2 Taylor enclosure of `x(t)`** along a Shi-family orbit. -/
theorem shiFamily_taylor2_fst {δ ε l : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsIntegralCurve γ (aut (shiFamily δ ε l).toFun)) {h m M : ℝ}
    (hb : ∀ t ∈ Icc 0 h, m ≤ shiD2x δ ε l (γ t) ∧ shiD2x δ ε l (γ t) ≤ M) :
    ∀ t ∈ Icc 0 h,
      (γ 0).1 + t * ((shiFamily δ ε l).toFun (γ 0)).1 + m * (t ^ 2 / 2) ≤ (γ t).1 ∧
      (γ t).1 ≤ (γ 0).1 + t * ((shiFamily δ ε l).toFun (γ 0)).1 + M * (t ^ 2 / 2) := by
  let D : ℕ → ℝ → ℝ := fun k => match k with
    | 0 => fun s => (γ s).1
    | 1 => fun s => ((shiFamily δ ε l).toFun (γ s)).1
    | _ => fun s => shiD2x δ ε l (γ s)
  have hD : ∀ k ≤ 1, ∀ t, HasDerivAt (D k) (D (k + 1) t) t := by
    intro k hk t
    interval_cases k
    · exact (hγ t).fst
    · exact shiFamily_hasDerivAt_field_fst hγ t
  have key := taylor_chain_bounds 1 D hD hb
  intro t ht
  obtain ⟨h1, h2⟩ := key t ht
  have hp : chainPoly D 1 t = (γ 0).1 + t * ((shiFamily δ ε l).toFun (γ 0)).1 := by
    simp [chainPoly, Finset.sum_range_succ, D, mul_comm]
  have hf : ((1 + 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hp, hf] at h1 h2
  exact ⟨h1, h2⟩

/-! ### Interval extension of `x''` -/

/-- Interval extension of `shiD2x` for rational parameters. -/
def shiD2xI (δ ε l : ℚ) (X Y : QI) : QI :=
  (QI.pt l - QI.pt 20 * X + QI.pt (5 + δ) * Y) * shiFxI δ l X Y +
    (QI.pt (-1) + QI.pt (5 + δ) * X + QI.pt 2 * Y) * shiFyI δ ε X Y

theorem shiD2x_mem (δ ε l : ℚ) {p : ℝ × ℝ} {X Y : QI}
    (hx : QI.Mem p.1 X) (hy : QI.Mem p.2 Y) :
    QI.Mem (shiD2x δ ε l p) (shiD2xI δ ε l X Y) := by
  have hF1 := shiFamily_fst_mem δ ε l hx hy
  have hF2 := shiFamily_snd_mem δ ε l hx hy
  have h5 : ((5 + δ : ℚ) : ℝ) = 5 + (δ : ℝ) := by push_cast; ring
  have h20 : ((20 : ℚ) : ℝ) = 20 := by norm_num
  have h2 : ((2 : ℚ) : ℝ) = 2 := by norm_num
  have hm1 : ((-1 : ℚ) : ℝ) = -1 := by norm_num
  have A := QI.mem_add (QI.mem_sub (QI.mem_pt l) (QI.mem_mul (QI.mem_pt 20) hx))
    (QI.mem_mul (QI.mem_pt (5 + δ)) hy)
  have B := QI.mem_add (QI.mem_add (QI.mem_pt (-1)) (QI.mem_mul (QI.mem_pt (5 + δ)) hx))
    (QI.mem_mul (QI.mem_pt 2) hy)
  have := QI.mem_add (QI.mem_mul A hF1) (QI.mem_mul B hF2)
  rw [h5, h20, h2, hm1] at this
  simpa [shiD2xI, shiD2x] using this

/-! ### Concrete step: the Yu–Zeng orbit through `(0, 341/100000)` -/

/-- **Second-order step checked in Lean.**  For the Yu–Zeng orbit through
`(0, 341/100000)`,  `-0.00017024 ≤ x(1/20) ≤ -0.000168724`
(Euler alone gives only `[-0.000201, -0.000149]`). -/
theorem yuZeng_taylor2_step_341 {γ : ℝ → ℝ × ℝ}
    (hγ : IsIntegralCurve γ (aut yuZengSystem.toFun))
    (h0 : γ 0 = (0, 341 / 100000)) :
    (-133 / 781250 : ℝ) ≤ (γ (1 / 20)).1 ∧ (γ (1 / 20)).1 ≤ -42181 / 250000000 := by
  have hbox := yuZeng_box_341 hγ h0
  set I := shiD2xI yzδ yzε yzLam yzBox0X yzBox0Y
  have hb : ∀ t ∈ Icc (0 : ℝ) (1 / 20),
      (I.lo : ℝ) ≤ shiD2x yzδ yzε yzLam (γ t) ∧ shiD2x yzδ yzε yzLam (γ t) ≤ I.hi := by
    intro t ht
    obtain ⟨a, b, c, d⟩ := hbox t ht
    exact shiD2x_mem yzδ yzε yzLam ⟨a.le, b.le⟩ ⟨c.le, d.le⟩
  have key := shiFamily_taylor2_fst (δ := (yzδ : ℝ)) (ε := (yzε : ℝ)) (l := (yzLam : ℝ))
    hγ hb (1 / 20) ⟨by norm_num, le_rfl⟩
  rw [h0, shiFamily_toFun] at key
  have qlo : (-133 / 781250 : ℚ) ≤ 0 + 1 / 20 * (yzLam * 0 - 341 / 100000 - 10 * (0 * 0) +
      (5 + yzδ) * (0 * (341 / 100000)) + 341 / 100000 * (341 / 100000)) +
      I.lo * ((1 / 20) ^ 2 / 2) := by
    simp [I, shiD2xI, shiFxI, shiFyI, yzBox0X, yzBox0Y, yzδ, yzε, yzLam]; norm_num
  have qhi : 0 + 1 / 20 * (yzLam * 0 - 341 / 100000 - 10 * (0 * 0) +
      (5 + yzδ) * (0 * (341 / 100000)) + 341 / 100000 * (341 / 100000)) +
      I.hi * ((1 / 20) ^ 2 / 2) ≤ (-42181 / 250000000 : ℚ) := by
    simp [I, shiD2xI, shiFxI, shiFyI, yzBox0X, yzBox0Y, yzδ, yzε, yzLam]; norm_num
  have rlo := (Rat.cast_le (K := ℝ)).mpr qlo
  have rhi := (Rat.cast_le (K := ℝ)).mpr qhi
  push_cast at rlo rhi
  simp only at key
  constructor <;> linarith [key.1, key.2]
