# winGenB: what the Lean window check computes (for the generator's emulation)

Status: Tue Nov 24 2026. Lean: `lean/Hilbert16/Ode/Pair2Leg.lean` (`winGenB`, `winGenB_sound`), on a
private branch. Measured with Lean `#eval` on the data of a private branch, at a private commit.

## Result

With the generator's **exact** literals `mn`, `Mn` (over `MD = 10^24`) and the generator's `R` widened
outward by `10^-30`, `winGenB` is **true on all 9 legs**. The pre-check of
`notes/c4_windowgen_precheck.md` §3 predicted failure on legs 1–8 because it emulates a different formula
(one ball `Rb` covering `[Rl, Rh]`). Nothing needs regenerating for this.

## The exact computation (p = 128, all ops from Num/Ball.lean)

```lean
def winGenB (p) (QB) (D1 D2 : B) (X : B × B) (Rln Rhn : ℤ) (Rld Rhd : ℕ) (mn Mn : ℤ) (md Md : ℕ) :=
  let F  := fieldB p QB X                  -- QF.field term order (AffTube.lean)
  let Rl := B.ofRat p Rln Rld              -- ⟨decide (n < 0), ⌊|n|·2^p / d⌋, 1⟩
  let Rh := B.ofRat p Rhn Rhd
  F.1.negB                                 -- F1 < 0 on X
  && (B.sub (B.mul p Rh F.1) F.2).negB     -- Rh·F1 − F2 < 0   (strict)
  && (B.sub F.2 (B.mul p Rl F.1)).negB     -- F2 − Rl·F1 < 0   (strict)
  && (B.sub D2 (B.mul p Rl D1)).geRatB p mn md && (B.sub D2 (B.mul p Rh D1)).geRatB p mn md
  && (B.sub D2 (B.mul p Rl D1)).leRatB p Mn Md && (B.sub D2 (B.mul p Rh D1)).leRatB p Mn Md
```

Why the exact literals pass:

1. **No ball for the whole interval `[Rl, Rh]`.** `d₂ − ρ d₁` is affine in `ρ`, so it is checked at the two
   ends `ρ = Rl` and `ρ = Rh` separately, each with a ball of radius **1 ulp** (`ofRat`). The radius of
   `D2 − Rl·D1` is then `r(D2) + |Rl|·r(D1) + r(D1)·1ulp + 2 ulps`. That is the generator's corner
   (min/max) interval up to a few ulps. With `Rb` of radius `(Rh − Rl)/2`, the product adds
   `r(Rb)·|c(D1)|`, which is the excess the pre-check reports.
2. **`R` may be any rational.** `R` is not certified data. It is a parameter of the check, used only
   through `ofRat` (which encloses `n/d` exactly). I used `Rln = ⌊Rl·10^30⌋ − 1`, `Rhn = ⌈Rh·10^30⌉ + 1`,
   `Rld = Rhd = 10^30`, with `Rl, Rh` the generator's exact `hull(F2)/hull(F1)`. The two R-checks are
   **strict** (`negB`), and the generator's `R` is attained at the corners, so it needs this margin.
3. **The margin of `mn`/`Mn`.** They are rounded outward to `10^-24`; the ball excess is about `10^-36`,
   and the `10^-30` widening of `R` moves `d₂ − ρ d₁` by about `10^-30·|d₁|`.

## Recommendation for the emitted files

Emulate `winGenB` exactly as above. Then choose `mn := ⌊min(lo V_l, lo V_h)·MD⌋`,
`Mn := ⌈max(hi V_l, hi V_h)·MD⌉` with `V_x = B.sub D2 (B.mul p R_x D1)` (lo/hi of a ball through
`toFI`, as `geRatB`/`leRatB` do), and emit `c4L{n}D0_R` and `c4L{n}D0_win` (see `notes/c4_formats.md`).
Then the literals are, by construction, the bounds the Lean checker certifies, and no leg can fail on
rounding. The current exact literals also pass on all 9 legs, so either choice is fine. The ball-derived
one is safer.
