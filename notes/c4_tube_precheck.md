# Cycle 4: full leg data (legs 1–9) and tube pre-check

Status: Tue Nov 24 2026, ~05:45 PST. Everything here is untrusted Python (stdlib only, deterministic). No Lean
files were emitted (the format will follow the Mac's plan). Nothing was pushed from the Linux machine.

## 1. Leg data for legs 1 and 5–9

Command: `python3 cert/gen_m6_c4.py emit LEG --nolean` for LEG = 1, 5, 6, 7, 8, 9. The output is
`cert/m6_c4_leg{n}.jsonl`, in the same format as legs 2–4. The leg 2–4 files were not regenerated, and their
sha256 is unchanged (`1ba85e55…`, `c96292d9…`, `74bc89cb…`).

**Change in the generator: the tube test is now part of step admissibility** (`--tubefuel 2`, the default).
In the first run, 4 E boxes of leg 7 (large boxes, about 1.7 × 1.7, at x ≈ 4–10, y ≈ 0–2) failed the fuel-2
W₁ check (they pass with fuel 3). A step is now accepted only if W₁ < 0 holds on its E box with the emulated
Lean checker (fuel 2). This changes only leg 7 (45 → 46 steps on the box run and on each endpoint run). Every
other leg had all its boxes passing already, so its steps are identical. A fresh regeneration of legs 2–4 gives
the same records. The only difference is the provenance text in the header (`input_src`), because the leg 1
file now exists. The stored leg 2–4 files were left untouched. `cert/m6_c4_c0.json` was refreshed with the new
rule (only leg 7's endpoint step count and I_7 onward changed).

| leg | κ | steps box / ep lo / ep hi / pair | slope [m, M] | image I_n |
|---|---|---|---|---|
| 1 | 32 | 57 / 57 / 57 / 57 | [23.1646, 43.0523] | [−0.9758376311, −0.9757715221] |
| 2 | 256 | 38 / 38 / 38 / 38 | [2.90134, 2.99321] | [−4.379416468, −4.379221624] |
| 3 | 2048 | 67 / 67 / 67 / 67 | [3.44832, 3.46734] | [−12.44218169, −12.44150795] |
| 4 | 8192 | 171 / 172 / 172 / 171 | [−31.0831, −31.0778] | [170.3724441, 170.3933843] |
| 5 | 8192 | 161 / 163 / 163 / 161 | [0.205377, 0.205504] | [37.84767727, 37.85197922] |
| 6 | 2048 | 59 / 60 / 60 / 59 | [0.455031, 0.455366] | [25.01434029, 25.01629853] |
| 7 | 1024 | 46 / 46 / 46 / 46 | [−0.00594679, −0.00594482] | [0.3784917584, 0.3785034017] |
| 8 | 128 | 30 / 30 / 30 / 30 | [0.0287203, 0.0287205] | [0.1121195437, 0.1121198781] |
| 9 | 32 | 61 / 61 / 61 / 61 | [6.99713e-4, 6.99713e-4] | [0.04442714198, 0.04442714221] |

Slopes are in the original coordinates (x on S1, S2, S3, S5, S6; y on S0, S4, S7, S8). Leg 1 uses one pair
segment here (ratio 1.86, sign-definite).

**Closure checks (all pass):**
* Leg 1's input is exactly the bracket [0.0444261, 0.0444281].
* The image of leg n is exactly the input of leg n+1 for n = 1..8 (exact rationals; the generator asserts this
  and an independent re-check confirms it).
* I_9 = [0.044427141977, 0.044427142211] ⊂ (a, b): **P(a) − a ≥ 1.042e-6 and b − P(b) ≥ 9.58e-7**.
* Slope signs (+, +, +, −, +, +, −, +, +), product positive. With the S4, S5, S6 orientation flips all nine
  factors are positive and the magnitudes are unchanged.
* **∏ mᵢ = 8.0412e-5 and ∏ Mᵢ = 1.5532e-4** (true P′ ≈ 1.17e-4). So m > 0 and M < 1.
* The sum of the F-time lower bounds is 4.678.
* Rerun: generating legs 1 and 5–9 a second time gives byte-identical jsonl.

## 2. Tube pre-check (`cert/c4_tube_precheck.py`)

Rerun: `python3 cert/c4_tube_precheck.py [--json OUT]` (0.1 s; deterministic, two runs are byte-identical).

**What it checks**, on every a-priori box E of each leg's whole-input C0 run (all steps plus the crossing step,
690 boxes):
* **Coordinates.** Each box is mapped back to ORIGINAL coordinates by undoing the leg's signed permutation (an
  exact ball negation and swap). E is a set of positions, so the κ time scaling does not change it.
* **W₁ < 0.** W₁ q = q.1·G q − (q.2 − 1)·F q (centre (0,1), sign −1), computed as in afftube_spec.md §2.1–2.2:
  `wcB p (yzQB p) 0 1`, fieldB in QF.field term order, `wSignRec` with fuel 2 (B.halves 4-way split,
  recursive). The ball operations are copied from Num/Ball.lean (add, neg, sub, mul, ofInt, ofRat).
* **κ invariance.** The same test with the κ-scaled field (coefficients `B.ofRat n (d·κ)`) gives the same
  pass/fail on every box (0 disagreements). This confirms that the sign of W₁ does not depend on the positive
  time scaling.
* **legWinOK.** x_hi < 0 or x_lo > 0 or y_lo ≥ 1 or y_hi ≤ 0.
* **x = 0 condition of arc_W1_of_boxes.** If x_lo ≤ 0 ≤ x_hi, then y_lo > 0.

The margin is −(upper end of the W₁ ball) on the worst leaf. The relative margin is that divided by |W₁| at the
box centre, which shows how close the ball test is to failing.

| leg | boxes | split (depth 2) | W₁ fails | min W₁ margin (step, F-time) | min relative margin (step) | legWinOK pass/fail | x=0 boxes / violations |
|---|---|---|---|---|---|---|---|
| 1 | 57 | 1 (0) | 0 | 2.99e-2 (18, t = 0.3513) | 0.335 (54) | 54 / **3** | 3 / 0 |
| 2 | 38 | 22 (10) | 0 | 0.612 (32, t = 1.9693) | **0.0007** (32) | 38 / 0 | 0 / 0 |
| 3 | 67 | 35 (6) | 0 | 38.2 (15, t = 1.9745) | 0.011 (42) | 67 / 0 | 0 / 0 |
| 4 | 171 | 0 | 0 | 1.59e4 (12) | 0.178 (12) | 171 / 0 | 1 / 0 |
| 5 | 161 | 0 | 0 | 1.40e6 (160) | 0.882 (153) | 161 / 0 | 3 / 0 |
| 6 | 59 | 0 | 0 | 7.06e4 (56) | 0.603 (56) | 59 / 0 | 0 / 0 |
| 7 | 46 | 25 (15) | 0 | 6.76 (35, t = 2.0001) | 0.0072 (27) | 46 / 0 | 0 / 0 |
| 8 | 30 | 12 (2) | 0 | 0.189 (29, t = 2.0820) | 0.017 (29) | 30 / 0 | 0 / 0 |
| 9 | 61 | 0 | 0 | **7.52e-3** (60 = crossing step) | 0.190 (60) | 60 / **1** | 1 / 0 |
| **all** | **690** | **95 (33)** | **0** | | | **686 / 4** | **8 / 0** |

(Times are global F-time from the start of leg 1. Leg n starts at the sum of the earlier legs' chain times.)

### Highest-risk points of cycle 4
* **Relative (the ball test barely passes): leg 2, step 32**, t ∈ [1.96928, 1.97017], box x ∈ [−4.206, −2.724],
  y ∈ [6.322, 7.805]. W₁(centre) = −878.7, and the worst depth-2 leaf has upper bound −0.612 (0.07% of |W₁|).
  It passes only at the last fuel level. Leg 7 step 27 (x ≈ 11–12.8, y ≈ 1.1–2.7, 0.7%) and leg 3 step 42
  (1.1%) come next. Cause: the E boxes on these legs are large (about 1.5 on a side). If the Lean evaluation
  differs from the emulation in any detail, these are the boxes that fail first. Cheap mitigations: fuel 3 for
  cycle 4, or regenerate legs 2, 3 and 7 with a stricter step test (fuel 1 or a size cap). That would change the
  bytes of leg 2 and 3, so I have not done it.
* **Absolute (smallest |W₁| bound): leg 9, the final crossing step (step 60)**, t ∈ [4.49389, 4.72933] global
  (leg-local [2.40002, 2.63545]). Box x ∈ [−0.00952, 0.02527], y ∈ [0.02708, 0.06187], upper bound −7.52e-3
  (relative 0.19, no split needed). Near the bracket |F| ≈ 0.04, so W₁ is small in absolute terms. This box also
  touches W (below).

### Boxes that touch W = {0}×(0,1) (legWinOK fails on purpose; handle in legs 1 and 9)
| leg | step | F-time interval | x range | y range |
|---|---|---|---|---|
| 1 | 0 | [0, 4.959e-5] | [−2.21e-6, 2.21e-6] | [0.0444239, 0.0444303] |
| 1 | 1 | [4.959e-5, 1.2875e-4] | [−5.63e-6, 1.42e-6] | [0.0444226, 0.0444316] |
| 1 | 2 | [1.2875e-4, 2.5511e-4] | [−1.11e-5, 1.67e-7] | [0.0444205, 0.0444337] |
| 9 | 60 (crossing step) | global [4.49389, 4.72933], leg-local [2.40002, 2.63545] | [−0.00952, 0.02527] | [0.02708, 0.06187] |

These are exactly the start of leg 1 (the orbit leaves x = 0 with ẋ < 0; the existing x-decreasing avoidB clause
covers it, as in cycles 1–3) and the return crossing of leg 9 (ACross / CrossLevel covers it). No other box in the
cycle touches W.

### x = 0 condition
8 boxes have 0 in their x-range: leg 1 steps 0–2 (y ≈ 0.0444), leg 4's crossing at the top (y ≈ 170), 3 boxes at
the start of leg 5 (y ≈ 170) and leg 9's crossing step (y ≥ 0.027). All have y_lo > 0. **No violations.**

## 3. Sizes
jsonl: leg1 191 748 B, leg5 564 275 B, leg6 206 870 B, leg7 163 571 B, leg8 101 138 B, leg9 199 969 B (all far
below 25 MB). Script 7.6 KB.
