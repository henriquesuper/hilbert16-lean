# hilbert16-lean

[Português](README.pt-BR.md)

**A Lean 4 proof, checked by Lean's kernel, that H(2) ≥ 4**

[![Lean v4.37.0-rc1](https://img.shields.io/badge/Lean-v4.37.0--rc1-blue)](lean/lean-toolchain) [![Mathlib a495318](https://img.shields.io/badge/Mathlib-a495318-blue)](lean/lake-manifest.json) [![axioms: propext, Classical.choice, Quot.sound](https://img.shields.io/badge/axioms-propext%2C%20Classical.choice%2C%20Quot.sound-blue)](cert/axiom_audit_m8.txt) [![external checkers: 7 accepted](https://img.shields.io/badge/external%20checkers-7%20accepted-brightgreen)](notes/VERIFICATION.md) [![specialist review: pending](https://img.shields.io/badge/specialist%20review-pending-orange)](#what-is-still-pending) [![proof written by: AI agents](https://img.shields.io/badge/proof%20written%20by-AI%20agents-lightgrey)](AI_CONTRIBUTIONS.md) [![license: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24703212.svg)](https://doi.org/10.5281/zenodo.24703212)

Here $H(n)$ is the Hilbert number: the largest number of limit cycles (isolated closed orbits)
that a polynomial vector field in the plane of degree at most $n$ can have. The definition allows
the value $\infty$. $H(2) \ge 4$ says that there is a quadratic field with at least four.

> [!IMPORTANT]
> **This is a computer-checked proof of a known lower bound.** It is not H(2) = 4, and it is not a
> solution of Hilbert's 16th problem.

The second part of Hilbert's 16th problem asks for the maximum number and relative position of
the limit cycles of a planar polynomial vector field of degree n. The Hilbert number is

```math
H(n) = \sup \{\, \text{number of limit cycles of } F \;:\; F \text{ a planar polynomial vector field},\ \deg\, F \le n \,\} \in ℕ \cup \{\infty\}.
```

Until October 2026 it was not known whether H(2) is finite. On 6 October 2026 OpenAI released a
manuscript claiming that H(n) is finite for every n. Its Lean formalization covers only a special
case, the quintic Liénard systems x' = y − F(x), y' = −x with deg F ≤ 5 (at most two limit cycles,
and exactly two for some F); as far as we know (December 2026), the general claim has not been
independently verified. The lower bound H(2) ≥ 4 has been known since 1979–1980 (Chen and Wang;
Shi). This repository contains a proof of that lower bound that is checked by the Lean kernel.

> [!NOTE]
> **Status:** this formal artifact is released before the paper, which will follow. The definitions
> await qualified human review.

Repository: <https://github.com/henriquesuper/hilbert16-lean>. Every file is under the Apache 2.0
licence in [`LICENSE`](LICENSE). Generated files, such as the certificate modules written by the
generators in `cert/`, carry no copyright header; they are covered by `LICENSE` like the rest of
the repository.
Eight files keep their original header, "Hilbert16 project", so that their recorded hashes and
the accepted runs still match: the three frozen sanity statements in `cert/sanity_frozen/`, their
three counterparts in `lean/Hilbert16/Sanity/` and the two challenge files in `lean/Challenge/`.
Some source comments refer to working notes that are not part of this release.

## At a glance

| Claim | Evidence | Limits |
|---|---|---|
| `4 ≤ HilbertNumber 2`, with no `sorry` and no axiom beyond `propext`, `Classical.choice` and `Quot.sound` | Lean's kernel; seven external checkers accepted the final export; Comparator found the statements equal to those of a separately written challenge | A known lower bound, not H(2) = 4; the definitions and final statements await qualified human review; the challenge is not fully independent of the proof |
| The same lower bound under three other definitions of a limit cycle: OpenAI's (equivalent for every field), Perko's (an α- or ω-limit of another trajectory), and isolation from every periodic orbit that meets a neighbourhood | Lean's kernel; all seven external checkers accepted the robust export (Mac and Linux) | These definitions are in this repository too, and await the same review; there is no Comparator challenge for them |

```mermaid
flowchart TD
  subgraph R["Must be read and reviewed by hand"]
    A["Definitions<br>Basic.lean, yuZengSystem"]
    S["Final statements<br>YuZengFinal.lean"]
    O["Other definitions of a limit cycle<br>Robust/ (v1.1.0)"]
  end
  subgraph U["Untrusted"]
    P["Python generators<br>cert/"] --> L["Certificate data<br>dyadic balls as Lean literals"]
  end
  subgraph K["Checked by machine"]
    C["Lean kernel<br>lake build, decide +kernel"] --> D["NDJSON export<br>leanexport"]
    D --> E["External checkers<br>con-ron, con-leche, nanoda,<br>leanchecker, leanchecker-paranoid,<br>lean4lean, lake check"]
    D --> F["lake comparator"]
  end
  A --> C
  S --> C
  O --> C
  L --> C
  G["Comparator challenges<br>lean/Challenge/"] --> F
  H["Qualified human review<br>pending"] -.-> R
  classDef read fill:#EEEDFE,stroke:#534AB7,color:#26215C
  classDef untrusted fill:#FAEEDA,stroke:#854F0B,color:#412402
  classDef checked fill:#E1F5EE,stroke:#0F6E56,color:#04342C
  classDef pending fill:#F1EFE8,stroke:#5F5E5A,color:#2C2C2A,stroke-dasharray:4 3
  class A,S,O read
  class P,L untrusted
  class C,D,E,F checked
  class H pending
```

## Contents

- [What is proved in Lean](#what-is-proved-in-lean)
- [Related work](#related-work)
- [What has been checked, and by whom](#what-has-been-checked-and-by-whom)
- [What is still pending](#what-is-still-pending)
- [How to check it yourself](#how-to-check-it-yourself)

## What is proved in Lean

The Lean project in `lean/` proves the following. It uses Lean 4.37.0-rc1, a release candidate,
and the Mathlib revision pinned in `lean/lake-manifest.json`. There is no `sorry`, no
`native_decide` and no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

```lean
theorem four_le_hilbertNumber_two : 4 ≤ HilbertNumber 2
theorem yuZeng_numLimitCycles_ge_four : 4 ≤ yuZengSystem.numLimitCycles
theorem yuZeng_four_distinct_limitCycles :
    ∃ γ : Fin 4 → ℝ → ℝ × ℝ, ∃ T : Fin 4 → ℝ,
      (∀ i, yuZengSystem.IsLimitCycle (γ i) (T i)) ∧
      Pairwise (fun i j => range (γ i) ≠ range (γ j))
```

All three are in `lean/Hilbert16/YuZengFinal.lean`.

In the public tree, `sorry` appears by design only in the Comparator challenges (`lean/Challenge/`),
the toy controls (`cert/negctl/toy/`) and the frozen sanity statements (`cert/sanity_frozen/`).

**The system.** `yuZengSystem` is the quadratic field

```math
\begin{aligned}
\dot x &= \lambda x - y - 10x^2 + (5+\delta)\,xy + y^2,\\
\dot y &= x + x^2 + (-25 + 8\varepsilon - 9\delta)\,xy,
\end{aligned}
```

with δ = −1/10, ε = −1/1000 and λ = −1/50 000 000. The family and these parameter values are taken
from eqs. (10) and (13) of Yu–Zeng (arXiv:2002.09987). Ricky Alves checked by hand on 2026-11-29
that these coefficients and parameters match eqs. (10) and (13) of the paper. It is **not** Shi's
1980 system. So the theorem is not a formalization of Shi's theorem or of the Galias–Tucker proof:
it is a different computer-assisted proof that H(2) ≥ 4.

**The definitions it rests on** (`lean/Hilbert16/Basic.lean`). Anyone who wants to trust the
statement has to read these:
- a periodic orbit with period `T`:
  - `0 < T`;
  - a global integral curve `γ` of the field;
  - `γ T = γ 0`, and `γ t ≠ γ 0` for `0 < t < T`.

  It follows that `γ` repeats with period `T` for all time, as one of the sanity theorems proves;
- a limit cycle: a periodic orbit with an open neighbourhood of its image such that every periodic
  orbit whose image lies in that neighbourhood has the same image;
- `numLimitCycles`: the number of distinct images of limit cycles, in `ℕ∞`;
- `HilbertNumber n`: the supremum of `numLimitCycles` over polynomial fields of degree ≤ n. It is
  in `ℕ∞` because finiteness has not been established.

**Sanity theorems for the definitions** (`lean/Hilbert16/Sanity/`). Nineteen small theorems test
the definitions. They are outside the closure of the final theorem and are proved with the same
three axioms. Some examples:
- a periodic orbit repeats for all time;
- the linear centre ẋ = −y, ẏ = x has no limit cycle;
- `HilbertNumber 0 = 0`, and `HilbertNumber` is monotone;
- `yuZengSystem` has the explicit form above and degree 2;
- a cubic field with exactly one limit cycle has `numLimitCycles = 1`.

They test some properties of the definitions, not all of them. The sanity statements were
drafted by Fable (Claude Fable 5.2, an AI reviewer), which wrote neither the definitions nor the
proof.

**Other definitions of a limit cycle** (`lean/Hilbert16/Robust/`, new in v1.1.0). Textbooks define
a limit cycle in more than one way. The bound also holds under each of the following, with the same
three axioms:
- OpenAI's QuinticLienard challenge (openai/math, commit `3344da5`). The set of limit cycles and
  their number are the same as ours, for every planar polynomial field
  (`OpenAIDefinitionEquivalence.limitCycleSet_eq`, `numLimitCycles_eq`).
- Perko, *Differential Equations and Dynamical Systems*, 3rd ed., §3.3, Definition 2: a periodic
  orbit that is the α- or ω-limit set of another trajectory. Cycles 1 and 3 are α-limits, and
  cycles 2 and 4 are ω-limits (`yuZengFourPerkoCycles`, `four_le_numPerkoLimitCycles`).
- Isolation from every periodic orbit that *meets* a neighbourhood, not only from those contained in
  it. The easy direction holds for every field (`MeetsImpliesContains.isLimitCycle_of_meets`), and
  both directions hold for the four cycles (`yuZengFourMeetsCycles`, `four_le_numMeetsLimitCycles`).
  For every C¹ planar field, the converse follows from Dumortier, Llibre and Artés (2006),
  Proposition 1.22; that general converse is not formalized.

The target statements for Perko's definition and for the "meets" form were fixed in separate files
before their proofs were written, and they are frozen in `cert/robust_frozen/`.

**Controls and mutants** (`lean/Hilbert16/Sanity/`, new in v1.1.0). These files test whether the
sanity theorems would catch plausible mistakes in the definitions:
- **Eight mutants:** each changes exactly one clause, and a theorem shows that a sanity statement
  becomes false under it.
- **A same-period control,** which closes the gap noted in v1.0: an isolation clause restricted to
  orbits of the same period.
- **A sink and an attracting circle,** which test the primitive-return clause and the count by
  image.

Three plausible mistakes are not caught by any test: counting an infinite set as zero, counting only
fields of degree exactly n, and changing the degree convention. None of them can make a false lower
bound provable.

**How the proof goes.** The proof is organized around `YuZengCertificate'`
(`lean/Hilbert16/YuZengTarget.lean`). This asks for four local Poincaré maps on the window
`{0} × (0, 1)`. The four brackets are intervals of the `y` coordinate on that window:

    [34525, 34545]·10⁻⁷,  [58762, 58782]·10⁻⁷,  [30561, 30581]·10⁻⁶,  [444261, 444281]·10⁻⁷.

Each map `P` is the first-return map of the window, in the `y` coordinate. Each comes with a
`BracketCert`:
- a sign change of `P − id`;
- divided-difference bounds;
- a lower bound on the return time;
- an isolation tube.

The certificate is proved as `yuZengCertificate'_holds`, from `H16Num.yzC1_bracketCert`, …,
`H16Num.yzC4_bracketCert`. The final theorem applies `four_le_hilbertNumber_two_of_cert`
(`lean/Hilbert16/YuZengMain.lean`) to it.

Untrusted Python generators (`cert/`) do the numerical work. They emit dyadic ball data as Lean
literals. Lean checkers, proved sound once, re-check this data in the kernel with
`decide +kernel`. In order, they check:
- certified Taylor steps;
- affine and order-2 pair forms;
- level crossings;
- divided differences;
- window avoidance (the orbit does not meet the window before its return);
- the angular tube.

Cycle 4 is checked in nine legs, through eight intermediate sections. The orbit goes out through
`y = 1, 10, 50`, crosses `x = 0` at the top, and comes back through `y = 50, 10` and `x = 4, 1`.
Quantitative corollaries for cycle 4 are in `lean/Hilbert16/Ode/YuZengC4Bounds.lean`:
- `H16Num.yzC4_returnMap`: the return interval and the exact slope bounds;
- `H16Num.yzC4_returnMap_rounded`;
- `H16Num.yzC4_fixedPoint`: the fixed point is in an interval of width about 2·10⁻¹⁰, it is
  unique, and the cycle meets the window exactly there.

**An earlier route.** An earlier route through Shi's system was abandoned. The recorded reason for
moving to Yu and Zeng's parameters is that with the parameters of Shi's system as given by Galias
and Tucker (λ = −10⁻²⁰⁰, ε = −10⁻⁵²), floating-point computation loses precision. The earlier
certificate statement was also false. In the library, `not_oldShiPoincareCertificate`
(`lean/Hilbert16/OldShiCertificate.lean`) proves this for Shi's system, and
`lean/Hilbert16/PoincareFlaw.lean` proves the same for the first Yu–Zeng target. That route is not
part of this release.

## Related work

Qin and Sun (2026, arXiv:2610.12218) formalized in Lean explicit lower bounds for H(d) for high
degrees (d ≥ 31); the angular-crossing lemma in `lean/Hilbert16/Ode/Angular.lean` follows their
idea, with an independent proof.

Liu, Qin and Sun (2026, arXiv:2611.37789) prove that H(D) grows at least like a power of D with
exponent greater than 2: H(D) ≥ 343^(−2.221004) · D^2.221004 for every D ≥ 343. The paper is
accompanied by a Lean 4 formalization
(<https://github.com/AscendFoam/hilbert16-power-lower-bound-lean>), which we have not checked. Their
limit cycles are hyperbolic, and their isolation condition is the one used here: every periodic
orbit contained in a neighbourhood.

## What has been checked, and by whom

Five exports were checked. A verdict counts for a theorem only on an export that contains it.
- **The final export** is the closure of `four_le_hilbertNumber_two` alone (`leanexport`, NDJSON
  3.1.0):
  - 392 068 407 bytes and 87 000 declarations;
  - SHA-256 `521275ddfb85679da3ddd30a233daf8f59220c2f9e1d705f4737a80efec424e9`.

  **It was reproduced on two platforms**: from-scratch builds on macOS and on Linux gave the same
  file, byte for byte.
  - The two builds were of slightly different trees: the Linux tree was the earlier one, without
    the module of cycle-4 corollaries.
  - The closure of the final theorem is the same in both, up to one docstring line.
  - They share the toolchain and the Mathlib cache.

  This is cross-platform reproduction, not an independent implementation.
- **The solution export**, `solution.ndjson`, contains:
  - all three final theorems;
  - every declaration of the final export;
  - four primitive declarations of Lean's core library that the export lists explicitly
    (`Nat.lor`, `Nat.xor`, `String.mk` and an auxiliary of it).

  It has 87 006 declarations. SHA-256
  `9c3b653fe99434f3ea974be793adc5c0379b1cb5b38cccff17ec07ad3ef10b41`.
- **The sanity export**, `sanity.ndjson`, is the closure of the 19 sanity theorems:
  - 28 850 declarations;
  - SHA-256 `4756256df7d6d1020897a3433b8238f13420f368d04a9f903040e5dad4ca9231`.
- **The cycle-4 corollaries export**, `c4bounds.ndjson`, is the closure of
  `H16Num.yzC4_returnMap` and `H16Num.yzC4_fixedPoint`:
  - 61 117 declarations;
  - SHA-256 `881dbfd40ea13283badd0bc1db08ad4ca608016f79635a009ef46cf811f9b808`.
- **The robust export** is the closure of the 26 theorems listed in `cert/robust_names.txt`: the
  results under the other definitions, the controls and the mutants.
  - Size and hash: 399 079 173 bytes, 87 639 declarations, SHA-256
    `fb69941fbc1b3ebfd52ebaeb29036f49bf00ee7d6595e704f55e8c233f1f4747`. The Mac and Linux clean
    builds produced it byte for byte.
  - Verdicts: all seven external checkers accepted it. Six ran on the Mac; the sandboxed
    `lake check` ran on Linux. Details are in the verification record, §17.

  The main export is unchanged. It was rebuilt for v1.1.0, and it reproduced byte for byte
  (`521275dd…24e9`).

<details>
<summary>All checks: tool, export, platform and result</summary>

| check | on | where | result |
|---|---|---|---|
| `lake build Hilbert16`: Lean's kernel checks every proof, including the `decide +kernel` certificate checks | the library | Mac (clean reference build of the tree before the freeze, 575 modules) and Linux (from scratch, 575 modules of the slightly earlier tree) | all OK |
| `#print axioms` of the final theorems and the four bracket certificates (`lean/Hilbert16/AxiomAuditMain.lean`) | the library | Mac and Linux | only `propext`, `Classical.choice`, `Quot.sound` (`cert/axiom_audit_m8.txt`) |
| `#print axioms` of the 19 sanity theorems (`cert/sanity_axiom_audit.lean`) | the sanity modules | Mac | only `propext`, `Classical.choice`, `Quot.sound` (`cert/sanity_axiom_audit.txt`) |
| `cert/check_no_sorry.py --lean --tests`: the root import closure, the negative tests and the sanity modules have no `sorry`, `native_decide`, extra axiom, kernel switch or metaprogramming; every other committed module is listed and classified | the sources | Mac; for v1.1.0, Mac and Linux | OK |
| negative tests: deliberately wrong certificates are rejected (`lean/Hilbert16/Tests/`) | the library | Mac | done: cycles 1–3 (`NegativeC123`) and cycle 4 (`NegativeC4`) |
| `con-ron`, `con-leche` (`--verified`) | final export | Mac and Linux | **accepted**, 87 000 declarations. On Linux, con-ron ran alone with `--jobs=1`; con-leche ran on a separate cloud machine, on the export downloaded from Zenodo |
| `nanoda` (axiom whitelist enforced) | final export | Mac and Linux | **accepted**, rc 0, 88 981 declarations by its own count on both |
| `leanchecker`, `leanchecker-paranoid`, `lean4lean` (these do not check axioms, so they count only together with the axiom audit) | final export | Mac and Linux | **accepted**. On the Mac the exit status of `leanchecker-paranoid` was not observed; its success message was recorded. On Linux it exited with rc 0. |
| sandboxed `lake check --from-export` | final export | Linux | **accepted**, rc 0, `sandboxed=True` |
| `con-ron`, `con-leche` (`--verified`) | solution export | Mac | **accepted**, 87 006 declarations, rc 0 |
| `nanoda` | solution export | Mac | **accepted**, rc 0, 88 987 declarations by its own count |
| `lake comparator`: the three proved statements equal those of a separately written challenge (`lean/Challenge/YuZengChallenge.lean`); axiom check; kernel check in a sandbox | solution export | Linux | **accepted**, rc 0, `sandboxed=True` |
| `lake comparator` against a second challenge written against Mathlib only (`lean/Challenge/YuZengChallengeV3.lean`, a literal copy of the `Basic.lean` definitions) | solution export | Linux | **accepted**, rc 0, `sandboxed=True` |
| `con-leche` (`--verified`) | sanity export | Mac | **accepted**, 28 850 declarations, rc 0 |
| `nanoda` | sanity export | Mac | **accepted**, rc 0, 30 394 declarations by its own count |
| `con-ron`, `con-leche` (`--verified`) | cycle-4 corollaries export | Mac | **accepted**, 61 117 declarations, rc 0 |
| controls: `sorryAx` and a wrong proof are refused by `con-ron`, `con-leche`, `nanoda` and `lake check`; `leanchecker`, `leanchecker-paranoid` and `lean4lean` accept `sorryAx` | small control exports | Mac and Linux | done |
| Comparator controls (`cert/negctl/toy/` and two altered challenges): the correct toy solution is accepted; the toy solutions with `sorry` and with an extra axiom are refused at the axiom check; the toy solution of a different statement is refused at statement comparison; the real solution against a challenge with a changed ε (`neg_eps`) and against one claiming 5 instead of 4 (`neg_five`) is refused at statement comparison | toy exports; solution export | Linux, sandboxed | done: all six as expected, recorded with hashes |
| `lake build` of both default targets, `Hilbert16` and `Hilbert16Robust` (v1.1.0) | the library | Mac (clean build, 590 modules) and Linux (from scratch, 599 modules) | all OK |
| `cert/check_new_modules.sh`: each of the 23 v1.1.0 modules compiled with `-DwarningAsError=true` | the v1.1.0 modules | Mac | "ALL 23 OK" |
| `#print axioms` of the 26 v1.1.0 theorems (`cert/robust_axiom_audit.lean`) | the v1.1.0 modules | Mac | only `propext`, `Classical.choice`, `Quot.sound` (`cert/robust_axiom_audit.txt`) |
| `cert/check_robust_frozen.py`: the two target files, fixed before their proofs, and the five control and mutant files match their frozen copies | the v1.1.0 sources | Mac | all seven identical |
| `con-ron`, `con-leche` (`--verified`), `nanoda`, `leanchecker`, `leanchecker-paranoid`, `lean4lean` | robust export | Mac | **accepted**, rc 0 for all six; 87 639 declarations by `con-ron` and `con-leche` |
| sandboxed `lake check --from-export` | robust export | Linux | **accepted**, rc 0, `sandboxed=True` |
| **qualified human review** of the definitions (`Basic.lean`) and of the final statements | | | **pending** |

</details>

In summary:
- `four_le_hilbertNumber_two` was accepted on the final export by six external checkers on the
  Mac (`con-ron`, `con-leche`, `nanoda`, `leanchecker`, `leanchecker-paranoid`, `lean4lean`),
  and on Linux by sandboxed `lake check`, `leanchecker`, `leanchecker-paranoid`, `lean4lean`,
  `nanoda`, `con-ron` and `con-leche`.
- All three final theorems were accepted on the solution export by Comparator on Linux, against
  both challenges, and by `con-ron`, `con-leche` and `nanoda` on the Mac.
- The 19 sanity theorems were accepted on the sanity export by `nanoda` and `con-leche` on the Mac.
- The 26 theorems of v1.1.0 (`cert/robust_names.txt`) were accepted on the robust export by the six
  external checkers on the Mac and by sandboxed `lake check` on Linux.

**Arithmetic.** The checkers use three independent implementations of large-number arithmetic:
- GMP, through the Lean runtime;
- `num-bigint`, in nanoda;
- con-ron's own.

Each of the three final theorems was accepted by checkers from all three. Their agreement still
rests on Lean's logic, the three axioms, a faithful export of the intended theorem and definitions,
and correct execution on the verification hosts. The exports contain large literals: the final
export has 178 419 Nat literals, 161 464 of them above 2⁶³, the largest with 701 bits.

The declaration counts differ: the export has 87 000 records, `lean4lean` counts 86 997 and
`nanoda` 88 981 on the final export. The difference is in the unit of counting, not in what is
checked.

**The two kernels.** The exports were accepted by con-leche, a Lean kernel implementation with a
relative consistency proof, and by con-ron, a Rust port whose successful runs are related to
con-leche acceptance by one-directional partial-correctness refinement proofs via Aeneas, under
documented assumptions (not a high-assurance verification).

Details of every run: [verification record](notes/VERIFICATION.md).

> [!WARNING]
> **Limits.**
> - **The challenge is not fully independent of the proof.**
>   - It was written by GrokBot, an AI agent, which also wrote the definitions and part of the proof.
>     So it is not an independent check of authorship: it pins statements and coefficients.
>   - Its seven system definitions were copied from `ShiFamily.lean`, because Comparator compares
>     kernel terms.
>   - Its first statement follows a private, agent-written manuscript draft, whose version is not
>     recorded. Its other two statements follow a specification relayed by the project owner.
> - **Comparator pins the statements and coefficients. It does not show that the definitions in
>   `Basic.lean` mean what they should.**
> - **The sanity theorems and the mutation tests do not settle this either.** They test chosen
>   properties and chosen mistakes. The results in `lean/Hilbert16/Robust/` show that the bound
>   holds under three other common definitions. None of these definitions has been reviewed by a
>   specialist either.
> - **The definitions and statements await review by a qualified human.**
> - **This is a computer-checked proof of a known lower bound.** It is not H(2) = 4, and it is not a
>   solution of Hilbert's 16th problem.

The proof and the checks were written by AI agents under the direction of Ricky Alves; their
roles and the limits of what they did are in [`AI_CONTRIBUTIONS.md`](AI_CONTRIBUTIONS.md). Trust
in the result rests on the checks above, not on who wrote the proof.

## What is still pending

- Qualified human review of the definitions and the statements, and of the manuscript.

> [!NOTE]
> Until the human review is done, please cite this as a computer-assisted proof **under review**,
> not as a peer-reviewed result.
> The archived releases, with the exports and the verification evidence, are on Zenodo: [10.5281/zenodo.24703212](https://doi.org/10.5281/zenodo.24703212) (all versions; the latest, v1.1.1, is [10.5281/zenodo.24990445](https://doi.org/10.5281/zenodo.24990445)).

## How to check it yourself

> [!WARNING]
> A plain `lake build` starts too many 3–4 GB processes at once on most machines.

Use the layered build instead:
- `JOBS=5 SET=all bash cert/run_m5_c12_mac.sh` builds every module of the library, including the
  tests and the sanity modules, in import order, a few processes at a time. It needs `gtimeout`
  (GNU coreutils) or `timeout`.
- The Linux variant is `cert/m8_clean_build_linux.sh`.

The procedure is in the [verification record](notes/VERIFICATION.md). The paths below assume the
default elan home, `~/.elan`.

<details>
<summary>Full command sequence: build, audits, export and kernels</summary>

```bash
cd lean
lake exe cache get                      # Mathlib oleans
lake build Hilbert16                    # heavy: hours, several GB per process (see above)
lake env lean Hilbert16/AxiomAuditMain.lean
lake build Hilbert16.Sanity.Definitions Hilbert16.Sanity.YuZengExplicit Hilbert16.Sanity.OneCycle
lake env lean ../cert/sanity_axiom_audit.lean
lake build Hilbert16Robust              # v1.1.0: other definitions, controls and mutants
lake env lean ../cert/robust_axiom_audit.lean
lake build Hilbert16.Tests.NegativeC123 Hilbert16.Tests.NegativeC4   # needed by --tests below
cd .. && python3 cert/check_no_sorry.py --lean --tests
python3 cert/check_sanity_frozen.py
python3 cert/check_robust_frozen.py
# export and independent kernels
cd lean && lake env leanexport Hilbert16.YuZengFinal -- four_le_hilbertNumber_two > final.ndjson
shasum -a 256 final.ndjson
python3 ../cert/ndjson_axioms.py final.ndjson --allow propext,Classical.choice,Quot.sound
~/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/con-ron --verified --jobs=8 final.ndjson
~/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/con-leche --verified --jobs=8 final.ndjson
lake check --from-export final.ndjson   # Linux only (needs bwrap)
lake env leanexport Hilbert16Robust -- $(cat ../cert/robust_names.txt) > robust.ndjson   # bash
# the same checks on robust.ndjson; its SHA-256 is fb69941fbc1b3ebfd52ebaeb29036f49bf00ee7d6595e704f55e8c233f1f4747 (notes/VERIFICATION.md, section 17)
```

</details>

**Cycle-4 data and the Python pre-checks.** The cycle-4 data are `cert/c4_leg{n}.jsonl` for legs 1
and 4–9, and `cert/m6_c4_leg{2,3}.jsonl` for legs 2–3. They are logs of the untrusted generator.
`cert/check_c4_legs_jsonl.py` and `cert/check_c4_slice_jsonl.py` cross-check them against the Lean
literals.

`cert/c4_tube_precheck.py` and `cert/c4_windowgen_precheck.py` are untrusted Python pre-checks,
used before the Lean build to choose the generator's parameters. They are **not part of the
proof**: the conditions the proof relies on are checked by the Lean kernel (`tubeOK`, `legWinOK`,
`winGenB`). On the data above, both pass:
- the tube pre-check: no box fails the W₁ test, and the minimum relative margin is 0.07% (leg 2,
  step 32);
- the windowGen pre-check: all nine legs pass, and the slope product is in
  [8.02·10⁻⁵, 1.554·10⁻⁴].
