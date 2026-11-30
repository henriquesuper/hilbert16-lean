# Toy negative controls for the statement comparison (M8)

One challenge and four solutions. They test whether a checker compares a solution with a challenge
statement, and does not only type-check the solution. Core Lean only, no Mathlib. Toolchain
v4.37.0-rc1 (`lean/lean-toolchain`).

| file | module | statement and proof | expected with Comparator | plain kernel (no challenge) |
|---|---|---|---|---|
| `src/Challenge/Toy.lean` | `Challenge.Toy` | `toy_thm : 2 + 2 = 4 := sorry` | (the challenge) | |
| `src/Solution/Correct.lean` | `Solution.Correct` | same statement, `rfl` | **accepted** | accepted |
| `src/Solution/Sorry.lean` | `Solution.Sorry` | same statement, `sorry` | **refused** (axiom `sorryAx`) | refused |
| `src/Solution/ExtraAxiom.lean` | `Solution.ExtraAxiom` | same statement, from `axiom toy_ax` | **refused** (axiom `toy_ax`) | refused |
| `src/Solution/OtherStmt.lean` | `Solution.OtherStmt` | `toy_thm : 2 + 2 = 5 → False` | **refused** (statement differs) | accepted |

The last column was observed on the Mac with con-ron and con-leche of the toolchain
(`notes/m8_independent_check.md` §12.3). Neither has a `--compare` option, so they do not see the
challenge, and `OtherStmt` passes them.

## Build

The structure is the same as for `lean/Challenge/YuZengChallenge.lean` (§10 of the note): each file
sits under `src/` at the path of its module name, and `lean` is called with `--root=src`. The `-D`
options are those of `lean/lakefile.toml`.

```bash
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin:$PATH
bash cert/negctl/toy/build.sh OUT      # bash, not zsh: $PRIM must split into words
```

`build.sh` copies `src/` to `OUT/src` and compiles each module with
`lean --root=OUT/src -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -o OUT/olean/<path>.olean`.
It then exports each module with `leanexport <module> -- toy_thm $PRIM`, using the same `PRIM`
targets as the YuZeng exports, into `OUT/<module>.ndjson`. It stops if an export prints `PANIC`,
because `leanexport` can panic and still exit 0.

On the Mac, the export SHA-256s were:
- `Challenge.Toy`: `58f26609742086c5106911cd2975c7141d6ec580a3c29ec6144a23f3ceba14ff`
- `Solution.Correct`: `ba05ba32379ae5b5cc00d220a400e734e366eebe7d451942684a0197c5dfcb12`
- `Solution.Sorry`: `bcd763bc31209ef9146f0e9cdb851ac62d6bb22476f64282417e5c947d9fc08e`
- `Solution.ExtraAxiom`: `ab144d85b7299baadb692169dcc0cc7a61fd610f449216659417624f4bdb7d01`
- `Solution.OtherStmt`: `948fc27b7f3e34b2faed2d66fc150db5f245f4b271ebfa26c87ce102b8d07318`

The `sorry` exports contain the source position of the `sorry`, so `Challenge.Toy` and
`Solution.Sorry` depend on the file layout.

## Comparator

There is one config per solution, `comparator_<Solution>.json`. It names the challenge module, the
solution module, `theorem_names: ["toy_thm"]` and the three standard axioms. Use it as for the
YuZeng challenge (Linux, sandboxed):

```bash
lake comparator --config comparator_Correct.json \
  --challenge-from-export OUT/Challenge.Toy.ndjson \
  --solution-from-export OUT/Solution.Correct.ndjson --json
```

Repeat for `Sorry`, `ExtraAxiom` and `OtherStmt`.
