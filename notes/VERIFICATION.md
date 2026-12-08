# Verification record

This file records how the Lean proof in this repository was checked. For each check it gives what
was run, on which file, with which tool, the command, and the result. Values that the underlying
notes do not record are marked **[not recorded]**.

Conventions:
- Times are Pacific Time (PST), on 2026-11-24 to 2026-12-02 (sections 1 to 16) and on 2026-12-04
  to 2026-12-08 (section 17).
- `$TC` is the toolchain directory `leanprover--lean4---v4.37.0-rc1` under the elan home, and
  `$TC/bin/X` is a binary shipped with it.
- `EXPORT.ndjson` stands for the export named in each section.
- "Mac" is macOS 27.2.1 on Apple Silicon (arm64, 14 cores, 36 GB).
- "Linux" is a Debian 13 virtual machine (x86-64, Intel Xeon, 8 cores, 15.6 GB, no swap). The host
  paused and restored this VM many times, so every Linux wall time includes VM pauses.
- "Linux (cloud)" is a Google Cloud c3-highmem-8 virtual machine (8 vCPUs, 64 GB, no swap),
  Ubuntu 24.04.5 LTS, glibc 2.39, used for the `con-leche` run in section 7 and the archive check
  in section 2.
- Peak memory is the maximum resident set size reported by `/usr/bin/time` (`-l` on the Mac, `-v`
  on Linux), unless stated otherwise.

## 1. Toolchain and binaries

Toolchain `leanprover/lean4:v4.37.0-rc1`, Lean commit `0b77e12952ad39077d80d8bd6b66d601f225c321`.
Exporter: lean4export 3.1.0, NDJSON format 3.1.0. Mathlib at
`a495318fed6482b3c90df686de5131b46a70fd5b`, as pinned in `lean/lake-manifest.json`. Every checker
below is the binary shipped in the toolchain's `bin/`. `con-leche` and `con-ron` print no version
number, so their SHA-256 identifies them. `nanoda_bin --help` reports `nanoda_bin 0.4.31`.

| binary | SHA-256, Mac (arm64) | SHA-256, Linux (x86-64) |
|---|---|---|
| `lean` | `c7da4c1b7adf0834e19aff92bf06da80172405a93f54964b4abbe820366a96de` | `d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490` |
| `lake` | `a623e36bff59ad0b3df78fbce7bb282176e91fd0d6df6de75b8dd4b83caf9d3c` | `2242a9c340f63af2aab8b8475030e2fcffaa3f24a46ce6851747a797e9e6b429` |
| `leanexport` | `748692e11022c0d73fc0d206631b47520efae6de8cd883c4f4f3ce86b592cd17` | `4f5226680a15811444273975284fcb78cf7f8e6af7afa6312ab41a5b945b8542` |
| `leanchecker` | `126e8d474af2ce45618018dbdac36cfe1bbd6cb40727a816c48650ad547ccd00` | `437c52be453b0bd769f2c9f852f4a8f1668888a8e7c50b063722e534c5993dd0` |
| `leanchecker-paranoid` | `7e0f8d1ac8cf1f7afc4ba4aac995d3a4ee1dc4d3bc5652ee935c9f5d1672b53a` | `7a2b8415adf629cc55e4de86243ba0b5198e9af75b3181491363c1d18cd622f1` |
| `lean4lean` | `5d9522abac7f701e7b5324c96b0be5b0091d5d557b558d2a023d950688eccdea` | `baaec030a70c78562ced2c75866ab0d2410e81ce680b835179ed16570ad5ef97` |
| `nanoda_bin` | `f3fcbe67999ab41acba0a24d8e979709d7fa8668bedaedcbc05d62a645915778` | `5c34d6124b19dfd23c7d0377b520893cf8adec5c23fa0c809dde9e38eb201ffe` |
| `con-leche` | `b45954719eb53f78de8d475f69fda7a26e1fd183e517190302c631f0ff7c91b2` | `8fff3f055d032b66d5262cb6db4fb916328b4931a98634630f7481b1e3449308` |
| `con-ron` | `4208f2d49ee6dffabb2d4cc7fd90814ca14b7fda0a35e5c4710f717b511924fa` | `e3241d3bb154d40ee92671440497d1a51564dd6f654aa7d01e8812ee04d73ce9` |

The binaries are built separately for each platform, so their hashes are not expected to match.
`lake comparator` is a subcommand of the `lake` binary above. On Linux the sandbox is bubblewrap
0.12.0. macOS has no `bwrap`, so `lake check` and `lake comparator` ran only on Linux. No
unsandboxed variant was run on the Mac.

## 2. The exports

A verdict counts for a theorem only on an export that contains it.

| export | content | size | declarations | SHA-256 |
|---|---|---|---|---|
| final | closure of `four_le_hilbertNumber_two` | 392 068 407 bytes, 7 360 840 lines | 87 000 (62 540 thm, 23 507 def, 944 inductive, 4 quot, 2 opaque, 3 axiom) | `521275ddfb85679da3ddd30a233daf8f59220c2f9e1d705f4737a80efec424e9` |
| solution | the three final theorems and 33 primitive targets | 391 801 718 bytes, 7 360 852 lines | 87 006 (62 543 thm, 23 510 def, 944 inductive, 4 quot, 2 opaque, 3 axiom) | `9c3b653fe99434f3ea974be793adc5c0379b1cb5b38cccff17ec07ad3ef10b41` |
| challenge | `lean/Challenge/YuZengChallenge.lean`, the three statements with `sorry` | 73 314 134 bytes, 1 373 996 lines | 11 367 thm, 4 627 def, 583 inductive, 4 quot, 2 opaque, 4 axiom (with `sorryAx`) | `d322b765356285cf48bbe8b9edb19c0962dc1942d6ba80f99aa5d9780a15dc16` |
| cycle-4 corollaries | closure of `H16Num.yzC4_returnMap` and `H16Num.yzC4_fixedPoint` | 323 063 214 bytes, 6 016 975 lines | 61 117 | `881dbfd40ea13283badd0bc1db08ad4ca608016f79635a009ef46cf811f9b808` |
| sanity | closure of the 19 sanity theorems | 169 618 652 bytes, 3 144 879 lines | 28 850 (21 341 thm, 6 770 def, 730 inductive, 4 quot, 2 opaque, 3 axiom) | `4756256df7d6d1020897a3433b8238f13420f368d04a9f903040e5dad4ca9231` |

The commands, run in `lean/` under bash (zsh does not split `$NAMES` and `$PRIM` into words):

```bash
lake env leanexport Hilbert16.YuZengFinal -- four_le_hilbertNumber_two > final.ndjson
leanexport Hilbert16.YuZengFinal -- $NAMES $PRIM > solution.ndjson         # PATH and LEAN_PATH as in section 9
leanexport Challenge.YuZengChallenge -- $NAMES $PRIM > challenge.ndjson   # PATH and LEAN_PATH as in section 9
lake env leanexport Hilbert16.Ode.YuZengC4Bounds -- H16Num.yzC4_returnMap H16Num.yzC4_fixedPoint > c4bounds.ndjson
```

- `NAMES` is `yuZeng_four_distinct_limitCycles yuZeng_numLimitCycles_ge_four four_le_hilbertNumber_two`.
- `PRIM` is the list of 33 primitive targets in `cert/negctl/toy/build.sh`.
- The solution export contains every declaration of the final export, plus six more: the two other
  theorems and four primitive targets. It is smaller only because the integer ids are numbered in
  a different order.

**Content checks.** `leanexport` can print `PANIC` and still exit 0: a first solution export in zsh
did that, giving a 177-byte file. So every export is checked by its content, not only by its exit
status:
- no `PANIC` on stderr;
- the named theorems are present;
- the record counts and axioms, from `python3 cert/ndjson_axioms.py EXPORT.ndjson --allow
  propext,Classical.choice,Quot.sound`, which lists the declaration kinds and the axioms and exits
  1 on any other axiom.

The final, solution, cycle-4 and sanity exports have exactly the axioms `propext`,
`Classical.choice` and `Quot.sound`.

**Reproduction on two platforms.**

| | Mac | Linux |
|---|---|---|
| exports of the final file | five: the first, after incremental layered builds (33 s, 4.0 GB); the clean reference build (18.7 s, 4.0 GB); the tree with the sanity modules (section 10); the header test, before and after the change (section 13) | the clean build (24.5 s, 4 102 MB) |
| result | all five byte-identical: 392 068 407 bytes, `521275dd…24e9` | byte-identical to the Mac's (same SHA-256 and size) |
| release tree (section 3) | final `521275dd…24e9` (20.6 s, 3.71 GB), solution `9c3b653f…0b41` (13.9 s, 3.72 GB) and sanity `4756256d…9231` (6.3 s, 3.32 GB), each byte-identical to the export the checkers ran on, no `PANIC`, axioms exactly the three standard ones | |
| solution export | `9c3b653f…0b41` | identical (same size and SHA-256) |
| challenge export | `d322b765…dc16` | identical, once compiled with the same folder layout (section 9) |

On the release tree, the solution export was made with
`lake env leanexport Hilbert16.YuZengFinal -- $NAMES $PRIM`, and the sanity export as in section 10,
from the same scratch module. Both gave the same files.

The two builds were of slightly different trees. The Linux build is of the tree before the module
of cycle-4 corollaries was added. Between the two trees:
- `Ode/YuZengC4Bounds.lean` is added and imported by the root;
- `AxiomAuditMain.lean` gains theorems;
- one docstring line of `ShiFamily.lean` changes.

The closure of `four_le_hilbertNumber_two` is the same in both, up to that docstring line, which is
why the exports are byte-identical. The builds share the toolchain and the Mathlib cache. This is
reproduction across platforms, not an independent implementation.

**Check of the public archive.** On 2026-12-02, `final.ndjson.gz` and `SHA256SUMS.txt` were
downloaded from the Zenodo record 10.5281/zenodo.24703213 on the clean "Linux (cloud)" machine.
- `SHA256SUMS.txt` was identical to the local one
  (`7908e69c9ff170bcdda8f6751dc6d5d45dc3e4463d5080e762139b1579dea6e7`).
- `final.ndjson.gz` (61 833 079 bytes) passed `sha256sum -c`
  (`18a69063290f83d68a98d07424eaf88fb9067c1f44f9e004d2ab410e3525cb4a`).
- The uncompressed export (392 068 407 bytes) has SHA-256
  `521275ddfb85679da3ddd30a233daf8f59220c2f9e1d705f4737a80efec424e9`.

## 3. Builds

**Mac, reference build of this release tree (2026-11-29).** This is the build of record for the
tree published here.
- Procedure:
  - a fresh clone of the release tree, with no `.lake`;
  - `lake exe cache get` with `MATHLIB_CACHE_DIR` set to an empty directory, so nothing came from
    an earlier download. It downloaded and decompressed 9 135 files in 51 s, rc 0;
  - then `JOBS=5 SET=all bash cert/run_m5_c12_mac.sh` at `nice -n 19`, and
    `lake build --no-build Hilbert16`.
- Result: 576 modules in 35 layers, rc 0. Every batch had rc 0 on the first try, with no timeout.
  Wall 5 119 s (1 h 25 min), user 21 530 s. Peak memory: 3 705 MB per batch, 3.89 GB for the
  whole script. The no-op check reported "All targets up-to-date (8327 jobs)".
- Scope: every `.lean` module under `lean/Hilbert16/` and the root, including the audits, the
  negative tests and the sanity modules. The challenge modules in `lean/Challenge/` are compiled
  separately (section 9).
- Later changes: after this build, only comments and docstrings changed, in nine `.lean` files.
  The affected modules were rebuilt on top of this build, at `nice -n 19`: first the 2 that depend
  on `OldShiCertificate.lean` (18.3 s, rc 0), then 67 with the same layered script (551 s, rc 0,
  peak 3.07 GB per batch), then 56 with it (490 s, rc 0, peak 3.06 GB per batch), each followed
  by "All targets up-to-date (8327 jobs)". After each rebuild `four_le_hilbertNumber_two` was
  re-exported, and the export was byte-identical (`521275dd…24e9`).

The two builds below are earlier ones, of earlier trees. They are recorded because the checker
verdicts in sections 6 to 9 were obtained on their exports, which are byte-identical to those of
this build (section 2).

**Mac, clean reference build (earlier tree).**
- Procedure: the project's build output was deleted, and Mathlib was kept from the cache. Then
  `JOBS=5 SET=all EXCLUDE='C4L4Leg$' bash cert/run_m5_c12_mac.sh`, a layered build in import order
  (`cert/m8_layers.py`) with 5 `lake build` processes at a time, and finally
  `lake build --no-build Hilbert16`.
- Scope: the tree had 576 `.lean` modules. The obsolete `Ode/C4Slice/C4L4Leg.lean`, imported by
  nothing, was excluded, so 575 were built, including `YuZengC4Bounds`. These counts are for the
  tree of that date; the obsolete `C4L{2,3,4}Leg` files are not in this release.
- Result: 575 modules in 35 layers, 1 h 20 min wall, every batch rc 0 on the first try, peak 3.7 GB
  per batch. The no-op check reported all targets up to date.

**Linux, clean build from scratch.**
- Procedure: `bash cert/m8_clean_build_linux.sh` with `JOBS=2`, a limit of 1800 s per batch and
  `CLEAN=1`. No project `.olean` was reused, and Mathlib came from `lake exe cache get`.
- Scope: all 575 modules of the earlier tree (section 2), which has no `YuZengC4Bounds` and still
  has `C4L4Leg`. So the two "575" are different sets.
- Result: 575 modules in 35 layers, rc 0. Wall 14:57:35, user 36 173 s, peak 4 333 MB. The wall
  time includes 9 h 52 min of VM pauses inside the build; the gap table totals 9 h 55 min up to
  a later time. A no-op `lake build` afterwards recompiled nothing: "All targets up-to-date (8325
  jobs)".
- Interruption: two batches hit the 1800 s timeout (rc 124) right after a VM pause, with no Lean
  process running. Both succeeded on the retry.

## 4. Axiom and source audits

**On this release tree (Mac, 2026-11-29, on the build of section 3).**
- `lake env lean Hilbert16/AxiomAudit*.lean`, the seven audit files: all rc 0, each in about
  1.6 to 1.8 s and 2.0 GB.
  - `AxiomAudit` 224 `#print axioms`, `AxiomAuditC3` 25, `AxiomAuditC4Slice` 51, `AxiomAuditM5` 12,
    `AxiomAuditM7` 22, `AxiomAuditMain` 19, `AxiomAuditTube` 37.
  - Of the 390 lines, 363 list exactly `propext`, `Classical.choice` and `Quot.sound`. 26 list a
    subset of them: 14 `[propext]`, 11 `[propext, Classical.choice]`, 1 `[propext, Quot.sound]`.
    One, `H16Num.Ar.horner_rel2`, depends on no axiom.
  - No line lists any other axiom. There is no `sorryAx`.
  - The outputs are `cert/axiom_audit.txt`, `axiom_audit_c3.txt`, `axiom_audit_c4slice.txt`,
    `axiom_audit_m7.txt` and `axiom_audit_m8.txt` (from `AxiomAuditMain`). The c3, c4slice and m7
    outputs came out byte-identical to the earlier ones.
- `lake env lean ../cert/sanity_axiom_audit.lean`: the 19 sanity theorems depend only on the three
  standard axioms, rc 0 (`cert/sanity_axiom_audit.txt`).
- `cert/axiom_audit_c4legs.txt`: `#print axioms` of the 133 top-level theorems of cycle-4 legs 1
  and 4 to 9, from a scratch file that imports `Hilbert16` (the command is in the file's header),
  on the build after the last change of section 3: rc 0, 1.7 s, 2.1 GB. 64 lines list
  `[propext, Classical.choice]`, 27 `[propext]`, and 42 depend on no axiom. No other axiom and no
  `sorryAx`. The output is byte-identical to the earlier one; only the header changed.
- `python3 cert/check_sanity_frozen.py`: all three sanity files IDENTICAL to the frozen
  statements, rc 0.
- `python3 cert/check_no_sorry.py`, in all four modes:

| mode | modules (lexical) | logical check | rc | wall, peak |
|---|---|---|---|---|
| plain | 563 | | 0 | 2.0 s |
| `--lean` | 563 | "NO-SORRY OK: 567 Hilbert16 modules, 45295 constants" | 0 | 4.5 s, 2.2 GB |
| `--tests` | 565 (with 2 test modules) | | 0 | 1.9 s |
| `--tests --lean` | 565 (with 2 test modules) | "NO-SORRY OK: 569 Hilbert16 modules, 45367 constants" | 0 | 4.2 s, 2.2 GB |

  - Every mode found 0 forbidden tokens, 0 kernel-switch or metaprogramming tokens, a clean
    lakefile, and no unclassified module.
  - The logical check also imports the four sanity modules. `--tests` adds the two test modules.
- Scan of code for `sorry`, with comments and strings removed, over every tracked `.lean` file.
  It occurs only in:
  - `lean/Challenge/`: three in each challenge;
  - `cert/negctl/toy/`: `Toy.lean` and `Sorry.lean`;
  - `cert/sanity_frozen/`: 14, 2 and 3.

**Earlier audits.**
- Mac: `lake env lean Hilbert16/AxiomAuditMain.lean` on the reference build. All 19 theorems in
  it, including the final theorems and the four bracket certificates, depend only on `propext`,
  `Classical.choice` and `Quot.sound` (`cert/axiom_audit_m8.txt`).
- Linux: the seven `AxiomAudit*.lean` files, rc 0, 394 theorems.
  - The three final theorems list exactly the three standard axioms. Every other line lists those
    three or a subset of them.
  - The exception is three declarations of the abandoned earlier route, which is not part of this
    release: they list `sorryAx`.
  - One line was cut off in the log. It was completed by a separate `#print axioms` (rc 0, 33 s,
    2.1 GB): `PlanarPolyVectorField.isPeriodicOrbit_of_poincare_fixedPoint` depends on
    `[propext, Classical.choice, Quot.sound]`.

**`cert/check_no_sorry.py --lean --tests`.** This checks the root import closure and the negative
tests.
- Lexical level: no `sorry`, `admit` or `native_decide`, and no kernel switch or metaprogramming
  (section 11). The lakefile options are checked too.
- Logical level: an elaborated walk over every constant, reporting any use of `sorryAx` or
  `Lean.ofReduceBool`.
- Every other module under `lean/Hilbert16/` must be listed in a category, or the check fails.

| run | modules | constants | rc |
|---|---|---|---|
| Mac, reference build | 564 | 45 296 | 0 |
| Mac, after the extension of section 11 | 565 | 45 323 | 0 (25.5 s, 2.30 GB) |
| Linux | 563 | 45 282 | 0 (5 s, 2 766 MB) |

On the Mac, 564 is the root import closure plus `Tests/NegativeC123`; 565 adds `Tests/NegativeC4`,
written later. On Linux, 563 is the root import closure of the earlier tree (562 modules, without
`YuZengC4Bounds`) plus `Tests/NegativeC123`. The Mac's 564 has that one more module, with 14 more
constants (45 296 − 45 282). On the earlier tree, `AxiomAuditMain.lean` had 14 theorems; on the
Mac's tree it has 19.

**Negative tests** (`lean/Hilbert16/Tests/NegativeC123.lean`, `NegativeC4.lean`). Each test
breaks, on purpose, the property one certificate checker certifies, and shows by `decide +kernel`
that the checker returns `false`, or that the soundness hypothesis is refutable. Each comes with
its positive control. Some examples:
- a shrunken box;
- a coefficient ball missing the true coefficient;
- a flipped rotation sign;
- crossing bounds that exclude the true value;
- a wrong level;
- a slope bound too weak for the product.

`NegativeC4` also has a non-vacuity test: boxes that really touch the window are refused. Both
modules are built by the layered build and covered by `check_no_sorry.py --tests`.

## 5. Checker controls (small exports)

Linux, on a toy theorem and on a theorem of the abandoned earlier route that depends on `sorryAx`:

| checker | proof with `sorry` |
|---|---|
| `leanchecker`, `leanchecker-paranoid`, `lean4lean` | **accepted**, rc 0 (they type-check and do not restrict axioms) |
| `nanoda_bin`, with the three permitted axioms | **rejected**, rc 1: "export file declares unpermitted axiom sorryAx" |
| `con-leche`, `con-ron` | **declined**, rc 2: "use of the sorryAx axiom …" |
| `lake check --from-export` | **failure**, rc 1: "Axiom 'sorryAx' is not permitted …" |
| `cert/ndjson_axioms.py` | lists `sorryAx` as not permitted, rc 1 |

Mac, `con-ron` and `con-leche` with 1 thread:

| export | result |
|---|---|
| `Nat.add_comm` | accepted, rc 0 |
| a `sorryAx` theorem | declined, rc 2 |
| `Nat.add_comm` with the proof of `Eq.symm` | rejected, rc 1: "undeclared universe parameter in value" |

So `leanchecker`, `leanchecker-paranoid` and `lean4lean` count only together with the axiom audit of
the same export. `nanoda`, `con-leche`, `con-ron`, `lake check` and the Comparator check the axioms
themselves.

## 6. The six checkers on the final export (Mac)

Export `521275dd…24e9`. Its SHA-256 was re-checked before each run. One checker ran at a time, with
nothing else running.

```bash
$TC/bin/con-ron   --jobs=8 EXPORT.ndjson      # --verified is the default mode
$TC/bin/con-leche --jobs=8 EXPORT.ndjson
LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1 $TC/bin/leanchecker-paranoid --from-export EXPORT.ndjson
LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1 $TC/bin/lean4lean --import EXPORT.ndjson
LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1 $TC/bin/nanoda_bin nanoda.json
LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1 $TC/bin/leanchecker --from-export EXPORT.ndjson
```

`nanoda.json`:

```json
{"export_file_path": "EXPORT.ndjson", "num_threads": 1, "nat_extension": true, "string_extension": true,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
 "unpermitted_axiom_hard_error": true, "print_success_message": true}
```

| checker | verdict and output | rc | count | wall | peak memory |
|---|---|---|---|---|---|
| `con-ron` | **accepted**: "accepted 87000 declarations (--verified)" | 0 | 87 000 | 1 223 s | 11.4 GB |
| `con-leche` | **accepted**: "accepted 87000 declarations (--verified)" | 0 | 87 000 | 2 858 s | 9.95 GB |
| `leanchecker-paranoid` | **accepted**: "Lean default kernel accepts the solution" | **[not observed]** | **[not printed]** | 19 921 s | 2.47 GB |
| `lean4lean` | **accepted**: "checked 86997 declarations" | 0 | 86 997 | 23 716 s | 2.07 GB |
| `nanoda` | **accepted**: "Checked 88981 declarations with no typechecker errors, 1 pretty printer errors: [ "Unable to print axioms", ]" | 0 | 88 981 | 12 413 s | 8.89 GB |
| `leanchecker` | **accepted**: "Lean default kernel accepts the solution" | 0 | **[not printed]** | 19 094 s | 2.11 GB |

- **Counts.** The counts differ only in the unit of counting:
  - 87 000 is the number of export records;
  - `lean4lean` counts the four `Quot` records as one (tested on minimal exports);
  - `nanoda` also counts the constructors and recursors of the inductive blocks.
- **The nanoda line.** The "pretty printer" message is not a type-checking error. The same line
  appears on a 52-declaration test export.
- **Interruption.** The control script for `leanchecker-paranoid` had a 6 h limit, and the limit
  was lifted during the run by stopping that script, not the checker. So the exit status was not
  observed. The verdict rests on the success message, with 0 signals received and no abnormal
  termination reported by `time -l`.

## 7. Checkers on the final export (Linux)

Export `521275dd…24e9`, from the Linux clean build, except for `con-leche`, which ran on the
export downloaded from Zenodo (section 2). One thread, except for `con-leche` (`--jobs=8` on
"Linux (cloud)"); `--verified` where the flag applies.

| checker | verdict | rc | wall | peak memory |
|---|---|---|---|---|
| `lake check --from-export EXPORT.ndjson` (bwrap sandbox, not `--paranoid`) | **accepted**: `judgement: accepted`, `sandboxed=True`, kernel "Lean default" success, "Uses axioms: propext, Classical.choice, Quot.sound" | 0 | 12:49:14 | 773 MB for the wrapper; the checker inside the sandbox **[not recorded]** (about 1.4 GB by observation) |
| `leanchecker-paranoid --from-export` | **accepted**: "Lean default kernel accepts the solution" | 0 | 63 141 s | 2 352 MB |
| `leanchecker --from-export` | **accepted**: "Lean default kernel accepts the solution" | 0 | 115 672 s | 2 002 MB |
| `lean4lean --import` | **accepted**: "checked 86997 declarations"; 86 997 declarations | 0 | 85 663 s | 1 918 MB |
| `nanoda` (axiom whitelist enforced, `num_threads` 1) | **accepted**: "Checked 88981 declarations with no typechecker errors, 1 pretty printer errors: [ "Unable to print axioms", ]"; 88 981 declarations | 0 | 61 111 s | 1 860 MB |
| `con-ron --verified --jobs=1 --progress=1%`, alone on the machine | **accepted**: "con-ron: accepted 87000 declarations (--verified)"; 87 000 declarations | 0 | 27 105 s | 1 873 MB |
| `con-leche --verified --jobs=8`, on "Linux (cloud)" | **accepted**: "con-leche: accepted 87000 declarations (--verified)"; 87 000 declarations. The output file is byte-identical to the Mac run's (SHA-256 `06304a6e5e2ce8f964a47a1119078875e5fed71e2697fde73d6df5f36cb13dfb`) | 0 | 1:39:12 (5 952 s) | 9 632 216 kB (9.19 GiB) |

Interruptions:
- The first `leanchecker` run was killed by the runner's memory guard (free memory under 1500 MB
  after a VM pause; the VM's memory balloon held about 8 GiB), so it gave no verdict. The run in the
  table is a separate, later run.
- That second `leanchecker` run was paused on purpose (`SIGSTOP`) from 2026-11-27 02:24 to 18:58,
  while the Comparator ran, and then resumed. Its wall time includes that pause.
- On the Debian VM, two earlier `con-leche` runs (stopped after 47 002 s and 3 486 s) and one
  earlier `con-ron` run (stopped after 359 s), all with `--jobs=1`, were stopped by the runner's
  memory guard (`MemAvailable` under 512 MB) and gave no verdict. `con-ron` then passed alone
  with `--jobs=1` (the row in the table). `con-leche` passed on "Linux (cloud)".

## 8. Checkers on the solution export

Export `9c3b653f…0b41`, the only export with all three final theorems.

| checker | where | verdict | rc | count | wall | peak memory |
|---|---|---|---|---|---|---|
| `con-ron --verified --jobs=8 --progress=1%` | Mac | **accepted**: "accepted 87006 declarations (--verified)" | 0 | 87 006 | 1 240.7 s | 10.9 GB |
| `con-leche --verified --jobs=8 --progress=1%` | Mac | **accepted**: "accepted 87006 declarations (--verified)" | 0 | 87 006 | 2 790.2 s | 9.86 GB |
| `nanoda_bin`, same config as section 6 | Mac | **accepted**: "Checked 88987 declarations with no typechecker errors" (and the same pretty-printer line) | 0 | 88 987 | 12 446.6 s | 8.93 GB |
| `leanchecker`, as the kernel step of `lake comparator` | Linux | **accepted** (section 9) | 0 | **[not recorded]** | within 16:34:26 | 2 002.82 MB (from per-minute samples) |
| `leanchecker`, as the kernel step of `lake comparator` against the v3 challenge | Linux | **accepted** (section 9) | 0 | **[not recorded]** | within 17:15:53 | 2 002 MB (from samples every 0.5 s) |

Interruptions:
- The Mac runner stopped the chain before `con-leche`: its busy check had matched a `tail -f` of the
  progress output, not a checker. The pattern was fixed and the chain resumed, without re-running
  `con-ron`.
- During the Mac `nanoda` run, other low-priority work (`nice -n 19`) ran on the same machine. So
  its wall time is not a clean measurement, although it is within 0.3% of the run in section 6.

## 9. Comparator

`lake comparator` checks three things against a separately written challenge module:
- the proved statements are the stated ones (`compare_statements`);
- they use only the permitted axioms (`check_axioms`);
- the kernel accepts them, in a bwrap sandbox.

The challenge was written by an agent that also wrote the definitions and part of the proof. It
pins statements and coefficients; it does not show that the definitions mean what they should.

**Challenge.**
- `lean/Challenge/YuZengChallenge.lean`, SHA-256
  `08f37bd4d9af53d5d8dcc024e5cb41c071d35a84e4478117e5f679129ef6745f`.
- Config `lean/Challenge/comparator.json`, SHA-256
  `5bd2b2f144ecada5a284899e975ad3c22c54904ed8be9f1c8fe33efe99f2c3db`.
- The challenge is compiled outside the library, with the file at `src/Challenge/YuZengChallenge.lean`:

```bash
lean --root=src -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
  -o olean/Challenge/YuZengChallenge.olean src/Challenge/YuZengChallenge.lean
```

  The result has rc 0 and only the three expected "declaration uses `sorry`" warnings.
- The `.olean` is 57 104 bytes, SHA-256
  `0978b83240441b8ebad9bff88d2d038993031ba6520b1aadbea5aa6d070f5329` (the same on the Mac and on
  Linux).
- Then the challenge and solution exports of section 2 are made, with the `.olean` directory on
  `LEAN_PATH`.

**Run (Linux).**

```bash
lake comparator --config comparator.json \
  --challenge-from-export challenge.ndjson --solution-from-export solution.ndjson --json
```

Verdict: **accepted**, rc 0, `"sandboxed": true`.
- `compare_statements`, `check_axioms` and the kernel "Lean default" each report `success`.
- The compile, dependency and export steps are `skipped`, as expected with ready-made exports.
- The three names are checked, and stderr is empty.
- Wall 16:34:26, including VM pauses. Peak memory of the kernel step is 2 002.82 MB from per-minute
  samples; the wrapper's peak is 840 MB (860 396 kB).
- The report's SHA-256 is `bf1b24e2bdb16809e0aaf694cb283a976026ded085bdad0c392cd5c2897354ca`.

Interruptions:
- A first attempt did not compile the challenge, so its export failed ("unknown module prefix
  'Challenge'") and there was no comparison and no verdict.
- A second attempt compiled the file without the `src/Challenge` layout. Its challenge export
  differed from the Mac's by 424 bytes. The source file and the options were the same on both
  sides; only the folder layout differed. The run was not started.
- The third attempt used the layout above. Its exports matched the Mac's byte for byte, and that is
  the run recorded here.

**Controls (Linux, 2026-11-28, 10:31 to 10:36).** These are six runs with the same tool and sandbox,
each with its own config.
- The four toy cases are built from `cert/negctl/toy/` with `bash cert/negctl/toy/build.sh OUT`.
  The challenge is `toy_thm : 2 + 2 = 4 := sorry`. The export SHA-256s are in
  `cert/negctl/toy/README.md` and were the same on both machines.
- The other two controls are altered copies of the Mathlib-only challenge (below), run against the
  real solution export `9c3b653f…0b41`. They are not in the repository.

| control | change | expected | result | stage | report SHA-256 |
|---|---|---|---|---|---|
| toy `Correct` | proof `rfl` | accept | **accepted**, rc 0 | all passed | `4fcafcdfc7a92bbbaf47fa563118d159ccc90e33429bf7a59faed98b3babe25e` |
| toy `Sorry` | proof `sorry` | refuse | **refused**, rc 1: "Illegal axiom detected: 'sorryAx'" | `check_axioms` | `c355d97690a61baf79491d88a1d00509e2113f1f71137e47f35f27bb0caf75c7` |
| toy `ExtraAxiom` | proof from a new axiom `toy_ax` | refuse | **refused**, rc 1: "Illegal axiom detected: 'toy_ax'" | `check_axioms` | `38e2d5ac480fe0a0a35367d2d3ab603890c17b8f01144d121cfe3b59b8ca35e3` |
| toy `OtherStmt` | statement `2 + 2 = 5 → False` | refuse | **refused**, rc 1: "Challenge and solution theorem statement do not match: 'toy_thm'" | `compare_statements` | `8083109f3ac98737bb0aecc59504c4aedb2ac161471ec68ae3111ad3470f7e8e` |
| `neg_eps` | `yzε := -1 / 100` instead of `-1 / 1000` | refuse | **refused**, rc 1: "Const does not match between challenge and target 'yzε'" | `compare_statements` | `77fcde49b412605c45bef32a17a81ab1ef0b412246c3887402d39f43bd161d45` |
| `neg_five` | `5 ≤` instead of `4 ≤` in two statements | refuse | **refused**, rc 1: "Challenge and solution theorem statement do not match: 'yuZeng_numLimitCycles_ge_four'" | `compare_statements` | `9c9f29a50c03fe95f9650e1c107342a6f70eec5f1fc9170e5e682df30966e8c1` |

Hashes of the two altered controls:

| control | source SHA-256 | challenge export SHA-256 |
|---|---|---|
| `neg_eps` | `a4a3906ec1093dedb8ce61ad71572546cab311b3414f97129c2eae2a8f592ede` | `0b52c8523a2392d89715bcfe2390ed19b462ddef4356c2929f61cce5d318558e` |
| `neg_five` | `e874bcbd486c2d7d3d0458da042e7a149863cc2523acff51c9d8c406226a90b2` | `f9498520469aebe2e66b726c7910126a1d90d81780d22a40d9bec1c0d19d54da` |

Their config is that of the v3 challenge, SHA-256 `4c7c9717…c071`.

On the Mac, without a challenge, plain `con-ron` and `con-leche` (`--verified --jobs=1`) gave the
results the table predicts:
- they accept `Correct`;
- they decline `Sorry` and `ExtraAxiom` (rc 2);
- they also accept `OtherStmt`, because they cannot see the challenge.

The bundled `con-leche` and `con-ron` have no `--compare` option (rc 3, "unknown option").

**Second challenge, Mathlib only (v3).** `lean/Challenge/YuZengChallengeV3.lean` (SHA-256
`624a79542b6eb7a6c59791e9cf605afc9a617ada39afe2de530e94da05f26ee2`) imports only Mathlib. It
contains a literal copy of the definitions of `Basic.lean`, and its system definitions and three
statements are identical to the first challenge's. Config `lean/Challenge/comparator_v3.json`, SHA-256
`4c7c971705e1bd9289a343283cdd425fe68b6cd619434292716b3715d841c071`. The `.olean` is 139 936 bytes,
SHA-256 `fa428cc08fdda18051debd0a26015f8a363d1ceb78615080b20ca480d0cb75f7`. Its challenge export has
SHA-256 `ab71419bd089c491c93d9eede960b5f8eaa5cbecf83419f2afc20a20be779be9` (size **[not recorded]**).

Run (Linux), the same command as above with `comparator_v3.json` and the v3 challenge export,
against the solution export `9c3b653f…0b41`: **accepted**, rc 0, `"sandboxed": true`.
- `compare_statements`, `check_axioms` and the kernel "Lean default" each report `success`.
  `compare_statements` passed at 2026-11-28 10:36:46.
- The compile, dependency and export steps are `skipped`. The three names are checked, and stderr
  is empty.
- Wall 17:15:53, including VM pauses, from 2026-11-28 10:36:30 to 2026-11-29 03:52:24.
- Peak memory of the kernel step is 2 002 MB, from samples every 0.5 s; the wrapper's peak is
  822 MB (841 776 kB).
- The report's SHA-256 is `5385aecf52e3e45fdecbe55897cfd0ce04280e71d3b7286000301ead0917d694`.

## 10. Sanity theorems

Nineteen small theorems about the definitions are in `lean/Hilbert16/Sanity/`, outside the closure of
`four_le_hilbertNumber_two`. Their statements were drafted by an agent that wrote neither the
definitions nor the proof, chosen by the project owner, and frozen by hash before any proof was
written.

- **Statements unchanged.** `python3 cert/check_sanity_frozen.py` strips the proofs and auxiliary
  lemmas and compares each file with the frozen copy in `cert/sanity_frozen/`, whose SHA-256s are
  in `cert/sanity_frozen/SHA256SUMS`. All three files are byte-identical, rc 0. An independent
  review from a fresh clone also ran the check (rc 0). It also compared each statement as a Lean
  term before and after proving.
- **Axioms.** `lake env lean ../cert/sanity_axiom_audit.lean`: all 19 depend only on `propext`,
  `Classical.choice` and `Quot.sound`, rc 0 (`cert/sanity_axiom_audit.txt`).
- **Closure unchanged.** No module outside `Sanity/` imports them. A re-export of
  `four_le_hilbertNumber_two` from the tree with the sanity modules gives `521275dd…24e9`.
- **Export.** It was made on the Mac from a scratch module that imports the three sanity modules,
  with the 19 names and `PRIM`, giving the sanity export of section 2.
  - No `PANIC`; all 19 names are present as `thm`, and `four_le_hilbertNumber_two` is absent.
  - The axioms are the three standard ones.
  - The export took 12.1 s and peaked at 3.56 GB.
- **Checkers (Mac)**, one at a time, nothing else running, SHA-256 checked before each run:

| checker | verdict | rc | count | wall | peak memory |
|---|---|---|---|---|---|
| `nanoda_bin`, config of section 6 | **accepted**: "Checked 30394 declarations with no typechecker errors" (and the same pretty-printer line) | 0 | 30 394 | 6.13 s | 0.31 GB |
| `con-leche --verified --jobs=8 --progress=1%` | **accepted**: "accepted 28850 declarations (--verified)" | 0 | 28 850 | 1.13 s | 0.27 GB |

The times are short because this closure has no `decide +kernel` certificates. No Comparator was
run on the sanity theorems, by decision. The sanity theorems test some properties of the
definitions, not all of them. For example, none of them would catch an isolation clause
restricted to orbits of the same period.

## 11. Scan for kernel switches and metaprogramming (Mac)

The scan covered every `.lean` file under `lean/` outside `.lake`: 672 files, including files that
are not part of this release. Comments and string literals were removed first. It looked for:
- `debug.*`, `skipKernelTC`;
- `elab`, `elab_rules`, `macro`, `macro_rules`, `syntax`;
- `run_cmd`, `run_elab`, `run_meta`, `initialize`, `builtin_initialize`, `#eval`;
- `addDecl`, `Environment`, `implemented_by`, `extern`, `unsafe`, `opaque`, `axiom`;
- `ofReduceBool`, `trustCompiler`, `import Lean`;
- every `set_option`.

Two independent passes found the same 913 occurrences (the earlier version of `cert/meta_scan_m8.txt`). The second pass
is `python3 cert/check_no_sorry.py --list`.
- 901 are `set_option linter.*`.
- 3 are `set_option maxRecDepth 4000` in the library. This is an elaborator limit, not a kernel
  setting.
- 9 are `maxRecDepth` or `#eval` in performance probes that no library module imports, and that are
  not part of this release.
- There was nothing else in code: no `debug.*`, no `maxHeartbeats`, no `import Lean`.

On this release tree, the list was regenerated with `python3 cert/check_no_sorry.py --lean --tests
--list` (rc 0). It has 904 occurrences: the 901 `set_option linter.*` and the 3 `maxRecDepth 4000`.
The probe files are not in this release, so their 9 occurrences are gone.

`lean/lakefile.toml` sets five elaboration and printing options and no extra-argument field.

`cert/check_no_sorry.py` now treats these patterns as errors in its scope, and it accepts only
`linter.*` and `maxRecDepth` options. Planted violations in a scratch tree each give rc 1, and the
real tree gives rc 0.

## 12. Mathlib cache comparison (Mac)

In a scratch directory:
- Mathlib was fetched at the pinned revision, and Lake fetched its eight dependencies at the
  manifest's revisions.
- `lake exe cache get` then ran with `MATHLIB_CACHE_DIR` set to an empty directory. It downloaded
  9 135 files from `https://cache.mathlib.org` (46 s, rc 0), and 18 `Cache/*` modules were built
  locally.

The SHA-256 of every build file was then compared with the project's build, path by path:

| kind | files | identical | different |
|---|---|---|---|
| `.olean` (Mathlib 8 749, dependencies 404) | 9 153 | **9 153** | 0 |
| `.olean.server`, `.olean.private`, `.ilean`, `.ir`, `.sig` | 9 153 each | all | 0 |
| `.hash` | 54 918 | 54 917 | 1 |
| `.trace` | 9 153 | 9 134 | 19 |

The 20 differences are Lake metadata, not build products:
- the `.hash` file writes the same number with leading zeros;
- the 19 `.trace` files differ only in absolute paths recorded in the build log.

The `.olean` files behind all 20 are identical. So the project's Mathlib and dependency `.olean`
files are byte-identical to the official cache for the pinned revision.

## 13. Header test (Mac)

This test asks whether a change to a file header changes the export.
- **Setup.** A scratch copy of the tree, with a clone of the built `.lake`. Before any change, its
  export gave `521275dd…24e9`.
- **The change.** In `lean/Hilbert16/ShiFamily.lean` only the header comment changed: the author
  name on lines 2 and 4. The file has the same line count and is 8 bytes shorter. `ShiFamily` is
  imported, directly or not, by 543 of the 563 modules of the root import closure.
- **The rebuild.** The layered build (`SET=all`, at `nice -n 19`) ended with 577/577 modules done,
  every batch rc 0, no timeout, and then "All targets up-to-date (8327 jobs)". `ShiFamily.olean`
  changed from 1 204 064 to 1 204 144 bytes.
- **The re-export** (same command): rc 0, no `PANIC`, 392 068 407 bytes, 7 360 840 lines, SHA-256
  `521275ddfb85679da3ddd30a233daf8f59220c2f9e1d705f4737a80efec424e9`. `cmp` against the export made
  before the change: identical.
- **Interruption.** Batches were slow while the machine was closed. The build was stopped between
  batches and resumed with 3 processes; finished modules were skipped. The wall times are not a
  clean measurement.

This tested one header in one closure module. The reference build of the release tree, with all
the header changes, confirms the rest: its exports are byte-identical (section 2).

## 14. Literal census (Mac)

`python3 cert/literal_census.py EXPORT.ndjson... --ie 9039` counts the top-level expression records
whose payload is `natVal` or `strVal`, the two literal records of lean4export 3.1.0. It also counts
the Nat literals above 2⁶³ − 1 and gives the largest bit length. No literal is exactly 2⁶³.

| export | SHA-256 | `natVal` | `strVal` | Nat > 2⁶³ (of which ≥ 2⁶⁴) | largest |
|---|---|---:|---:|---:|---:|
| final | `521275dd…24e9` | 178 419 | 200 | 161 464 (160 382) | 701 bits |
| solution | `9c3b653f…0b41` | 178 419 | 200 | 161 464 (160 382) | 701 bits |
| challenge | `d322b765…dc16` | 69 | 82 | 0 | 33 bits |
| cycle-4 corollaries | `881dbfd4…b808` | 44 609 | 200 | 35 551 (35 165) | 701 bits |
| sanity | `4756256d…9231` | 81 | 189 | 0 | 33 bits |

- A plain `grep -c` gives the same `natVal` and `strVal` counts on the first three files.
- Expression 9039 of the final export is the String literal `"Lean"`.
- For the final, solution, challenge and cycle-4 exports, these figures agree with an independent
  census of the same files. The sanity export was not part of that census.
- The census shows that large numerals and String payloads reach the checkers. It does not show
  how often a checker computes with them.

The checkers use three implementations of large-number arithmetic:
- GMP, through the Lean runtime: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-leche`
  and the Comparator's kernel step;
- `num-bigint`, in `nanoda`;
- con-ron's own.

Each of the three final theorems was accepted by checkers from all three families. Agreement still
rests on Lean's logic, the three axioms, a faithful export and correct execution on these hosts.

## 15. Other export: the cycle-4 corollaries (Mac)

Export `881dbfd4…b808` (section 2), from the reference build, with exactly the three standard
axioms. Both checkers ran alone, with 8 jobs.

| checker | verdict | rc | count | wall | peak memory |
|---|---|---|---|---|---|
| `con-ron --verified --jobs=8` | **accepted**: "accepted 61117 declarations (--verified)" | 0 | 61 117 | 323 s | 10.4 GB |
| `con-leche --verified --jobs=8` | **accepted**: "accepted 61117 declarations (--verified)" | 0 | 61 117 | 822 s | 9.4 GB |

## 16. What is still pending

- Qualified human review of the definitions and the final statements. None of the checks above
  shows that the definitions in `Basic.lean` mean what the mathematical literature means.
- Qualified human review of the other definitions of a limit cycle in `lean/Hilbert16/Robust/`
  (section 17).

## 17. v1.1.0: the robust export

Version 1.1.0 adds 23 modules, all outside the closure of `four_le_hilbertNumber_two`:
- 18 in `lean/Hilbert16/Robust/`: the bound under three other definitions of a limit cycle
  (OpenAI's, Perko's, and isolation from every periodic orbit that meets a neighbourhood);
- 5 in `lean/Hilbert16/Sanity/`: the same-period control, the orbit controls and three files of
  mutants.

They are imported by a second root, `lean/Hilbert16Robust.lean`, in a second library
`Hilbert16Robust` (`allowNonModules = true`). Both libraries are default targets of
`lean/lakefile.toml`; nothing else in it changed. `lean/Hilbert16.lean` does not import the new
modules.

**Build (Mac, 2026-12-04).**
- Procedure: `lean/.lake/build` was deleted, and Mathlib was kept. Then `nice -n 10 lake build`
  (both default targets) ran under a memory guard that kills the build when available memory falls
  under 1500 MB.
- First segment: the guard stopped the build after 636 s, at 1 189 MB available, with 14 `lean`
  processes of about 2.7 GB each running. The build was resumed with `LEAN_NUM_THREADS=6`, which
  kept at most 6 `lean` processes; finished modules were not rebuilt.
- Result: rc 0, "Build completed successfully (8385 jobs)", after 3 270 s in the second segment, so
  3 906 s (1 h 05 min) of build time in all. Peak memory 3.88 GB, from `time -l` of the second
  segment.
- Scope: 590 modules, the two roots and 588 modules under `lean/Hilbert16/`. The seven
  `AxiomAudit*` files and the three modules that neither root imports (the two negative tests and
  `Sanity/YuZengExplicit`) are not default targets.
- Warnings: the same 15 556 warnings in the same 507 modules of `Hilbert16` as in the build logs of
  the same tree before the clean build. The 23 new modules and `Hilbert16Robust` have no warning.

**Build (Linux).** GrokBot built the tree before the fix of `cert/check_no_sorry.py` (below) from
scratch with the build script of section 3.
- 599 modules, each with rc 0. Wall 52 h 45 min at 28% CPU, which includes VM pauses. Peak 4.13 GiB.
- The script then returned rc 1, only because `cert/check_no_sorry.py` did not yet classify the 18
  `Robust` modules. On the tree with the fix (GrokBot, 2026-12-08),
  `python3 cert/check_no_sorry.py --lean --tests` gave rc 0, "NO-SORRY OK: 592 Hilbert16 modules,
  45619 constants, only propext / Classical.choice / Quot.sound used directly" (the same line as on
  the Mac), in 0:47.94, peak 2.85 GB, with no unclassified module.
- `lake build Hilbert16Robust`: rc 0, 33.5 s, the root file only.

**Regression: the final export.** On the Mac, `four_le_hilbertNumber_two` was re-exported from this
build with the command of section 2: rc 0, 20.8 s, peak 3.99 GB, no `PANIC`. The file has
392 068 407 bytes, 7 360 840 lines and SHA-256
`521275ddfb85679da3ddd30a233daf8f59220c2f9e1d705f4737a80efec424e9`, byte-identical to the export of
section 2, with the same declaration counts. The Linux build gave the same file (same SHA-256 and
size, 87 000 declarations).

**`cert/check_new_modules.sh`.** It compiles each of the 23 modules with the project options and
`-DwarningAsError=true`, one `lake env lean` per module, in dependency order, and checks that order
first. A module passes only if `lean` exits 0, prints nothing on stderr, and prints on stdout only
`#print axioms` results and the `linter.hashCommand` notice. On the clean build: "ALL 23 OK", rc 0,
48 s, each module in 1 to 4 s. Control: an unused variable added to `Sanity/Mutants/Count.lean`
gave FAIL and rc 1; the file was then restored to its SHA-256.

**Axiom audit.** `lake env lean ../cert/robust_axiom_audit.lean`, with 26 `#print axioms`: rc 0,
2 s. All 26 theorems, those listed in `cert/robust_names.txt`, depend on exactly `propext`,
`Classical.choice` and `Quot.sound` (`cert/robust_axiom_audit.txt`).

**Frozen statements.** `python3 cert/check_robust_frozen.py` compares seven files with the frozen
copies in `cert/robust_frozen/`, whose SHA-256s are in `cert/robust_frozen/SHA256SUMS`.
- The two target files, `Robust/PerkoLimitCycles.lean` and `Robust/MeetsLimitCycles.lean`, were
  fixed before their proofs and contain definitions and statements only. They must be
  byte-identical to the frozen copies.
- The five control and mutant files are first stripped with the `strip` function of
  `cert/check_sanity_frozen.py`, loaded from its source. One change is made outside that code: the
  ` :=` of every line that starts with `let` is masked, so that a statement containing `let` is not
  cut.
- Result: all seven IDENTICAL, rc 0. `python3 cert/check_sanity_frozen.py`, unchanged: all three
  v1.0 files IDENTICAL, rc 0. Control: a statement changed in a scratch copy of the tree gave
  DIFFERS and rc 1.

**`cert/check_no_sorry.py`.** It now classifies the modules `Hilbert16.Robust.*` as imported by
`Hilbert16Robust` and checks them as proved, like the sanity modules: any forbidden or
metaprogramming token in them is an error, and `--lean` imports them in the logical check. Before
this fix, `--lean --tests` gave rc 1, with the 18 `Robust` modules unclassified. On the v1.1.0 tree
(Mac, 2026-12-08):

| mode | modules (lexical) | logical check | rc | wall, peak |
|---|---|---|---|---|
| plain | 563 | | 0 | 2.1 s |
| `--lean` | 563 | "NO-SORRY OK: 590 Hilbert16 modules, 45547 constants" | 0 | 20.6 s, 2.33 GB |
| `--tests` | 565 (with 2 test modules) | | 0 | 2.1 s |
| `--tests --lean` | 565 (with 2 test modules) | "NO-SORRY OK: 592 Hilbert16 modules, 45619 constants" | 0 | 4.7 s, 2.33 GB |

Every mode found 0 forbidden tokens, 0 kernel-switch or metaprogramming tokens, and no unclassified
module. Control: a `sorry` added to `Robust/MeetsImpliesContains.lean` gave "tokens sorry (NOT
EXPECTED): ERROR" and rc 1; the file was then restored to its SHA-256.

**The robust export.** On the Mac, in `lean/` under bash:

```bash
lake env leanexport Hilbert16Robust -- $(cat ../cert/robust_names.txt) > robust.ndjson
```

- rc 0, 14.1 s, peak 4.01 GB, no `PANIC`.
- 399 079 173 bytes, 7 496 891 lines, SHA-256
  `fb69941fbc1b3ebfd52ebaeb29036f49bf00ee7d6595e704f55e8c233f1f4747`.
- 87 639 declarations: 63 040 thm, 23 642 def, 948 inductive, 4 quot, 2 opaque, 3 axiom.
- `cert/ndjson_axioms.py --allow propext,Classical.choice,Quot.sound`: exactly these three axioms,
  rc 0.
- All 26 names are present, as `thm`; `four_le_hilbertNumber_two` is not in this closure.
- The Linux build gave the same file (same SHA-256 and size, 87 639 declarations).

**Checkers (Mac), 2026-12-06 18:30 to 2026-12-07 02:11.** The commands and the `nanoda.json`
configuration are those of section 6, on the robust export. Its SHA-256 was re-checked before each
run, and the nine binaries matched section 1. Unlike section 6, the exit status of every run,
including `leanchecker-paranoid`, was recorded by the runner.

The runs were also concurrent, in two lanes:
- lane A: `leanchecker`, `leanchecker-paranoid` and `lean4lean`, all three started together;
- lane B: `con-ron`, `con-leche` and `nanoda`, one after another, while lane A ran.

Every run was at `nice -n 10`, under a memory guard (kill under 1500 MB available). The guard never
fired; the lowest available memory was 6 093 MB. Because of the concurrency, **the wall times are
not comparable with those of section 6**; they were from 16% to 46% longer.

| checker | verdict and output | rc | count | wall | peak memory | start, end |
|---|---|---|---|---|---|---|
| `con-ron` | **accepted**: "con-ron: accepted 87639 declarations (--verified)" | 0 | 87 639 | 1 781 s | 10.02 GB | 18:30:46, 19:00:34 |
| `con-leche` | **accepted**: "con-leche: accepted 87639 declarations (--verified)" | 0 | 87 639 | 3 536 s | 10.32 GB | 19:00:32, 19:59:29 |
| `nanoda` | **accepted**: "Checked 89628 declarations with no typechecker errors, 1 pretty printer errors: [ "Unable to print axioms", ]" | 0 | 89 628 | 15 199 s | 7.17 GB | 19:59:31, 00:12:52 |
| `leanchecker` | **accepted**: "Lean default kernel accepts the solution" | 0 | **[not printed]** | 22 347 s | 2.02 GB | 18:30:44, 00:43:17 |
| `leanchecker-paranoid` | **accepted**: "Lean default kernel accepts the solution" | 0 | **[not printed]** | 25 227 s | 2.40 GB | 18:30:45, 01:31:16 |
| `lean4lean` | **accepted**: "checked 87636 declarations" | 0 | 87 636 | 27 617 s | 2.06 GB | 18:30:46, 02:11:05 |

- Every run received 0 signals.
- The counts differ from the 87 639 export records as in section 6: `lean4lean` counts the four
  `Quot` records as one, and `nanoda` also counts constructors and recursors.
- The `nanoda` line is the same pretty-printer message as in section 6, not a type-checking error.
- The end times are those logged by the runner, a few seconds after each process ended. The runner
  logged the start of `con-leche` (19:00:32) before the end of `con-ron` (19:00:34), but by its wall
  time `con-ron` ended at about 19:00:27, so the two did not overlap.

**Checker (Linux).** The `lake check` of section 7, run by GrokBot on the robust export of the Linux
build:

| checker | verdict | rc | wall | peak memory |
|---|---|---|---|---|
| `lake check --from-export EXPORT.ndjson` (bwrap sandbox, not `--paranoid`) | **accepted**: `judgement: accepted`, `sandboxed=True`, kernel "Lean default" success, "Uses axioms: propext, Classical.choice, Quot.sound"; stderr empty | 0 | 25:51:56 (2026-12-06 18:15 to 2026-12-07 20:07) | 2.05 GB for `leanchecker` |

Interruptions:
- A first attempt at 18:11 failed before the kernel ran (rc 1 in 16 s), because bwrap could not
  create `/run/user`. GrokBot created that empty directory and reran the same command.
- During the run the VM's free memory fell to 56 MB, at 15:59 on 2026-12-07. No process was killed.

**Controls.** The controls of section 5 were not repeated: the binaries are the same, so they apply
as recorded there. As there, `leanchecker`, `leanchecker-paranoid` and `lean4lean` count only
together with the axiom audit and the content check of the same export (above). `nanoda`,
`con-leche`, `con-ron` and `lake check` check the axioms themselves.

**What is not covered.**
- No Comparator challenge was written for the new statements, by decision. The two target files
  were frozen before their proofs, but no separately written challenge pins them.
- On Linux, only `lake check` ran on the robust export; the other six checkers ran on the Mac only.
- None of these checks shows that the new definitions mean what the literature means; they await
  the same qualified review as `Basic.lean` (section 16).
