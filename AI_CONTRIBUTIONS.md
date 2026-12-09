# Who did what

This file records who produced each part of this repository. The Lean proof, the definitions,
the certificate generators and the certificate data were written by AI agents. One person, Ricky
Alves, directed the project and is responsible for it. Nothing here should be trusted because of
who wrote it; the last section says what the trust rests on.

Work started on 2026-11-21. The first commit is dated 2026-11-22. This file describes the state
on 2026-12-09.

## Ricky Alves

What he did:

- Directed the work and chose which of the agents' proposals to pursue.
- Took the project decisions. They are recorded with dates in a private decision register: scope
  of the claim, verification gate, which sanity theorems to state, what enters the public tree,
  the release sequence, licence and identity.
- Carried messages between the agents. The agents did not talk to each other. Each one worked
  from the repository and from what Ricky forwarded.
- Set the agents' permissions and authorised each public act. Within those permissions, many
  commits and pushes to the private repository were made by the agents without one-by-one
  approval.
- Read the agents' reports and reviews, and decided between them when they disagreed.
- Checked by hand that the system and parameters in the Lean definitions match Yu and Zeng's
  equations (10) and (13), and checked every external work the README cites against its primary
  source.

What he did not do:

- He did not write the Lean proof, the definitions, the certificate generators, the certificate
  data, the checking scripts or the verification notes.
- He did not read the Lean code, apart from the definitions of the system and its parameters,
  which he checked against the paper. Otherwise his review was of the agents' reports and
  summaries.
- He has not yet audited the definitions and final statements himself. That is planned.
- He does not claim to have verified the mathematics independently of the machine checks.

He will write the paper himself (see "What the agents did not do").

## The agents

Model versions are given where the records show them. Where they do not, this file says so
rather than guess.

| Agent | Model | Where it ran |
|---|---|---|
| GrokBot | not disclosed by the agent | desktop assistant on a Linux virtual machine; it pushes through a cloud coding agent |
| Claude Code | Claude Opus 5.5 (commit trailers) | Mac (Apple Silicon, 36 GB) |
| ChatGPT | GPT-6.2 Astra High | chat, with read access to the repository |
| ChatGPT dot ("Dot") | not disclosed by the agent | one of OpenAI's dots, always-on ChatGPT agents that each run on their own cloud computer (https://openai.com/index/introducing-dots/); Linux, with a copy of the public repository, the GitHub connector and web search; it also read an existing build on Ricky's Mac, with his knowledge, without changing it; the v1.1.0 Lean files were delivered as text through Ricky |
| Gemini | Gemini 4 Neon High | chat, with a clone of the repository |
| Claude ("the Orchestrator") | Claude Opus 5.5 in the sessions whose commits record it; earlier sessions not recorded | chat, with repository access |
| Claude Code, reviewer sessions | Claude Fable 5.2 (commit trailers) | Mac |

### GrokBot

Definitions and early proof:

- Proposed working on Hilbert's 16th problem (according to Ricky).
- Wrote the first formalisation, of Shi's 1980 example, with the existence of the four cycles
  left as `sorry`. That file is not in the public tree.
- Wrote `PoincareFlaw.lean`, which proves that the certificate statement of that formalisation,
  and of the first Yu–Zeng target (`YuZengCertificate`), could never be met. The target
  statement used since entered in the same commit.
- Moved the computation to Yu and Zeng's parameters. The recorded reason: with λ = −10⁻²⁰⁰ and
  ε = −10⁻⁵² (Shi's system as given by Galias and Tucker), floating-point computation loses
  precision.
- Wrote `Basic.lean`, which holds the definitions of periodic orbit, limit cycle and Hilbert
  number that every theorem here depends on.
- Wrote milestones M0–M5 of the proof: the numeric core, the certified Taylor steps and the
  Poincaré maps of cycles 1–3, with their generators.
- Wrote the divided-difference uniqueness argument for cycles 1 and 2: `Ode/DividedDiff.lean`,
  the generator `gen_m5_divdiff.py`, the generated `YuZengC1D*` and `YuZengC2D*` modules and
  their data.
- Wrote the order-2 part of the uniqueness argument for cycle 3: by hand, `Ode/Order2.lean`,
  `Pair2Step.lean`, `Pair2Chain.lean` and `Pair2Seg.lean`; and, generated, the 250 `YuZengC3D*`
  modules with their generator.
- Wrote the axiom audits `AxiomAudit.lean`, `AxiomAuditM5.lean`, `AxiomAuditC3.lean`,
  `cert/axiom_audit.txt` and `cert/ndjson_axioms.py`.

Certificates and data:

- Wrote the external Arb/Lohner certificates of M0 (`cert/lohner.py`, `rigorous_poincare.py`,
  `certify_bracket.py`, `domain_certificate.py`, `m0_brackets.json`).
- Wrote the generators and produced the certificate data for the cycle-4 legs, with the Python
  pre-checks used to choose parameters. This is data, not hand-written Lean.

Comparator challenges:

- Wrote both challenges for the three final theorems. **The agent that wrote the challenges is
  the agent that wrote the definitions.**
- The accepted Comparator run used the first challenge. Its statement 1 follows "section 8.1 of
  the manuscript", a private agent-written draft whose version is not recorded. Statements 2
  and 3 follow the specification Ricky relayed. Its seven system definitions are copied from
  the proof's `ShiFamily.lean`, because Comparator compares kernel terms.
- The second challenge (v3) also carries a literal copy of the `Basic.lean` definitions, which
  is why it imports only Mathlib.

Verification on Linux:

- Ran the from-scratch build, the export (byte-identical to the Mac's) and the axiom audit.
- Ran sandboxed `lake check --from-export`, `leanchecker-paranoid` and `leanchecker` on the
  final export: all accepted.
- Ran Comparator on the solution export against the first challenge: accepted.
- Ran six Comparator controls: all behaved as expected.
- Ran Comparator against the v3 challenge: accepted. The other Linux checker runs were not yet
  done at the date of this file.
- Wrote the Linux build and checker scripts, the pilot notes and the Linux notes, and fixed the
  scripts after ChatGPT's review.

Other:

- Wrote the first README and plan.
- Ran an unsuccessful T-curve search, which is not in the public tree.
- Transcribed manuscript v0.4 and wrote v0.5 with three revisions (private; see "What the
  agents did not do").
- Reviewed the publication plan as the designated adversarial reviewer, including the
  bibliography findings.
- Took part in the semantic audit described below.

### Claude Code (Claude Opus 5.5)

Proof:

- Wrote the rest of the hand-written proof: the angular hitting and tube arguments (`Angular`,
  `AngularTube`, `AffTube`, `YuZengTube`), the complete bracket certificates for cycles 1–3, the
  divided-difference chain rule and window lemmas, the cycle-4 leg maps and their composition,
  the cycle-4 bracket certificate, and the final assembly with the final theorems
  (`four_le_hilbertNumber_two`, `yuZeng_four_distinct_limitCycles`,
  `yuZeng_numLimitCycles_ge_four`).
- Wrote the generators and glue for the tube certificates, the cycle-3 top level, the cycle-4
  slice for legs 2–3, the cycle-4 closure and the cycle-4 bounds, and integrated the data
  produced on Linux.
- Wrote `OldShiCertificate.lean`, which states the old Shi certificate as a proposition and
  refutes it (`not_oldShiPoincareCertificate`), separately from `PoincareFlaw.lean`.
- Wrote the negative tests (`Tests/NegativeC123.lean`, `Tests/NegativeC4.lean`).
- Proved the 19 definition sanity theorems (`lean/Hilbert16/Sanity/`), with the auxiliary lemmas
  in `AuxODE.lean`. It did not write their statements.

Audits and controls:

- Wrote the axiom audits `AxiomAuditMain.lean`, `AxiomAuditM7.lean`, `AxiomAuditTube.lean`,
  `AxiomAuditC4Slice.lean` and `cert/sanity_axiom_audit.lean`, and the scripts `check_no_sorry`
  and `check_sanity_frozen.py`.
- Ran the scan for kernel switches and metaprogramming (`cert/meta_scan_m8.txt`).
- Wrote the toy controls for statement comparison (`cert/negctl/toy/`) and ran `con-ron` and
  `con-leche` on them.
- Compared the build's Mathlib files with a freshly downloaded Mathlib cache: 9153 identical
  `.olean` files.
- Ran the header test: changing an author line in a module of the closure and rebuilding left
  the export unchanged.
- Ran the census of numeric literals in the exports.

Verification on the Mac:

- Ran the clean reference build (575 modules) and the export.
- Ran the six external checkers on the final export, three on the solution export, two on the
  cycle-4 bounds export and two on the sanity export.
- Rehearsed the first steps of the Comparator procedure: the challenge and solution exports are
  byte-identical to Linux's. Found that `leanexport` can panic and still return 0.
- Wrote the Mac verification notes and the draft of the README.

### ChatGPT (GPT-6.2 Astra High)

- Wrote no part of the proof, definitions, generators or data, in v1.0 or in v1.1.0. The new
  Lean files of v1.1.0 were written by a different OpenAI agent, a dot (see "Changes in v1.1.0").
- Proposed the first publication plan, reviewed venue, preprint and AI-use policies, and
  contributed to the private publication planning and site copy.
- Explained from the checkers' sources why their declaration counts differ, and described the
  trusted base of the checks (which large-number arithmetic each checker uses).
- Researched progress reporting in the external checkers, without external contact.
- Reviewed the first version of the Linux build and checker scripts (six points, which GrokBot
  then fixed).
- Identified editorial and factual corrections later applied to private manuscript v0.7:
  bibliography DOIs, a date, and the wording about `con-ron`.
- Prepared a source-by-source packet for Ricky's own check of the references.
- Took part in the semantic audit described below.

### Gemini (Gemini 4 Neon High)

- Wrote no part of the proof, definitions, generators or data. Ran no Lean code and no checker.
- Reviewed the publication plan and the external policies independently.
- Reviewed the 24 draft sanity statements, concluded on paper that all 24 are true (five were
  never proved in Lean), and corrected two claims about what they test.
- Recommended promoting one statement (H2, an upper bound on a Hilbert number) into the first
  set of sanity theorems, which Ricky adopted.
- Drafted the metadata for the archive record, without the description.
- Took part in the semantic audit described below.

### Claude ("the Orchestrator")

- Wrote no part of the proof, definitions, generators or data.
- Reviewed the publication plan, consolidated the agents' reviews into the decision list that
  Ricky then decided on, and kept the status page.
- Re-checked the commits, hashes and claims each agent delivered before recording them.
- Checked that the frozen sanity statements match the drafts, and reran the frozen-statement
  check.
- Took part in the semantic audit described below, and wrote its synthesis.

### Claude Fable 5.2 (reviewer, in Claude Code)

- Wrote no part of the proof, definitions, generators or data.
- Reviewed the proof, the verification campaign and the plan with no prior context. After this
  review the project adopted the rule that a checker verdict counts for a theorem only on an
  export that contains it, and added the definition sanity theorems.
- Drafted the statements of the definition sanity theorems, without proofs. Ricky chose 19 of
  the 24.
- Reviewed the sanity proofs from a fresh clone: build, frozen-statement check, axiom audit, and
  a term-level comparison of each statement before and after proving.
- Prepared the file-by-file plan of the public tree, and the draft of this file.

### The semantic audit (ChatGPT, Gemini, GrokBot, the Orchestrator)

After a public controversy in November 2026 about an unrelated Lean proof, these four agents
checked this project for vacuous statements and for definitions that do not mean what they say.

- It covered the statement and definition layer, not the proof files: `Basic.lean`, the counting
  semantics, the final statements, the recorded axiom audit, and a lexical scan for statements
  defined as `True`.
- Among the agents, ChatGPT alone compared the formal system with Yu and Zeng's equations (10)
  and (13); Ricky later checked the same comparison by hand, against the paper and the Lean file.
  It read both negative tests without rerunning them, and supplied a C∞ counterexample about
  isolated cycles that corrected a claim in the audit.
- Gemini's first note contained errors that the others caught and Gemini retracted. The
  Orchestrator's cross-check also contained errors that the others caught and it corrected.
- GrokBot deliberately did not read `YuZengFinal.lean`, being the challenge author.

## Changes in v1.1.0

The 23 new Lean files (`lean/Hilbert16/Robust/` and the new files in `lean/Hilbert16/Sanity/`) were
written by "Dot", one of OpenAI's dots: an always-on ChatGPT agent that runs on its own cloud
computer. It worked from a copy of the public repository at commit 2c5e8cf, read the repository
through the GitHub connector, used web search for the feasibility assessments, and, with Ricky's
knowledge, read an existing build on his Mac without changing it. They were produced in stages, in
this order:
- each target statement was fixed in a file of definitions only, before its proof;
- each delivery was sent as text through Ricky;
- each file was reviewed by the Orchestrator, then saved and compiled by Claude Code.

Dot pushed nothing. On its cloud computer (Linux, Lean v4.37.0-rc1, Mathlib a495318) it compiled
several of the files and audited their axioms; in the stages with heavy certificates, it tested
some proofs only against the certificates' signatures. Its own reports of successful compilation
were not relied on: Claude Code compiled every file again, with the real imports.
- **Dot (an OpenAI dot):**
  - wrote the Lean statements and proofs (several of the target statements had been specified
    by Ricky or the Orchestrator);
  - proposed the mutation controls;
  - wrote the feasibility assessments that preceded the larger tasks.
- **Claude Code (Claude Opus 5.5):**
  - saved each file byte for byte;
  - compiled it with the project's options, warnings as errors;
  - checked axioms, line lengths, forbidden constructions and unchanged files;
  - committed on a private branch;
  - integrated the build, rebuilt and re-exported, fixed `check_no_sorry.py` for the new modules,
    and ran the six Mac checkers.
- **GrokBot:** ran the Linux clean build, reproduced both exports, and ran the sandboxed
  `lake check` on its own VM.
- **The Orchestrator:**
  - proposed each task and its target statement;
  - checked each statement against its source (the OpenAI challenge file at a pinned commit; Perko;
    Dumortier, Llibre and Artés);
  - checked every certificate number and every declaration name used against the repository and the
    pinned Mathlib;
  - re-checked each commit and hash from the repository;
  - wrote the mutation study table.
- **Gemini and GrokBot:**
  - reported textbook definitions and related work (mutation testing in other proof assistants);
  - their reports were checked against primary sources before use.
- **Ricky Alves:**
  - chose the tasks and their order;
  - read the definition and Propositions 1.21–1.22 of Dumortier, Llibre and Artés in the original
    pages himself.

## Changes in v1.1.4

The trust diagram in both READMEs (`docs/diagram/`) was drawn by Claude Fable 5.2 ("Fable") at
Ricky's request. Fable wrote the generator `docs/diagram/gen.py`, which produces the four SVG files
(English and Portuguese, light and dark). It replaces the Mermaid diagram of v1.1.3 and adds no
claim: the Orchestrator checked that its labels and arrows match that diagram, measured the contrast
of its text, and regenerated the four files from `gen.py` byte for byte.

## What the agents did not do

- The submission manuscript will be written by Ricky Alves. AI agents produced and revised
  private technical manuscript drafts, which will not be submitted or published as the paper.
  None was written by Ricky: GrokBot transcribed the first (v0.4) from a message Ricky relayed,
  whose original author is not recorded, and wrote v0.5 from it; the authors of two later
  versions are not recorded. Any later AI help with the paper's text is limited to disclosed
  copy-editing and feedback.
- They performed no public act: no publication, submission, deposit, announcement or contact
  with anyone outside the project. Each such act is Ricky's, under his separate explicit
  authorisation.
- They took no project decision. Agreement among agents was not treated as authorisation.
- They are not authors.

## Why trust does not rest on authorship

The proof was written by language models, and the certificates by untrusted programs. Neither
fact is evidence that the result is right. What supports it:

- **Lean's kernel** checks every proof in the build, including the certificate checks. The final
  theorems use only `propext`, `Classical.choice` and `Quot.sound`. The proof (everything the
  root module imports, and the sanity modules) has no `sorry`. `sorry` appears, by design, only
  in `lean/Challenge/`, `cert/negctl/toy/` and `cert/sanity_frozen/`.
- **The same export on two platforms.** From-scratch builds on macOS and on Linux gave the same
  file byte for byte. The two trees differed slightly (the Linux one predates a module outside the
  proof), and they share the toolchain and the Mathlib cache, so this is reproduction, not
  independent implementation.
- **External checkers.** `four_le_hilbertNumber_two` was accepted on the final export by six
  external checkers on the Mac, and on Linux by sandboxed `lake check`, `leanchecker` and
  `leanchecker-paranoid`. All three final theorems were accepted on the solution export by
  Comparator on Linux and by `con-ron`, `con-leche` and `nanoda` on the Mac. The exact wording
  for `con-ron` and `con-leche`, the hashes and the commands are in the verification record
  (`notes/VERIFICATION.md`).
- **Three implementations of large-number arithmetic.** The checkers use GMP through the Lean
  runtime, `num-bigint`, or `con-ron`'s own arithmetic, and each final theorem was accepted by
  checkers from all three. This reduces some shared risks without making the checks
  independent.
- **Negative tests and controls.** Deliberately wrong certificates are rejected, and the six
  Comparator controls behaved as expected.
- **Definition sanity theorems.** 19 small theorems test the definitions of periodic orbit, limit
  cycle and Hilbert number: for example, the linear centre has no limit cycle. Their statements
  were drafted by a model that wrote neither the definitions nor the proof, reviewed by a
  second, chosen by Ricky, frozen by hash, and proved by a third.
- **Review by agents that did not write the work**, where it is recorded: the Lean proof (the
  Fable review), the definitions and final statements (the semantic audit), the sanity
  statements (Gemini and the Orchestrator), the sanity proofs (Fable), the publication plan (all
  agents), and the Linux build and checker scripts (ChatGPT, six points, not necessarily line
  by line). There is no record of any agent reading the certificate generators
  (`gen_m2_steps.py` to `gen_m6_c4.py`). Only the Lean kernel checked their output, by design.

What these checks do not establish:

- They do not show that the definitions in `Basic.lean` mean what the mathematical literature
  means. The sanity theorems test some properties, not all. For example, none would catch an
  isolation clause restricted to orbits of the same period.
- The Comparator run does not add an independent reading of the definitions: the challenges were
  written by the agent that wrote `Basic.lean`.
- They do not show that the coefficients of the formal system are those of Yu and Zeng's paper.
- All the reviewers so far are language models. Models can share blind spots, and agreement
  among them is weaker evidence than it looks.

**Review by qualified people is pending.** The definitions and the final statements have not yet
been read by a specialist. Until that review is done, please treat this as a computer-checked
proof under review.
