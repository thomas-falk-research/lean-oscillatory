<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Design: one consumer verification instead of two (REP-C item 5), coverage equivalence first (2026-12-02, for the owner)

Status: analysis and design only. Nothing in a workflow or a tool is changed by this document. The specification is
decision 5 of `docs/decisions/2026-12-01-session20-owner-decisions.md`; the trust decisions of
`docs/decisions/2026-11-08-ci-release-review.md` are kept (section 5.4 lists them).

Sources read: `.github/workflows/ci.yml` (job `consumer`, lines 98-125), `tools/oscint_check.py` (355 lines),
`tools/test_oscint_check.sh` (84 lines), `tools/test_oscint_check_failclosed.py`, `examples/consumer/lakefile.toml`,
`examples/consumer/ConsumerControls.lean`, `examples/consumer/ConsumerKernelControl.lean`,
`.github/workflows/release-candidate.yml`, `.github/workflows/post-release.yml`, `examples/consumer-release`,
`tools/src/inventory.rs`, `tools/src/bin/replay.rs`. All line numbers are those of the tree at c4fa51a; the checker and
the harness are byte-identical to those of b7d1db1 (the commit of the first measured run). No Lean, Lake, make or cargo
command was run for this document; the checker was run with `--no-lean` only. Durations are read from six real runs
(section 3). Words used below: **A** is the step "Downstream checker (tools/oscint_check.py) with recomputed
commitments" (`.github/workflows/ci.yml:117-122`); **B** is the step "Negative controls"
(`.github/workflows/ci.yml:123-125`), which runs `tools/test_oscint_check.sh`; **B-positive** is the harness's first
check (`tools/test_oscint_check.sh:35`). S4.2 is `OscInt.Statements.D4LimitStatement` (proved by `OscInt.d4Limit`),
S2.2 is `OscInt.Statements.StationaryPhaseStatement` (proved by `OscInt.stationaryPhase`).

## Summary

- On the checker's obligations, cover(B-positive) is a **strict subset** of cover(A): the two runs take the same code
  path with the same flags in effect, and differ only in the selected statements (A: S4.2 and S2.2; B-positive: S4.2).
  `--commitments` is a no-op (finding F5), so A does not recompute anything B-positive does not.
- B-positive has two properties A lacks, neither a checker obligation: its harness asserts the verdict line (A's step
  reads the exit code only), and it runs after the control libraries are built. A coordinated run must keep both.
- Measured on six runs, one full positive run costs 1942 to 3261 s (32 to 54 min) and the two copies cost the same
  within 26 s; the job takes 84 to 130 min. Removing one copy would have saved 38 to 42 % of the job on those runs.
- Recommended: option (ii) of section 5, the harness runs A's exact invocation once as its positive control, verifies
  it with a strict evidence predicate in the same process, writes a receipt as a record, then runs the negative
  controls; step A is removed only after the equivalence has been shown on real runs with both still present.
- Fifteen findings (section 7): three MEDIUM, twelve LOW. None shows a wrong PASS on the measured runs.

## 1. What each invocation checks

### 1.1 The two positive invocations

Both run in the same job, on the same runner, with the working directory `examples/consumer`, after `lake exe cache
get` and `lake build` of the default targets `Consumer` and `ConsumerFormula`.

| | A | B-positive |
|---|---|---|
| Called from | `.github/workflows/ci.yml:120-122`, GitHub's default shell (`bash -e`) | `tools/test_oscint_check.sh:35` through `expect` (lines 13-18), under `set -u` only |
| Interpreter | `python3` (not `-I`) | `python3` (not `-I`) |
| Arguments | `--oscint ../..`, `--statement` S4.2, `--statement` S2.2, `--expect-sha256 H`, `--commitments` | `--oscint ../..`, `--statement` S4.2, `--expect-sha256 H` |
| H | SHA-256 of `stamps/statements.json`, computed in the same command line | the same, computed at harness line 32 |
| Project (`--project`, default `.`) | `examples/consumer` | `examples/consumer` |
| Skip flags in effect | none | none |
| State of the build | after `lake build` | after `lake build` and after `lake build ConsumerControls ConsumerKernelControl` (harness line 33) |
| What the caller asserts | exit code 0 (the step fails otherwise); the output is shown in the log | exit code 0 and a line matching `^oscint-check: PASS`; on success the output is discarded and only `ok   positive: full check of S4.2 (rc 0)` is printed |

### 1.2 The flags, from the code

- `--commitments` (`tools/oscint_check.py:153`): parsed, hidden from the help, never read again. It adds nothing.
- `--fast` (lines 152, 158-159): sets `--no-kernel` and `--no-commitments`. Removes obligations O12 to O16 below;
  the verdict is PARTIAL with exit code 0 (lines 349-351).
- `--no-kernel` (lines 283-285): removes O12 to O14. `--no-commitments` (lines 329-331): removes O15 and O16.
- `--no-lean` (lines 242-246): returns before any Lean process starts. Removes O8 to O16. The statement selection
  (lines 233-241) has already run, so an unknown or unproved `--statement` still fails. Verdict PARTIAL or FAIL.
- `--expect-sha256` absent **or empty** (line 180 tests truthiness): O2 is skipped without a SKIPPED line and without
  PARTIAL (observed: `--no-lean --expect-sha256 ""` prints no pin failure). See finding F1.
- `--import M` (lines 154, 251): adds `import M` to the generated Lean file. Neither A nor B-positive uses it; the
  generated file imports `Lean` and `OscInt` only.

### 1.3 Obligations

Each obligation is a code path of `tools/oscint_check.py` with its failure message. "Per statement" means the
obligation is evaluated once for each selected statement.

| Id | Obligation | Lines | Scope |
|---|---|---|---|
| O1 | `stamps/statements.json` of the package exists (else exit 2), parses, has format `oscint-statements 1` | 164-178 | package |
| O2 | its SHA-256 equals the pinned value | 180-185 | package; only with a non-empty `--expect-sha256` |
| O3 | the project's `lean-toolchain` text equals the list's `lean_toolchain` | 190-195 | project file |
| O4 | the `mathlib` revision in the project's `lake-manifest.json` equals the list's `mathlib_rev` | 196-208 | project file |
| O5 | every listed statement file exists and its frozen SHA-256 (bytes without one trailing attribution block) equals the recorded one | 116-125, 209-218 | all statement files, not only the selected ones |
| O6 | the statement directory can be listed and holds no `.lean` file that is not listed | 132-139, 219-229 | package |
| O7 | every requested statement is in the list and has a `proved_by`; the selection | 233-241 | per requested statement |
| O8 | `lake env lean` on the generated file: a non-zero exit without result lines is exit 2, with result lines a failure | 248-267 | one process, in the project |
| O9 | the statement constant is declared in the module of its frozen file | 56-62, 254-255 | per statement |
| O10 | the proving constant exists, is a theorem, and its type is syntactically the statement constant; a result line is present | 63-66, 268-275 | per statement |
| O11 | its axioms are within propext, Classical.choice, Quot.sound | 67-68, 276-281 | per statement |
| O12 | module inventory: every `.lean` under `OscInt/` and `Blueprint/` of the package (listing errors fail; an absent Blueprint directory is a note) | 287-303 | package |
| O13 | dependency closure: the modules, outside the toolchain and Mathlib's packages, of every constant the theorem depends on are added to the replay list; a missing list or a closure constant declared in the root module fails | 69-87, 304-317 | per statement |
| O14 | kernel replay: `lake env leanchecker M` (no further flag) for every module of O12 and O13 except the root `OscInt`, one process per module, serially; accepted iff exit 0 and the output has no match of the case-insensitive pattern error, PANIC, problem | 318-328 | per module |
| O15 | the commitment producer `lake exe oscint-commit-env` runs (non-zero exit is exit 2); only this Lean producer, not the Rust one of the replay | 333-338 | one process; it may build the executable |
| O16 | the recomputed commitment (SHA-256 of the statement's `.env.txt`) equals the stamped one | 339-347 | per statement |
| O17 | verdict line and exit code: FAIL and 1 with any problem; otherwise PASS, or PARTIAL when something was skipped, both with exit 0 | 349-351 | run |

Not an obligation of the checker under any flag, and therefore of neither A nor B: the stamp directories themselves
and their signatures or timestamps (the checker reads the `sha256` and `stamp` fields of the list only); the identity
of the `lean`, `lake` and `leanchecker` binaries that actually run (O3 compares two text files); the revision actually
checked out for Mathlib (O4 reads the manifest); the `.olean` files of Mathlib and the toolchain (trusted by the
module docstring, lines 30-35); the export kernels; the build itself (the checker assumes every module of O12 and O13
has its `.olean`; in this job they exist because the import closure of the root module `OscInt` reaches all 315
`OscInt` and 29 `Blueprint` modules at c4fa51a, checked by reading the import lines, finding F15).

Environment: the checker reads no environment variable itself. Its children do: `PATH` selects `python3`, `lake`,
`lean` and `leanchecker`; `TMPDIR` selects where the generated Lean file and the commitment files go
(`tempfile.TemporaryDirectory`, line 248, outside the project); Lake and Lean read their own variables; and, because
neither caller uses `-I`, Python reads its own (`PYTHONPATH` and the like, finding F12). Working directories: the three
kinds of child process run with `cwd` set to the absolute project path (lines 256, 320, 334).

### 1.4 The coverage-equivalence matrix

Columns: A; B-positive; then the negative controls of B grouped by the path they exercise. P = partial run
(`--fast`, harness line 36, asserts exit 0 and PARTIAL). F = the eleven file and metadata controls (`--no-lean`,
lines 38-69). L = the four Lean controls (`--fast`, lines 72-78; two of them add `--import ConsumerControls`).
K = the kernel control (line 80: `--no-commitments --import ConsumerKernelControl`, a tampered copy of the list).
C = the commitment control (line 82: `--no-kernel`, a tampered copy). Cell values: **yes** = executed and must hold for
the asserted outcome; **FAILS** = the path whose failure message the control asserts; **run** = executed, but neither
its success nor its failure is asserted on its own (see finding F11); **no** = not executed.

| Obligation | A | B-positive | P | F | L | K | C |
|---|---|---|---|---|---|---|---|
| O1 list exists, parses, format | yes | yes | yes | yes | yes | yes (copy) | yes (copy) |
| O2 pinned digest | yes, but cannot fail (F1) | yes, but cannot fail (F1) | no | FAILS in "wrong pinned hash"; no in the other ten | no | no | no |
| O3 toolchain text | yes | yes | yes | FAILS in "other toolchain"; run elsewhere | run | run | run |
| O4 Mathlib revision | yes | yes | yes | FAILS in "other Mathlib"; run elsewhere | run | run | run |
| O5 statement file hashes | yes, all files | yes, all files | yes | FAILS in "edited", "text before", "changed block", "two blocks"; yes in "without the block" (F3) | run (copy) | run (copy) | run (copy) |
| O6 unlisted statement file | yes | yes | yes | FAILS in "unstamped statement file" | run | run | run |
| O7 statement pinned and proved | yes, S4.2 and S2.2 | yes, S4.2 only | yes, S4.2 | FAILS in "unknown statement", "unproved statement requested" | run, S4.2 | run, S4.2 | run, S4.2 |
| O8 Lean process | yes | yes | yes | no | run | run | run |
| O9 declaring module | yes, S4.2 and S2.2 | yes, S4.2 only | yes, S4.2 | no | FAILS in "statement from another module" | run | run |
| O10 theorem, syntactic type | yes, S4.2 and S2.2 | yes, S4.2 only | yes, S4.2 | no | FAILS in "theorem of another statement", "defeq-only type" | run (control theorem) | run |
| O11 axioms | yes, S4.2 and S2.2 | yes, S4.2 only | yes, S4.2 | no | FAILS in "extra axiom" | run | run |
| O12 module inventory | yes, the checkout: 342 modules at b7d1db1 | yes, the same listing | no | no | no | run, on the copy: statement modules only, Blueprint absent (a note) | no |
| O13 dependency closure | yes, of `OscInt.d4Limit` and `OscInt.stationaryPhase` | yes, of `OscInt.d4Limit` only | no | no | no | run, of the control theorem (adds `ConsumerKernelControl`) | no |
| O14 kernel replay | yes, every module of O12 and O13 | yes, every module of O12 and O13 | no | no | no | FAILS for module `ConsumerKernelControl`; the other modules of its list are replayed too | no |
| O15 commitment producer | yes | yes | no | no | no | no | run |
| O16 commitment equals stamp | yes, S4.2 and S2.2 | yes, S4.2 only | no | no | no | no | FAILS for S4.2 |
| O17 exit code | asserted (0) | asserted (0) | asserted (0) | asserted (1; 0 for "without the block") | asserted (1) | asserted (1) | asserted (1) |
| O17 verdict line | shown, not asserted (F4) | asserted by prefix | asserted (PARTIAL) | not asserted | not asserted | not asserted | not asserted |

The replay list of A and of B-positive is the same set of modules, by the code and not by observation: the list is
the listing of O12 united with the closures of O13 minus the root, and every non-trusted module in the closure of an
`OscInt` theorem lies under `OscInt/` or `Blueprint/`, so the closures add nothing to the listing. A's log shows
"accepted 342 module(s)" at b7d1db1; B-positive's count is not in any log, because the harness discards the output of
a passing check (finding F2).

## 2. The set relation

Taking an obligation instance as (obligation, statement or module it is evaluated on):

- **cover(B-positive) ⊊ cover(A).** Everything B-positive evaluates, A evaluates on the same inputs with the same
  code. A alone covers, for S2.2: O7, O9, O10, O11, O13 and O16 (statement pinned and proved; declaring module;
  theorem and syntactic type; axioms; dependency closure with its two failure paths; commitment). O1 to O6, O8, O12,
  O14, O15 are independent of the selection and identical in both.
- B-positive covers no checker obligation that A lacks. It does not build or import anything into the check: the
  control libraries built at harness line 33 are not imported (`--import` is absent), are not under `OscInt/` or
  `Blueprint/`, and are in no closure of an `OscInt` theorem, so they are neither loaded nor replayed.
- Two things only B-positive has, outside the checker: (a) the caller **asserts the verdict line** (by the prefix
  `oscint-check: PASS`), where A's step reads the exit code alone, which PARTIAL shares; under A's flags exit 0 implies
  PASS by lines 349-351, so this is an assertion A lacks, not a result A lacks; (b) it runs **after the control
  libraries are built**, so it also observes that building them does not disturb a passing check. A observes PASS
  before they exist, which is the state of a real downstream project.

Counting the caller's assertions and the build state as well, the relation is therefore "neither contains the other";
counting the checker's obligations, it is a strict subset.

**A single coordinated positive run dominates both if and only if it contains all of the following.**

1. A's invocation exactly: working directory `examples/consumer`, `--oscint ../..`, both statements, the pinned digest,
   no skip flag, no `--import`. Keeping the inert `--commitments` keeps the argument vector identical to the recorded
   runs; dropping it changes nothing the code does.
2. The assertions of both callers and more: exit code 0; the last line exactly `oscint-check: PASS (0 problem(s))`; one
   result line for S4.2 and one for S2.2 naming the proving theorem; the kernel line with a module count equal to the
   count the harness computes itself from the sources; one commitment line per statement; no SKIPPED line, no FAIL
   line, no second verdict line.
3. The checker's full output in the job log, as A shows it today.
4. Both build states. Recommended: run the positive check first, in A's state; then build the control libraries; then
   show that every build product the positive check consumed is unchanged (the inventory digest of section 4, taken
   before the positive run and again after the control build, equal on the package's products, and differing on the
   consumer's side by exactly the products of the two control modules). That turns "B-positive would also pass in the
   later state" from an expectation into a checked equality of inputs. The alternative, running the positive check
   after the control build, keeps B-positive's state and loses A's.
5. The standalone harness keeps doing this itself. It never accepts the absence of a positive run.

## 3. Cost: which controls are expensive, measured

How the numbers were read: step start and end from the REST endpoint `actions/runs/RUN/jobs` (fields `started_at`,
`completed_at` of each step, one-second resolution); the durations inside step B from the timestamps of the job log
(`actions/jobs/JOB/logs`), where the harness prints one `ok` line as each control finishes, so a control's duration is
the difference to the previous line. The first line's duration also contains the harness set-up and the build of the
two control libraries (line 33, output discarded), which cannot be separated. The checker's own output in step A
carries one timestamp for all lines (its standard output is a pipe and is flushed at exit), so the split of A into
Lean check, kernel replay and commitments is not measured; it can only be inferred from the controls.

Steps of job `consumer` (UTC, seconds):

| Run (attempt) | Commit | Job | Build: start, end, s | A: start, end, s | B: start, end, s | Whole job, s |
|---|---|---|---|---|---|---|
| 46911257834 (1), push to main | b7d1db1 | 143567016638 | 15:10:28, 15:21:55, 687 | 15:21:55, 15:54:17, 1942 | 15:54:17, 16:34:07, 2390 | 5041 |
| 46890243062 (1), pull request | 8101a18 | 143492219489 | 13:20:06, 13:33:21, 795 | 13:33:21, 14:11:00, 2259 | 14:11:00, 14:56:53, 2753 | 5831 |
| 46821603834 (2), pull request | 0dc4d35 | 143279358264 | 06:56:00, 07:08:16, 736 | 07:08:16, 08:02:35, 3259 | 08:02:35, 09:05:15, 3760 | 7780 |
| 46720769966 (1), push to main | ba6df4c | 142905254695 | 18:57:57, 19:08:55, 658 | 19:08:55, 19:59:56, 3061 | 19:59:56, 20:58:46, 3530 | 7273 |
| 46592820546 (1), pull request | 4495da7 | 142454601051 | 06:45:14, 06:58:06, 772 | 06:58:06, 07:52:27, 3261 | 07:52:27, 08:55:15, 3768 | 7827 |
| 46324398833 (1), push to main | ffb623e | 141539722208 | 23:38:42, 23:50:48, 726 | 23:50:48, 00:41:57, 3069 | 00:41:57, 01:40:44, 3527 | 7343 |

Inside step B (seconds; the replay accepted 342 modules in the first five runs and 313 in the last):

| Run | B-positive, with set-up and control build | Partial run | 11 file controls | 4 Lean controls | Kernel control | Commitment control |
|---|---|---|---|---|---|---|
| 46911257834 | 1949 | 7 | under 1 | 18 | 165 | 251 |
| 46890243062 | 2258 | 8 | under 1 | 19 | 186 | 282 |
| 46821603834 | 3254 | 7 | under 1 | 21 | 288 | 190 |
| 46720769966 | 3071 | 7 | under 1 | 19 | 279 | 154 |
| 46592820546 | 3254 | 8 | under 1 | 21 | 289 | 195 |
| 46324398833 | 3043 | 8 | under 1 | 21 | 265 | 190 |

What is expensive and why:

- **The positive run** (A, and again B-positive): 32 to 54 min. It starts one `leanchecker` process per module, 342 of
  them, serially (line 319), then the commitment producer. B-positive with one statement took between 26 s less and 10 s more
  than A with two: the cost does not depend on the number of statements, as the comment in
  `.github/workflows/post-release.yml` also says.
- **The commitment control**: 154 to 282 s, nearly all of it `lake exe oscint-commit-env` (the Lean check before it is
  the 4 to 8 s of a `--fast` control). Subtracting it from A gives an inferred, not measured, kernel replay of about
  1690 to 3070 s, that is 5 to 9 s per module depending on the runner.
- **The kernel control**: 165 to 289 s. It does **not** replay every module: its package copy holds only the statement
  files, so its list is the statement modules, the closure of the control theorem and `ConsumerKernelControl`. The
  timings fit about 30 modules; the exact count is not printed (the run fails by design and prints no count), so this
  number is inferred. The comment at `.github/workflows/ci.yml:100-103` ("the controls replay every module again") is
  true of B-positive only (finding F6).
- Everything else in B is under 30 s together. Nothing in B rebuilds the package; line 33 builds two small modules.

Theoretical saving of removing one positive run, on these six runs: 1942 to 3261 s (32.4 to 54.4 min), that is 38.5 to
41.9 % of the job, leaving 3099 to 4573 s (52 to 76 min). The owner's figure of 54 min is the slowest of the six.
This is a statement about past runs, not a promise: with the same commit range and module count, A took 1942 s on one
runner and 3261 s on another, a factor of 1.7, so the saving of any single future run can be anywhere in that range or
outside it, and it grows with the module count. The added work of the design below (a second `--fast` run of about
7 s, hashing the build products, two `git` calls) is not measured yet and must be measured, not assumed small.

## 4. The receipt

### 4.1 Purpose and limits, stated first

A receipt is the machine-readable record of one positive run. Decision 5 asks that a receipt consumed from an earlier
step be bound to the checkout, the build inputs, the invocation and the results, and that a stale, fabricated,
incomplete or substituted one fail. Two facts shape the design:

- **Inside one job a receipt cannot be made unforgeable.** Every step runs as the same user on the same file system
  with the same token; there is no secret a later step holds and an earlier process does not. A process that can write
  a perfect receipt can also edit the checker. So the design defends against honest mistakes and against stale or
  misplaced files completely, and against a deliberate forger only as far as recomputation reaches.
- **Recomputation reaches everything except the expensive part.** The verifier can recompute, in seconds, all of O1 to
  O13 (a `--fast` run costs 7 to 8 s) and the stamped commitments; it cannot recompute the per-module kernel results
  (O14) or, without 2.5 to 5 min, the recomputed commitments (O15, O16). Those two are exactly what a consumed receipt
  is trusted for. That residue is the reason section 5 recommends not consuming a receipt across steps at all.

### 4.2 Fields

Format `oscint-positive-receipt 1`, one JSON object, canonical form (sorted keys, UTF-8, no duplicate keys, no unknown
keys accepted by the verifier):

| Group | Fields | Recomputed by the verifier |
|---|---|---|
| Subject | repository; commit (`git rev-parse HEAD`); tree (`HEAD^{tree}`); `git status --porcelain --untracked-files=all` output, which must be empty | yes, all |
| Run | `GITHUB_RUN_ID`, `GITHUB_RUN_ATTEMPT`, `GITHUB_JOB`, `GITHUB_WORKFLOW_REF`, `GITHUB_SHA`, runner name; a 256-bit nonce chosen by the consumer before the run and handed to the producer; start and end time | yes (environment and nonce); times are informative only |
| Inputs | SHA-256 of `stamps/statements.json`; for every statement file its raw and its frozen SHA-256; SHA-256 of the project's and the package's `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | yes, all |
| Tools | SHA-256 of `tools/oscint_check.py`, of the harness and of the verifier; Python version | yes |
| Toolchain | `lean --version`, `lake --version`; the resolved paths and SHA-256 of the `lean`, `lake` and `leanchecker` binaries on `PATH`; the pin line of `toolchain.sha256` | yes |
| Invocation | the exact argument vector; the resolved working directory, project and package paths; the names and values of `PATH`, `TMPDIR` and every variable starting with `LEAN`, `LAKE`, `ELAN` or `PYTHON` | yes; the expected argument vector comes from the verifier's own configuration, never from the receipt |
| Build inventory | the module list with the semantics of `tools/src/inventory.rs` part 1 (`modules`: every `.lean` under `OscInt/` and `Blueprint/`, dotted, root modules excluded); per module the SHA-256 of its source and of its `.olean` under `.lake/build/lib/lean` of the package; the same for the consumer project's own products; one digest over the sorted lines; the verdict line of the `postbuild` preflight | yes, all (cost to be measured) |
| Results, per statement | name, label, `proved_by`, declaring module, the `OSCINT-OK` line verbatim, the axiom list, the closure module list, the recomputed and the stamped commitment with the stamp identifier | yes, except the recomputed commitment: result lines and closure lists by the verifier's own `--fast` run, the stamped commitment from `stamps/statements.json` |
| Results, per module | module name, whether it comes from the listing or a closure, exit code of `leanchecker`, SHA-256 and length of its output | the module set yes (listing united with the closures, minus the root); exit code and output no |
| Results, run | exit code of the commitment producer; the checker's complete standard output and its SHA-256; the verdict line; the exit code as the checker returned it and as the caller observed it | the output is re-parsed and must agree with every field above; the two exit codes must agree |
| Integrity | SHA-256 of the canonical form without this field | yes; detects truncation and accidental edits only, it is not authenticity |

The inventory reuses the module and product definitions of `tools/src/inventory.rs` so that one definition of "module"
and "its `.olean`" serves the replay, the preflight and the receipt. One difference must be handled, not hidden: the
checker's own listing (lines 132-139, `os.walk`) and the inventory's link-free scan can disagree on a tree with
symbolic links; the verifier requires the two enumerations to give the same set and fails otherwise.

### 4.3 Who writes, who verifies, where it lives

- **Writer.** The per-module results exist only inside the checker (it prints one aggregate line, line 328). Either
  the checker gains an opt-in option that writes the results it already has (its default behaviour and output stay
  byte-identical; it never reads a receipt), or a wrapper builds the receipt from the standard output alone, in which
  case "missing kernel result" can only be detected through the module count. The first is recommended; it changes a
  file whose SHA-256 is pinned per release, which is an owner question (section 6). The wrapper (the harness) adds
  what the checker cannot know: subject, run, nonce, tool and toolchain digests, inventory, the observed exit code.
- **Verifier.** A separate, standard-library-only program, callable in process by the harness and from the command
  line for the mutation tests. Rules: it never reads a boolean or a count from the receipt as a result; every
  recomputable field is recomputed and compared; the expected statements, flags and paths come from its own
  configuration; the verdict is derived from the parsed evidence and must also equal the recorded line exactly; an
  unknown key, a duplicate key, a missing key, a wrong type or a wrong format version fails; any exception fails.
- **Where.** In the same job only, under the runner's temporary directory, outside the workspace (so `git status` stays
  meaningful), created with mode 0600 in a directory the harness creates, opened without following links and required
  to be a regular file. It may additionally be uploaded as a build artifact for the record of decision 12; an uploaded
  receipt is never downloaded and consumed by another job or run. Cross-job consumption would need an attestation
  (`id-token: write`, `attestations: write`), which the 2026-11-08 review reserves for the release candidate.

### 4.4 Threat model

| Case | Outcome with this design |
|---|---|
| Honest mistake: a skip flag added, a statement dropped, the pin argument empty, the harness run in another directory | fails (invocation and statement set are the verifier's, not the receipt's) |
| Stale receipt: a file left by an earlier attempt, a restored cache, an artifact of another commit | fails (nonce, run and attempt, commit and tree, input digests) |
| Build changed after the positive run (a control build that rebuilt a package module, a manual rebuild) | fails (inventory digest) |
| Truncated or hand-edited receipt | fails (schema, integrity digest, re-parsed output) |
| A receipt whose booleans say PASS but whose evidence does not | fails (nothing is read as a boolean) |
| A fabricated receipt with invented kernel results, written by a process in the same job that knows the nonce | **not detected** when the receipt is consumed instead of the run; this is the residual trust of option (i) |
| A tampered checker or toolchain in the workspace | detected only against the digests the verifier pins itself (tool digest against `git`, toolchain against `toolchain.sha256`); a tampered verifier is out of scope, as a tampered checker is today (module docstring, lines 30-35) |
| Mathlib's and the toolchain's `.olean` files | trusted, unchanged from today |

### 4.5 Mutations to implement as tests

Each test starts from one valid receipt (the positive control of the verifier: it must verify) and changes one thing.
The valid receipt for the tests is produced without Lean, with a private fake `lake` as in
`tools/test_oscint_check_failclosed.py`, so the tests run in job `tools`; one further test uses the receipt of the
real run in job `consumer`. Expected failure classes are fixed strings the tests match exactly.

| # | Mutation | Expected failure class |
|---|---|---|
| 1 (owner) | no result line for a selected statement | incomplete: statement result missing |
| 2 (owner) | verdict PARTIAL (any skip flag or SKIPPED line) | verdict is not PASS |
| 3 (owner) | a different statement in place of S2.2 | statement set differs from the expected set |
| 4 (owner) | one of the two commitment results missing | incomplete: commitment missing |
| 5 (owner) | a module without a kernel result, or no kernel line at all | incomplete: kernel result missing |
| 6 (owner) | exit code not 0 (recorded or observed, or the two disagree) | exit code |
| 7 | receipt of another commit | subject: commit |
| 8 | same commit, different tree, or a non-empty `git status` | subject: tree or working tree not clean |
| 9 | another run attempt, run id, job or repository | run identity |
| 10 | replayed from an earlier successful job (valid in itself, old nonce) | nonce |
| 11 | verdict line edited: other count, trailing text, other case, or a second verdict line | verdict line not exact |
| 12 | truncated: invalid JSON, or valid JSON with a group missing | malformed or schema |
| 13 | an extra statement beyond the expected two | statement set differs from the expected set |
| 14 | a statement missing (S4.2 only, which is today's B-positive) | statement set differs from the expected set |
| 15 | wrong digest of the checker, the harness or the verifier | tool digest |
| 16 | wrong toolchain: version text, binary digest or pin line | toolchain identity |
| 17 | the receipt path is a symbolic link, a directory, or not owned by the user | unsafe path |
| 18 | an `.olean` changed, added or removed after the run | build inventory |
| 19 | module list substituted: one name replaced, duplicated or outside the listing and the closures | module set |
| 20 | argument vector differs: a skip flag, an `--import`, another `--oscint`, no pinned digest | invocation |
| 21 | another working directory or project path | invocation |
| 22 | `stamps/statements.json` or a statement file changed since the run | input digest |
| 23 | the recorded stamped commitment, or the "equal" result, disagrees with `stamps/statements.json` | commitment |
| 24 | a module with a non-zero exit code or an error word next to a PASS verdict | inconsistent evidence |
| 25 | unknown key, duplicate key, wrong type, other format version | schema |
| 26 | an axiom outside the permitted three recorded with an accepted result | axioms |
| 27 | closure list differs from the verifier's own `--fast` run | closure |
| 28 | no receipt at the given path | missing receipt (never a silent fall-back to "no positive control") |
| 29 | the stored output does not match its digest, or the re-parsed output contradicts a field | output digest or inconsistent evidence |
| 30 | integrity digest wrong | integrity |

## 5. Implementation options

### 5.1 Option (i): the harness accepts a receipt instead of re-running

Step A stays and writes a receipt; the harness gets an option naming the receipt file, verifies it, skips its own
positive line and runs the negative controls; without the option it runs its own full positive control, as today.

- For: the two steps stay visible and separately timed; A's log is unchanged; the standalone default is untouched.
- Against: a receipt is really consumed across a step boundary, so all of section 4 is load-bearing and the kernel
  results are taken from a file (the "not detected" row of 4.4); most new trusted code; CI and standalone runs take
  different paths, so the path CI uses is not the one a developer runs.

### 5.2 Option (ii): the harness's positive control becomes A's invocation; step A is removed (recommended)

The harness runs A's exact invocation once, before building the control libraries, shows its output, applies the
strict evidence predicate of section 2 in the same process, writes the receipt as a record, builds the control
libraries, checks the inventory equality of section 2 item 4, then runs every negative control unchanged. Standalone
and CI are the same command.

- For: nothing is consumed across a boundary, so the unforgeability gap of 4.1 does not arise; the positive control is
  stronger than either copy today (both statements, exact verdict, per-statement and per-module evidence, shown
  output); smallest change; the receipt and its verifier still exist and are tested by all thirty mutations, applied to
  the live result and to planted receipts.
- Against: one long step instead of two (mitigated by timestamps printed per phase and unbuffered checker output,
  which also makes the split of the positive run into its phases measurable for the first time); today a failing A stops the job before the
  controls, while the harness would go on to the negative controls and report every failure at the end, which is a
  behaviour change of the job though not of any control.

### 5.3 Option (iii): keep both, split the job

A stays in `consumer`; the negative controls move to a parallel job with its own build.

- For: wall time becomes the longer of the two jobs.
- Against: runner time rises by a build (658 to 795 s measured); the controls job either repeats the full positive run
  (no saving at all) or runs without one (against decision 5) or consumes a receipt across jobs (needs an artifact and
  an attestation, against the permissions kept in 5.4); a new job name changes the required checks. Not recommended.

Not an option under decision 5, noted for the owner: the checker replays serially while the replay tool has a bounded
worker pool (`tools/src/bin/replay.rs`). Parallel replay in the checker would cut the remaining positive run as well;
it changes a released tool and belongs to the scheduler qualification of decision 8.

### 5.4 What changes and what must not

Changes, option (ii), in three stages so that nothing is removed before it is qualified:

1. **Stage 0, no change to any workflow step's behaviour.** Add the receipt writer, the verifier and the mutation
   tests; the tests join the fail-closed self-tests of job `tools`.
2. **Stage 1, qualification, both steps present.** Step A stays exactly as it is. The harness's positive line becomes
   the coordinated run. The job costs what it costs today (B-positive was already a full run). On at least three real
   runs (a pull request, a push to `main`, and a call from the release candidate or a dispatch) the following are
   compared and recorded: A's output against the coordinated run's output line by line (statement lines, module count,
   commitment lines, verdict); the coordinated run's receipt verified; the inventory digest equal before the positive
   run and after the control build; every negative control with the same name, exit code and message as in the runs of
   section 3; `git status` clean after the build (not yet known: `lake build` may rewrite a tracked manifest); the
   measured overhead of the verifier.
3. **Stage 2, after the owner has seen stage 1.** Remove step A for pull requests and pushes. Measure again on at
   least three runs and report the saving next to the figures of section 3. Only then lower the job's time limit.

Must not change:

- The job name `consumer` (the required check `ci / consumer`, 2026-11-08 review, section 4, decision 3), the trigger
  list, the concurrency group, `permissions: contents: read`, the actions pinned by commit, `setup-lean` with the
  Mathlib cache switched off, and the time limit of 180 min until stage 2 has been measured.
- Every negative control: name, arguments, expected exit code and message (lines 36-82 of the harness). Tightenings
  suggested by findings F3 and F11 are additions for the owner to decide, not part of this change.
- `.github/workflows/post-release.yml` and `.github/workflows/release-candidate.yml`, and `examples/consumer-release`.
  Note that the release candidate calls `.github/workflows/ci.yml` on the release commit, so a change to job
  `consumer` reaches the release path. To keep that path unchanged until qualified, step A is kept, conditioned on the
  call input `ref` being set, when stage 2 removes it elsewhere; the release path then runs the old step A and the
  coordinated harness, a superset of today, at today's cost.
- The checker's default behaviour, messages, exit codes and output. Its SHA-256 is a release asset
  (`tools/check_release_pin.sh`, `tools/publish_release.sh`); any edit shows up in the next release's pins.

## 6. Open questions for the owner

1. Option (ii) or option (i)? The recommendation is (ii); (i) leaves kernel results trusted from a file.
2. May `tools/oscint_check.py`, a release asset, gain an opt-in option that writes its per-module results? Without it
   the receipt holds the module count only, and mutation 5 is detected through the count.
3. The release path: keep step A when `.github/workflows/ci.yml` is called by the release candidate until the owner
   lifts it, as proposed in 5.4, or treat the coordinated run as sufficient there at once?
4. May existing negative controls be tightened (F3: verify that the block was removed; F11: assert the problem
   count), given that decision 5 says every existing control keeps its behaviour?
5. F1: the pinned digest is derived from the file it checks, in A and in B-positive. Accept this for a path
   dependency inside one checkout (the failing path is covered by "wrong pinned hash"), or pin against an independent
   value, and which?
6. How many qualification runs, and is the receipt to be uploaded as an artifact (retention) for decision 12?

## 7. Findings

| Id | Severity | Where | Finding |
|---|---|---|---|
| F1 | MEDIUM | `.github/workflows/ci.yml:122`, `tools/test_oscint_check.sh:32`, `tools/oscint_check.py:180` | The pinned-digest check cannot fail in A or in B-positive: the expected value is the SHA-256 of the very file being checked, computed in the same command. Separately, an empty value skips the check silently (truthiness test), with no SKIPPED line and a PASS verdict. Only the control "wrong pinned hash" exercises the comparison. |
| F2 | MEDIUM | `tools/test_oscint_check.sh:15-16`, `:35` | The harness discards the output of a passing check and asserts only exit 0 and the prefix `oscint-check: PASS`. Which statement passed, how many modules were replayed and that commitments were compared are not asserted and not logged; B-positive leaves no evidence beyond one `ok` line. |
| F3 | MEDIUM | `tools/test_oscint_check.sh:44-52` | The control "frozen bytes without the attribution block" can pass without testing anything: the script has no `set -e` and ignores the exit status of the inline Python that removes the block; if the removal fails, the unmodified file passes with the same message. |
| F4 | LOW | `.github/workflows/ci.yml:119-122`, `tools/oscint_check.py:245-246`, `:349-351` | Step A is decided by the exit code, which PARTIAL shares with PASS. Under A's present flags exit 0 implies PASS; a skip flag added later would leave the step green. |
| F5 | LOW | `tools/oscint_check.py:153` | `--commitments` is inert. The step name "with recomputed commitments" suggests A does more than B-positive; it does not. `.github/workflows/post-release.yml` passes the same inert flag. |
| F6 | LOW | `.github/workflows/ci.yml:100-103` | The comment "the controls replay every module again" holds for B-positive only. The kernel control replays a short list (165 to 289 s, about 30 modules, inferred from timings). |
| F7 | LOW | `tools/oscint_check.py:240-241` | When no requested statement is valid, the selection falls back to every proved statement, so the Lean checks then run on all of them. The run still fails (line 236 or 239); the surprise is the cost and the output. |
| F8 | LOW | `tools/oscint_check.py:322` | The case-insensitive pattern error, PANIC, problem is searched in the whole `leanchecker` output: a path or name containing one of the words is a false rejection (fail-closed). Success is exit 0 with silent output, the same predicate as `tools/src/bin/replay.rs`; no success line exists to require. |
| F9 | LOW | `tools/oscint_check.py:190-208` | The toolchain and Mathlib checks compare text files of the project with the list. The binary that runs and the revision checked out are not examined; the receipt records them for that reason. |
| F10 | LOW | `tools/oscint_check.py:334` | `lake exe` may build (the producer, and anything Lake finds out of date) after the kernel replay has examined the tree, so the commitments can be computed from products the replay did not see. Nothing changes between the two in this job. |
| F11 | LOW | `tools/test_oscint_check.sh:13-18` | A negative control passes when its message occurs and the exit code is 1; other, unintended failures in the same run do not fail it. "Its own message" is asserted, "only its own message" is not. |
| F12 | LOW | `.github/workflows/ci.yml:120`, `tools/test_oscint_check.sh:15`, `tools/oscint_check.py:255` | Both callers start `python3` without `-I`. The fields of the statement list are written unquoted into the generated Lean file; with a tampered list this is command injection into Lean, within the trust the docstring states (lines 30-35). |
| F13 | LOW | `tools/test_oscint_check.sh:33` | The build of the control libraries sends all output to the null device; a failure prints one line and no cause. |
| F14 | LOW | `tools/test_oscint_check.sh:59` | "two attribution blocks" appends the last 211 bytes; 211 is the length of the first block today (checked). If the block changes, the control still fails the check, as a generic edit, without saying so. |
| F15 | LOW | `.github/workflows/ci.yml:112-116`, `tools/oscint_check.py:8-9` | The docstring asks for `lake build OscInt Blueprint` before the check; this job does not run it and relies on the root module importing every module (true at c4fa51a). A module outside that closure would fail the replay (fail-closed), not pass unnoticed. |
