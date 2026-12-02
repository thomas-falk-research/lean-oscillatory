<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Lessons

Read "Rules in force" at the start of every session. It distils the numbered entries below it, which keep the
history and evidence behind each rule (what happened, why it mattered, the check). Records elsewhere cite entries by
number ("lessons 44"); the numbers do not change. When a rule's reason no longer holds, propose a change to the owner
rather than ignoring it.

## Rules in force (2026-11-16)

**Already enforced by a check: nothing to remember, but do not disable or weaken the check.** Entries 2 (a checker's
verdict is its acceptance line), 3 and 15 (kernel replay on every push; the guard forbids metaprogramming entry
points), 4 (commitment canonicalisation), 5 (no stale build products), 6 (export contents before any checker), 10
(pins enforced by `make commit` and `make comparator`), 12 (`ContDiff ℝ ⊤`), 13 (projection functions excluded from the
audit), 14 and 30 (only the root module has submodules; `tools/check_entry_point.sh`), 21 (`verify-all` names missing
system tools), 27 (the guard's short-name match). Entry 7 is an observation about build repeats, not a rule.

**Order and blindness.** The claim "frozen and reviewed before proof" is what makes "machine-checked as stated"
credible, and it rests on stamps and records, not on commit order.
1. Write no proof code for a statement, in the tree or in scratch, before its stamp and its blind pre-proof review are
   answered and stamped. Proof drafts written while a route referee runs stay outside the repository. (23, 29, 42)
2. When an external packet with proofs arrives, write its record in the same session, before the statements are
   frozen: what it contained, what you compiled, when, and how the batch relates to it. State the order claim as "no
   Lean proof in the repository before the reviews were answered and stamped". (51)
3. Pre-proof referees do not prove the statements under review or lemmas of planned parts; they run numerical and
   counterexample checks only. (24)
4. Freeze the tree while a referee, `make stamp` or the final `make verify-all` runs, until every agent has ended (not
   only reported); park new files in the scratchpad, and give each referee the commit to review. (16, 25, 42)
5. The acceptance `make verify-all` runs with no other Lean process on the machine: launch referees before it starts
   or after it ends. A non-isolated run is kept and labelled, and the acceptance record is a new isolated run. (28, 49)

**Replays in a cloud session.**
6. Start the replay detached and keep the session busy with a background wait on the replay log's `finished` line,
   re-armed at the harness's two-hour limit; a container is reclaimed soon after the session goes idle. Record a
   cut-off run as partial. (49, 50)
7. Before a replay, `tools/replay_preflight.py check` must pass (`make verify-all` runs it first): free space of at
   least the part of the replay's measured footprint that is not on disk yet, plus 5 GB; it names what to delete
   (the regenerable exports under `build/`, which git ignores). While the replay runs, `tools/replay_preflight.py
   watch` logs the free space and every foreign Lean process once a minute and stops the replay below 3 GB.
   Unshallow the clone before `stamp-verify` or `verify-all`. (21, 32, 53; owner decision 2026-11-16, replacing a
   fixed floor of 15 GB)

**Sanity layers and planted controls.** A sanity layer is the only test of the frozen text itself, so its data must be
able to fail.
8. Sanity theorems go through the statement constant (or hypothesis `def`s shared with the statement), with generic
   data: distinct sets for distinct roles, nonzero and distinct coefficients, a bite instance where the hypothesis
   fails, at least one datum in each branch the statement distinguishes, and, for an explicit constant, a datum in the
   regime where the bound beats the trivial one. Data must not reduce by linearity to finitely many cases
   (`review/2026-11-15-D4U-pre-proof-answers.md`, finding 1). (11, 17, 33, 38, 47)
9. Run planted copies before the stamp. A plant counts as rejected only with semantic evidence: a compiled witness, a
   robust closing that still fails, or an exact computation. Record script-only rejections as NOT DETECTED, and say
   when a plant is a true weakening that no data can refute. (33, 44, 47)

**Checks, records and evidence.**
10. A check verifies the artefact actually used, not a proxy for it; it says what it does not cover, and it has a
    negative control on the exact path it exists for. Investigate a suspicious count before reporting PASS. (18, 22)
11. Files whose build products the trust chain hashes (statement and challenge files) are not edited for any reason,
    comments included: any byte change breaks the stamped hash. Their metadata goes in `REUSE.toml`. (39)
12. `#check` at the pin every Mathlib name a plan or statement relies on, with its full signature and the hypothesis
    used (`MathlibNames.lean`). Copy any list another tool dictates from that tool's output, with date and version.
    Elaborate a new blueprint and assembly against `import OscInt` and `import Blueprint`. (1, 8, 19, 20, 26)
13. Verifying an agent's part includes per-module `leanchecker`. (15)
14. Cite a record only by a path (and heading) that exists at the citing commit. (36)
15. Capture provenance when it happens, never from memory: per referee, the launch commit, launch and finish times and
    run time from the session record; interpreter and package versions from the running process. A recording script
    writes outside the tree, and the record is then copied in. (45, 48)
16. A pre-registered numeric protocol states its resolution argument and an a-posteriori quadrature check, and changes
    only before its first run. A grid classifier checks symmetry lines exactly, refines near small fold quantities and
    has a positive control between grid points. (34, 43)

**Sessions, pushes and CI.**
17. First action of a session: read the remote state (`git fetch`, the releases, the latest CI run on `main`) and
    record any difference from the hand-off. (31)
18. Before every push run what `tools/push_gate.py` prints (`make push-gate RUN=1` runs it): `make quick` for
    everything that is not plain documentation, which includes every status claim (STATUS, README, CHANGELOG, the
    statement prose, the API index) and every path the gate does not know; `make docs-check` for prose and records;
    the component's own tests for the two certificate checkers. Keep a pull request open for the working branch, so
    that CI runs on every push, and read the CI result of each push before the next claim (a draft pull request
    gets `ci.yml` only: the clean-runner replay needs a manual dispatch of `verify.yml` or a pull request marked
    ready). Run every new CI command line locally, verbatim, before pushing the workflow. (9, 35, 37, 40, 41, 54;
    owner decision 2026-11-16)

**Privacy (owner rule).**
19. No chats, prompts or verbatim AI-conversation text in the repository or its history: record external reviews and
    referee reports only as the lead's answers, in the lead's words. Name an external tool only in an AI-use
    disclosure. (46)

**Status words, anchors, long runs (owner decisions 2026-11-16).**
20. A STATUS row with a proving theorem says "proved in Lean" while its Replay cell says pending, and
    "machine-checked as stated" only once a replay record is cited; `make docs-check` enforces both directions. (55)
21. Stamp directories are never rewritten. The Bitcoin anchors of their OpenTimestamps proofs are upgraded copies
    under `anchors/ots/`, made and checked by `tools/ots_anchor.py` (`make anchors`), a day after a stamp at the
    latest. Every new stamp covers all earlier stamp directories, since its manifest lists every tracked file:
    stamp at least once a year, and before the earliest certificate in the authorities' chains expires (DigiCert
    Trusted Root G4, 2031-11-09, as read from the tokens on 2026-11-16). (56)
22. A detached replay lives only while the session is busy. Keep a harness background task waiting on its log; make
    each wait end by itself before the harness limit (110 minutes) and start the next one at once. A scheduled
    message does not keep the session alive. (50, 57)

**Added 2026-12-02 (owner decision, `docs/decisions/2026-12-02-session21-owner-decisions-2.md`, point 6).**
23. Removing, renaming or moving a module reconciles its build products under `.lake/build/` in the same operation;
    `make inventory` (run by `verify_all` before its first step) checks this read-only and prints the exact files; it
    never deletes. (69)
24. A repository-wide rewrite never touches records: managed lines are rewritten inside their slots only, and an
    occurrence of no class fails. (70)
25. An agent gets its own temporary directory and never deletes by pattern in a shared one; a brief says so. (71)
26. "Run every CI command locally" does not cover another tool version on the runner: read the first CI run of every
    new test and workflow line before building on it. (72)
27. A time in a record is read from a command, a commit or a tool's record at the moment of writing, never
    estimated; an estimate found later is corrected by an appended row. (73)
28. A check's verdict is its own exit status, read directly: never the status of a pipeline that ends in a pager,
    `tail`, `grep` or `tee`. Log first to a file, then read the status, then act. (74)
29. An evidence check is relative to its subject: what satisfies it must be reachable from the commit under check,
    not from another local branch, worktree or scratch reference. (75)

**Lean and Mathlib facts at this pin** (not cautions, just facts):
- `ContDiff ℝ ⊤` means analytic; write `∞` with `open scoped ContDiff`, or a numeral. (12)
- After moving a module, delete its old build outputs, or the stale-build check fails. (30)
- A public API name must not repeat an internal short name. (27)
- `HasCompactSupport.mul_left` against a pointwise lambda times out; use `tsupport_mul_subset_right` with
  `IsCompact.of_isClosed_subset`. (52)

## History and evidence (the numbered entries)

## 1. The brief's Mathlib names were wrong at the pin (2026-11-05)
`exists_smooth_zero_one_of_isClosed`, `fourierIntegral_gaussian_pi` and the import `Mathlib.Data.Real.Basic` do not
exist or are deprecated at Mathlib `56a0058`. A plan built on remembered names fails late, inside a proof agent.
Rule: every Mathlib name the plan or docs rely on is `#check`ed at the pin. Check: `MathlibNames.lean`, run by
`make lean`.

## 2. A bundled checker reported a problem and exited 0 (2026-11-05)
`lake env lean4lean OscInt.Basic` printed "found a problem … incompatible header" with exit status 0.
Rule: a checker's verdict is its acceptance line, never its exit status alone. Check: `replay` `verdict()` (unit
tests include this exact output).

## 3. The axiom audit passed a proof of `1 = 2` (2026-11-05)
A metaprogram added an ill-typed theorem under `debug.skipKernelTC`; `lake build` succeeded and `#print axioms`
reported no axioms. Only kernel replays rejected it (all seven). Rule: the axiom audit never stands alone; every
push runs the replay. Check: CI `verify-all` includes `lean-replay`; guard forbids `run_cmd`, `elab`,
`debug.skipKernelTC`.

## 4. `leanexport` shares subterms up to alpha-equivalence and binder annotations (2026-11-05)
The first commitment format included binder names; environment and export disagreed on 138 656 lines, all binder
names, binder annotations or `let` flags. Rule: a commitment covers only what both producers determine; say what is
not covered. Check: `canon.rs` test `binder_names_and_annotations_are_ignored_body_is_not`; `make commit` compares
producers byte for byte.

## 5. Stale `.olean` files are replayed (2026-11-05)
After deleting a negative-control module, `leanchecker OscInt` still checked its `.olean` and failed. The reverse
risk is worse: a replay that silently covers files no longer in the sources. Rule: replay runs only on a build
directory whose `OscInt` oleans all have sources. Check: replay step "no stale build products".

## 6. `leanchecker --from-export` accepts an empty export (2026-11-05)
An export command that failed produced an empty file, which the checker accepted. Rule: before any checker runs,
the export must contain every audited theorem as a theorem and only permitted axioms. Check: replay
`check_export()`.

## 7. `verify-all` rebuilds three times (2026-11-05)
`lean-replay` and `commit` each depend on `lean`, so one `verify-all` runs the build and the audit three times
(about 5 s each with a warm cache). Harmless now; with a large library it will cost minutes. Rule: when the build
exceeds a minute, make the audit outputs file targets so make skips repeats. No check yet (a timing, not a rule).

## 8. The comparator's required-constant list was wrong from memory (2026-11-05)
The list of constants `challenge` adds to the challenge export was written from memory; the comparator's own
`Exporting #[…]` line showed eight missing and seven superfluous. Caught by running `lake comparator` before any
proof existed (it rejected, as it must, with no solution). Rule: any list another tool dictates is copied from that
tool's output, with the date and version. Check: none automatic; the stamp records the challenge export hash, so a
later list change shows as a hash mismatch in `make comparator`.

## 9. CI was red for six pushes and I did not look (2026-11-05)
After the S1 stamp every CI run failed: (a) `comparator` correctly rejected because no proof existed yet, an
expected failure that (b) masked a real one, `stamp-verify` failing on CI's shallow checkout (the stamped commit was
absent). Both were found only when checking CI at the end of M1. Rules: an expected "not yet" is SKIPPED, never FAIL
(`challenge check` exits 3 when no challenge theorem is declared, fails on a partial solution); CI checks out full
history (`fetch-depth: 0`); after every push, read the CI result before the next claim. Check: the first two are
code (`tools/src/bin/challenge.rs`, `.github/workflows/ci.yml`); the third is a process rule with no automatic check.

## 10. Stamped commitments were recorded but never enforced (2026-11-05)
The adversarial review found that `make commit` only compared the two producers with each other and `make comparator`
judged against the newest stamp, so an edited statement plus a fresh stamp would have passed silently. Rule: a
freeze is a pin that a check enforces, not a file that exists. Check: `stamps/pins.txt`, enforced by `make commit`
(commitments and statement-file hashes against the pinned stamp) and by `make comparator` (pinned challenge stamp);
negative control recorded in `review/2026-11-05-S1-adversarial.md`.

## 11. Calibration round 1: the referee caught 4/4 planted errors, and two controls passed (2026-11-05)
Why it mattered: it is the first evidence that a FAITHFUL verdict means something (interval [0.40, 1], small n).
The reports also showed that a sanity theorem restating a hypothesis in its own words tests the restatement, not
the statement. Rule: hypotheses are bundled as named `def`s used by both the statement and its sanity theorem.
Check: none automatic yet (a lexical check that each sanity theorem mentions the statement's hypothesis defs is
possible once S2's statements exist).

## 12. `ContDiff ℝ ⊤` means analytic in this Mathlib (2026-11-05)
The S2/S3 infrastructure blueprint wrote `ContDiff ℝ ⊤` for "smooth". At Mathlib 56a0058 the smoothness index is
`WithTop ℕ∞`, so `⊤ = ω` (analytic); a compactly supported analytic function on ℝ² is zero, which made the partition
of unity part false and the cut-off part vacuous. Proof agent G3 found it by proving `¬ PartitionFacts` instead of
weakening it (rule 3 of the briefs worked). Rule: write `∞` (with `open scoped ContDiff`) for C^∞, or a numeral.
Check: guard rejects `ContDiff…`, `ContDiffOn…` followed by `⊤` (tests in `guard.rs`).

## 13. Structure projections are theorems the guard cannot count (2026-11-06)
A helper `structure` with `Prop` fields (agent H2) adds one projection theorem per field, with a source position
but no `theorem` keyword; the audit enumerated 272 theorems, the guard counted 267, and `make lean` failed (the
cross-check worked). Projections are kernel projections and carry no axioms. Rule: the audit excludes
`isProjectionFn` constants and says so in its header. Check: the count comparison in `audit.rs` stays strict.

## 14. `leanchecker` on the root module was OOM-killed (2026-11-06)
With 21 modules, `leanchecker OscInt` (which re-checks every submodule in one process) reached 13.5 GB resident and
was killed by the memory cgroup; the replay reported a FAIL with an empty message while every per-module run and all
six export kernels passed. Rule: replay per submodule only; the root module may only import. Check: `replay.rs` skips
the root; `guard.rs` rejects anything but imports in `OscInt.lean` (test `root_module_imports_only`).

## 15. "Lead-verified" was weaker than it read (2026-11-06)
The adversarial review showed that module build + guard + `#print axioms` + type check accept a `False` theorem
added by a `run_tac` metaprogram with kernel checking switched off (option name built from strings). Only kernel
replays catch it; the final claim rested on them. Rule: verifying an agent's part includes per-module
`leanchecker`, and the guard forbids metaprogramming entry points in library files. Check: guard tokens and tests
(`run_tac`, `open Lean`, `Lean.`, `set_option`, …); `replay.rs` per-module `leanchecker` including Blueprint.

## 16. Commits during a referee run blur "this commit" (2026-11-06)
Post-proof referee A started on c355ee7 and finished on d932c0d because the lead committed in between; untracked
review files would also have marked the final replay record DIRTY. Rule: freeze the tree while referees or the final
`verify-all` run (park new files in the scratchpad), and give referees the commit to review. Check: the replay record
prints DIRTY for any untracked or modified file.

## 17. Sanity witnesses must separate what a plant could swap (2026-11-06)
Calibration round 2 caught all four plants, but three reports showed that the real sanity theorems would not have:
`sanity_Fold_hyps` uses `K = K'` (blind to a `K`/`K'` swap), `sanity_D4_hyps` uses x³ + y³ with zero mixed
coefficients (blind to a wrong `ddd` index in `cubicCoeffs`), and the S2.2 sanity theorem restates its hypothesis.
Why it matters: the referee is the only line of defence against such errors when the sanity checks are degenerate.
Rule: sanity witnesses use generic data — distinct sets for distinct roles, all coefficients nonzero and distinct,
and at least one "bite" instance where the hypothesis fails and the definitions must say so. Check: none automatic;
the S4 file `OscInt/D4/Sanity.lean` follows it (coefficients (1, 2, 3, 5); elliptic case shown excluded).

## 18. A check that never looked at proofs passed everything (2026-11-06)
The first `GammaFree.lean` collected constants through `ConstantInfo.value?`, which at this Lean version returns
`none` for theorems (they count as opaque unless `allowOpaque := true`). It followed definitions and types only,
so every "Gamma-free OK" on a proof was vacuous; its negative control (`Real.Gamma_pos_of_pos`) mentioned Gamma in
its *type*, so the control could not catch this. Found when the proof's closure (4 493 constants) was barely larger
than the statement's (4 492), and referee B's independent count was 33 082. Rule: every check gets a negative
control that exercises the exact path the check exists for (here: a theorem whose type is clean and whose proof
uses Gamma), and suspicious counts are investigated before a PASS is reported. Check: `gammaProofControl` in
`GammaFree.lean` (must be rejected); after the fix the statement closure is 33 099 and `OscInt.d4ConstantPos`
43 612 constants, still clean.

## 19. The hand-off's S4.4 route needed a lemma that exists only for real rates (2026-11-06)
The hand-off planned I = Γ(2/3)/2 "by an Abel limit of `integral_cpow_mul_exp_neg_mul_Ioi`" with rate ε − i. The
name exists (as `Complex.integral_cpow_mul_exp_neg_mul_Ioi`), but its rate is `r : ℝ` with `0 < r`, so the route
would have needed analytic continuation; found by `#check` before any agent started, replaced by a real-variable
route through the Beta integral (`docs/proof-S44.md`). Why it mattered: lesson 1 checks that names exist; a name
with the wrong hypotheses fails just as late. Rule: a route's lemmas are `#check`ed with their full signatures, and
the route says which hypothesis of each it uses. Check: `MathlibNames.lean` (`#check @name` prints the signature;
the S4.4 names are added there).

## 20. A blueprint elaborated against too few imports hid a name clash (2026-11-06)
The S4.4 blueprint and assembly compiled in a scratch file importing only `OscInt.Statements.D4Limit`; the route
referee found that `OscInt.Blueprint.NormalFormFacts` already existed (`Blueprint/StationaryPhase.lean`), so the
committed blueprint would have broken the default build and every part that imports `OscInt.d4ConstantPos`. Rule:
elaborate a new blueprint and its assembly against `import OscInt` and `import Blueprint` (the environment the parts
will see) before review. Check: once committed, `make quick` builds both libraries; before that, the lead's scratch
file starts with those two imports.

## 21. A fresh machine without `zstd` and `bwrap` failed `verify-all` after 50 minutes (2026-11-06)
`verify-toolchain` (archive extraction needs `zstd`) and the `lake check --paranoid` step of `lean-replay` (sandbox
needs `bwrap`) failed on a new container; every other step passed, and after `apt-get install zstd bubblewrap` the
two failed checks passed on the same export. CI installs both, so only local runs were exposed. Rule: verify-all
checks its system tools before running anything and names the package to install. Check: `verify_all` preflight
(unit test `missing_tools_are_named`).

## 22. A downstream checker hashed the sources and trusted the build (2026-11-07)
The first `tools/oscint_check.py` checked that the statement files had their stamped hashes and that the proving
theorem had the statement's type and clean axioms. The adversarial referee passed it with a package whose statement
constant was redefined as `True` in another module, and with a theorem added under `debug.skipKernelTC`; neither
check looked at what the build actually contains. Why it mattered: the README told downstream projects this proved
they depend on exactly the reviewed statements. Rule: a check verifies the artefact that is used (the loaded
environment: the constant's module, its commitment, the kernel's verdict on the `.olean`), not a proxy for it (a
source hash), and its documentation says what it does not cover. Check: `tools/test_oscint_check.sh` (a control
for each path, including both of the referee's reproductions).

## 23. A front-end bridge drafted before its statement's review cost the "fixed before proof" claim (2026-11-07)
For F1 and F2 the lead wrote and compiled the bridge proofs (about 30 lines) in the scratch directory while the tree
was frozen for another run, then stamped and reviewed the statements. Nothing changed afterwards and both reviews
were FAITHFUL, but the order can no longer be claimed, and the docs and `OscInt/API.lean` had to say so. Why it
mattered: a short, obvious proof is exactly where the temptation is greatest and the cost of waiting smallest. Rule:
no proof code for a statement, even in scratch, before its stamp and blind review; check the assembly against the
parts only when the parts are blueprint hypotheses. Check: none automatic (scratch is outside the tree); the hand-off
lists it under process notes.

## 24. A referee proved the statement it was reviewing (2026-11-07)
In the blind pre-proof review of batch 2, referee A checked that C5 is true by proving it in its own scratch
(`simp only [disc, Cubic.discr]`) and disclosed it. Harmless here (one line, after the stamp, outside the tree), but
"no proof existed before the review" is then true only of the lead and the repository, and a referee that proves a
statement has stopped reviewing its meaning. Rule: pre-proof referee prompts say "do not prove the statements under
review; numerical and counterexample checks only", and the docs state the claim at the strength the evidence has.
Check: none automatic (referee scratch is outside the tree); the prompt template.

## 25. `make stamp` refuses a dirty tree, after the commitment step (2026-11-07)
An untracked referee prompt made `make stamp` fail at its last step, after nine minutes of commitments and exports,
so the whole target ran twice. Rule: park every new file in the scratchpad before `make stamp` (as for referee runs,
lessons 16), and commit the prompt after the stamp. Check: `stamp create` already refuses (correct); a preflight
`git status --porcelain` in the `stamp` target would fail in seconds instead of minutes (added 2026-11-10:
`make stamp-preflight`, the first prerequisite of `stamp`, with its negative control recorded in the commit message).

## 26. Mathlib renamed `Cubic.disc` to `Cubic.discr` (2026-11-07)
The plan for C5 named `Cubic.disc` from memory; `#check` at the pin found only `Cubic.discr` (and
`discr_eq_prod_three_roots`, `discr_ne_zero_iff_roots_nodup`). Caught before the statement was written (lessons 1
working as intended). Rule unchanged: `#check` before writing a statement; the new names are now used by a frozen
statement, so `MathlibNames.lean` should list them (added 2026-11-10).

## 27. The guard matches theorem names by their last component (2026-11-07)
A challenge theorem `OscInt.API.dd_eq_iteratedFDeriv` was flagged because an internal lemma
`…ImplicitAux.dd_eq_iteratedFDeriv` exists; the guard demanded a `#assert_type_is` line for a theorem not yet
declared. Conservative (a false positive, not a hole); renamed the API theorem instead of changing the guard, since a
guard change needs an adversarial review. Rule: public API names must not repeat an internal short name. Check: the
guard itself.

## 28. A referee's Lean process OOM-killed the replay (2026-11-07)
`make verify-all` on 9e5540a reported `FAIL leanchecker OscInt.API` with an empty message: the memory cgroup killed
`leanchecker` at 13.5 GB while three referees ran Lean on the same machine (one `import OscInt` was enough). The
step was correct to fail and the record cannot be used. Why it mattered: the final replay is the evidence, and a
contended machine turns it into noise (lessons 14 had the same signature). Rule: the final `verify-all` runs with no
other Lean process on the machine; referees run before or after it, never during. Check: none automatic; the replay
record names the commit and the run's isolation in its header.

## 29. A fast proof campaign outran the order claim (2026-11-07)
The statement-first order held for the Lean proofs of batch 2 (stamp, two blind reviews, then proof agents), but the
adversarial referee showed that the docs claimed more than the evidence: the reviews were not timestamped, the route
with its algebraic certificates was drafted during the review window, and the derivative-level sanity file was
written while the agents ran although the answers said "before". Why it mattered: "frozen and reviewed before the
proof" is the claim that makes "as stated" credible, and it must rest on timestamps, not on commit order. Rule:
stamp the review reports (a stamp of the tree after the review commit) before launching proof agents, and word the
claim as "statements timestamped; no Lean proof before the reviews (git order, reviews stamped at …)". Check: none
automatic; the hand-off checklist.

## 30. `leanchecker M` replays every module whose name starts with `M` (2026-11-07)
After front-end batch 2 added eight `OscInt.API.*` modules, `leanchecker OscInt.API` went from 11.5 s to an OOM kill
at 13.46 GB (limit 14.3 GB), alone on the machine. The toolchain source (`src/lean/LeanChecker.lean`) selects
`target.isPrefixOf m` and replays the matches in parallel tasks, each with its own imported environment; lessons 14
saw the same for the root. Why it mattered: the replay could not pass, and the first diagnosis (a referee's
concurrent process, lessons 28) was wrong until the step was re-run alone. Rule: no module except the root has
submodules; library code that belongs to a namespace with an entry-point module lives in another directory
(`OscInt/Front/`). Check: `tools/check_entry_point.sh` (in `make quick`), with a self-test of the detector. After moving a module,
delete its old build outputs (`.lake/build/lib/lean/<old path>`, `.lake/build/ir/<old path>`), or the replay's
stale-build check fails, as it did once on c462966 (lessons 5 working).

## 31. The hand-off described a state the owner had already changed (2026-11-08)
The session-5 brief said `main` = cb39601 with the session-4 branch unmerged and the release perhaps unpublished; in
fact PR #4 was merged (6acef2a) and v0.3.0 published hours earlier. Acting on the brief would have opened a duplicate
pull request and prepared owner steps that were already done. Rule: the first action of a session is to read the
remote state (`git fetch`, the releases API, the latest CI run on `main`) and record any difference from the brief in
the session checklist (`handover_corrections`) before planning. Check: none automatic; the checklist field.

## 32. A shallow clone made `stamp-verify` fail on the oldest stamp (2026-11-08)
The session container's clone was shallow; `make stamp-verify` stopped at `stamps/20261105T203058Z-7516eb518dce`
("ci.yml not found at 7516eb5…") because the stamped commit was not present. After `git fetch --unshallow` every
stamp verified. The check was right to fail (lessons 9 is the CI form of this). Rule: unshallow before
`stamp-verify` or `verify-all`; a stamp failure that names a missing commit is first checked with
`git rev-parse --is-shallow-repository`. Check: none automatic (an actionable message in `stamp` would be a tool
change; it needs an adversarial review, candidate for ROADMAP §4 "actionable error messages").

## 33. Sanity theorems through the statement constant, with planted controls (2026-11-08)
Both API3 pre-proof referees found that the sanity theorems restated the hypotheses (lessons 11 again), so a plant in
a statement body (`p ↦ −p`, `p ↦ 0`, `+L ↦ −L`, "everywhere") would leave them green. Answered before any proof by
theorems that take the statement constant as a hypothesis and apply it to data on which the plant makes the
discharge impossible, and by compiling planted copies (four rejected, unplanted copies accepted). Why it matters:
this tests the frozen text itself, which a restated hypothesis cannot, and it needs no re-freeze. Rule: from the next
batch on, write sanity theorems in this conditional form (or bundle each hypothesis as a `def` shared with the
statement, lessons 11), choose data that separate each new feature (generic, p ≠ 0, k ≠ 0, a sign that matters,
lessons 17), and run at least one planted copy per statement before the stamp. Check: `OscInt/Front/FamilySanity.lean`
compiles in `make quick`; the planted controls are a record (`docs/replay/2026-11-08-API3-sanity-plants.txt`), not yet
a CI job.

## 34. A quadrature rule chosen from habit would have made a pre-registered check meaningless (2026-11-08)
The first draft of the P3b protocol used composite Simpson with 4096 panels up to m = 640; its error term is O(1) there
(about 1.25 rad of phase per panel), so the check would have measured the quadrature, not the remainder. Caught while
writing the program, before the run; replaced by the trapezoid rule, which converges faster than any power for
integrands vanishing to all orders at the boundary once π/h exceeds the largest frequency. Rule: a pre-registered
numeric protocol states the resolution argument (frequency versus step) and an a-posteriori quadrature check
(|I_n − I_2n| against the quantity measured), and is revised only before its first run. Check: the protocol template
in `docs/prereg/`.

## 35. Two intermediate pushes were red; both checks were right (2026-11-08)
CI `quick` failed on e42dcd3 (the pins added ten statements to `stamps/statements.json` that `import OscInt.API` did
not yet expose; entry-point check) and on 3b05946 (proof files declared theorems named in `comparator-API3.json`
without `#assert_type_is` lines; guard). Locally only targeted commands had run before those pushes (`make
statements`, `make commit`, `lake build <module>`), not `make quick`. Both were fixed by later commits on the branch;
`main` was never red. Rule: run `make quick` before every push, including "intermediate" ones, and read the CI result
of the previous push before the next claim (lessons 9). Check: none automatic (a pre-push hook would be one).

## 36. A record cited in an answer file did not exist (2026-11-08)
The API3 answers cited "the second part of `docs/replay/2026-11-08-API3-sanity-plants.txt`" for the M2 plants; the file
had one part (one commit), and the outcome lived only in a commit message. Found by the step-5 rule referee in session
6, not by the post-proof or adversarial referees who read the same answers. Why it mattered: a waiver drafted on the
answers would have claimed controls that were never recorded. Rule: cite a record only by a path (and, for a part, a
heading) that exists in the tree at the commit that cites it; re-run and record rather than cite a commit message.
Check: none automatic yet (a link checker over `review/` and `docs/` for backticked repository paths is cheap).

## 37. One push without `make quick`, docs-only (2026-11-08)
Session 6 pushed 3581074 (memo, records, a numerics binary) before running `make quick`, on the judgment that nothing
Lean-facing changed; the run afterwards passed. The judgment was right this time and is exactly what lessons 35 says
not to rely on. Rule unchanged (lessons 35): `make quick` before every push. Check: none automatic (a pre-push hook).

## 38. Sanity data must contain every point type a statement distinguishes (2026-11-08)
The first GD sanity file tested GD and GD-C only on the elliptic umbilic x³ − 3xy², which has no fold points, so a
plant replacing "fold or nondegenerate" by "nondegenerate" passed; and every D4 datum sat at 0 inside K, so plants
evaluating the D4 conditions at 0, or requiring D ⊆ K, passed (pre-proof referees A m1, m3; B m1, m2). Answered
before any proof by x³ + y³ (folds on the axes), a translate with its D4 point at (1, 1), a D4 point outside K, and a
critical-points-only datum; 15/15 plants rejected. Rule (extends lessons 17): for each case split a statement makes
(point types, exceptional sets, inside/outside K, critical vs pointwise) at least one datum lies in each branch.
Check: the plant generator `docs/replay/plants/2026-11-08-GD/plants_gd.py.txt` (one plant per branch).

## 39. A comment changed a hash: `sorry` records its source position (2026-11-08)
Adding licence headers (comments only) to the `Challenge/` files changed all eleven challenge exports, so every
comparator configuration would have been rejected against its stamp. The challenges are statements with `sorry`
proofs, and at this Lean version each `sorry` carries its source position; shifting the file by seven lines changes
the exported term. Found by re-exporting and comparing with the stamped hashes before committing, not by assuming
"comments are inert". Rule: a file whose build product is hashed by the trust chain (statement files, challenge files)
is never edited for any reason, comments included; its metadata goes in `REUSE.toml`. Check: `make comparator`
(export hash against the stamp), and the session re-export comparison recorded with the licensing change.

## 40. Ten red CI runs went unread (2026-11-08)
Every push of session 6 failed CI at the toolchain install (an unpinned elan download during a GitHub outage); the lead
noticed only when the owner asked for a CI review. The failures were infrastructure, but a real failure would have gone
unseen just the same. Rule (lessons 9 again): read the CI result of each push before the next claim. Check: the
`verify / verdict` and `ci` checks as required status checks under branch protection (owner item).

41. **Run every new CI command line locally once, verbatim, before pushing the workflow.** The redesigned `verify`
    comparator matrix called `challenge check ROOT CONFIG STAMP`, a subcommand the tool's doc comment described but its
    argument dispatch never had; all 11 comparator jobs exited 2 on the usage message (PR #6, run 42485206068).
    actionlint cannot see this. Fixed by adding the dispatch arm; checked by running the job's exact command on
    `comparator-GD.json` (accepted, exit 0) and against a wrong stamp (exit 1).
42. **Do not write proofs in the working tree while a route referee runs; park them outside the repository.** In batch
    LE (session 7) the lead wrote the parts' proofs while the route referee was reading, and the referee saw the
    untracked files (`review/2026-11-08-LE-route-referee.md`, M1). The mathematics was not at risk, but the claim "route
    reviewed before any part was proved" was lost. Write drafts under the scratchpad until the route review is committed.
43. **A grid classifier cannot see sub-grid degeneracies; check symmetry lines and refine near small fold quantities.** The
    batch-VV classification reported QWZ m = 3 as "nondegenerate or fold everywhere" (grid 2π/2048) although the k₁ ↔ k₂
    symmetry forces exact cusp points on the diagonal wherever H₁₁ = H₁₂ (`docs/design/vector-amplitudes.md` §6). The cusp
    control was a large one; add a positive control whose cusp lies between grid points, and solve the symmetry-reduced
    equations exactly before trusting a "folds only" verdict.
44. **A planted control counts as rejected only if the planted claim is shown false.** In batch A3 the plant "constant
    10k − 12" (28 at k = 4) failed to compile against `vdCk_chain4` only because the copied proof closed with `exact this`
    against the bound 38; with `exact this.trans (by norm_num)` it compiled, so the plant was not detected (a smaller
    constant strengthens the conclusion). Rule: for every rejected plant, give semantic evidence (a compiled witness that
    the planted predicate holds or fails on the datum, a robust closing that still fails, or an exact computation), and
    record script-only rejections as not detected. Check: the A3 plant record lists the evidence per line.
45. **A recording script must not write its own output file in the tree while it records the tree's state.** The census
    spec-check record first said "tracked files modified: yes" on a clean tree: the shell had truncated the tracked output
    file before the script ran `git status`. Rule: write the record outside the tree, then copy it in, and check the
    record's commit and dirty lines before committing it. Check: the commit messages of the A3 and CENSUS records.
46. **No chats, prompts or verbatim AI-conversation text in the repository or its history (owner rule, 2026-11-10).**
    Session 9 recorded external review chats and a reviewer's packet verbatim, and a referee prompt, following the old
    CONTRIBUTING step 5. The owner had already declined to record a sweep brief. Custom prompts and conversation text
    are sensitive fingerprints that can identify people, so they count as personal data. Rule: record external reviews
    and referee reports only as the lead's answers, in the lead's own words. Paraphrase rather than quote; a short
    quotation of a paper title, of Mathlib, or of the repository's own text is fine. Never commit a prompt, the owner's
    or a referee's. Name an external tool only in an AI-use disclosure (tool and version, as COPE and ICMJE ask), never as an author
    or credit, and only where its output enters the work (as for the S5.1′ route, 2026-11-10). The lead's commit attribution trailer is unchanged; it was already on 158 commits of
    `main`. The branch history of session 9 was rebuilt without those
    files. Earlier prompts and verbatim reports on `main` are an open owner item: removing them from `main`'s history
    would invalidate every stamp. Check: none automatic yet; a candidate `make quick` check for `review/prompts/`
    additions and for transcript markers is in ROADMAP "Standing: repository hygiene".
47. **Sanity data for an explicit bound must lie where the bound beats the trivial one.** The first LE2 sanity layer
    tested T0E′ and T6E′ at t = 1/8, where 2C* > 2π and 4C*² > 4π²: the conclusions followed from |I| ≤ 2π alone, so the
    threshold plants were rejected at instance level only, and T6E′ had no bite (both blind pre-proof referees, MINOR).
    Fixed before any proof: data at t = (31/20)³ just above the usefulness threshold, with a compiled `thr_nontrivial`,
    and three T6E′ bites through the proved T6F. Rule: for a statement with an explicit constant, at least one sanity
    datum lies in the non-trivial regime (proved there), and every strengthening plant that is false gets a compiled
    witness or is recorded NOT DETECTED. Check: `thr_nontrivial` in `OscInt/Front/LatticeCubeRootSanity.lean`.
48. **Provenance facts in a record are captured when they happen, not reconstructed or copied.** Two session-10 cases.
    The HC adversarial referee could not confirm from the repository that the pre-proof and route referees had finished
    before the next commits: no answers file gave their launch commit or run time, and the lead had to recover them
    from the session record (one value in the first draft, 228 s, was wrong; the record says 239 s). And the LE2
    numerics record said "numpy 2.3.5", copied from the script's docstring, while this container runs 2.5.3. Rule:
    every answers file gives, per referee, the commit it was launched at, its launch and finish times and its run time,
    taken from the session record at the time; every numerics record prints the interpreter and package versions from
    the running process. Check: the table in `review/2026-11-12-HC-post-proof-answers.md` (finding 2); the RUNTIME line
    of `numerics/review/hc_interface_checks.py`.
49. **Referees were launched one minute after the final replay started (lessons 28 broken again).** Session 10,
    2026-11-12: `make verify-all` on e814510 started at 23:10:53; four referees were launched at 23:11:40. Three only read
    files, but the LS route referee compiled its own probe files, eleven Lean runs from 23:14:12 to 23:17:40. The lead's
    first account ("six probes, 23:14–23:20") was taken from memory, not from the session record, and was wrong; the
    lead also proposed to disclose the overlap instead of rerunning, which would have been an exception that lessons 28
    does not provide (the external reviewer of the application-chains dossier pointed this out). The run was later cut
    off by a container restart. Rule: launch referees only before `make verify-all` starts or after it ends; a referee
    prompt written while a replay runs says "do not run lean, lake or make"; a non-isolated run is kept but labelled,
    and the acceptance record is a new isolated run. Check: the replay record's header states its isolation from a
    process snapshot taken during the run (`docs/replay/2026-11-12-session10-e814510-partial.txt` records the failure).
    Follow-up, 2026-11-13: the isolated replay of 1f7d041 ran with a once-a-minute watcher (170 snapshots, no foreign
    Lean process; `docs/replay/2026-11-13-session10-A3-verify-all.txt`). Its first attempt, started as a harness
    background task, was killed by the harness's two-hour limit on such tasks; a full replay takes about 2 h 50 min, so
    it must run detached (`setsid nohup`).
50. **A detached replay dies when the cloud session goes idle (two cut-off runs, session 11).** Following lessons 49,
    `make verify-all` was started detached (`setsid nohup`) on d760beb at 11:24:21Z and on 1bc377b at 12:58:58Z, each
    time just before the lead's turn ended. Both died in the `lean` step: the session went idle at 11:24:53Z and
    12:59:28Z, the watchers' last snapshots are 11:29:25Z and 13:04:01Z, and when the session resumed the machine
    reported uptime 0. The likely cause, seen twice and not documented by the platform as far as the lead knows: the
    cloud container is reclaimed a few minutes after the session goes idle, and a detached process does not survive
    that; it survives only the harness's two-hour limit on background tasks. The third run (1bc377b), with the session
    kept busy, survived 3 h 11 min, and the fourth (35dc5c0), kept busy the same way, 2 h 56 min. Rule: in a cloud
    session, start the replay detached and also keep the session busy for its whole length with a harness background
    task that waits on the replay log's `finished` line, re-armed as soon as the harness reports it stopped at its
    two-hour limit (in the fourth run, within about a minute; a one-shot check-in scheduled just after the limit is the
    fallback). A cut-off run is recorded
    as partial with the times above. Check: the two partial records
    (`docs/replay/2026-11-14-session11-d760beb-partial.txt`, `docs/replay/2026-11-14-session11-1bc377b-partial.txt`) and
    the records of the third and fourth runs (`docs/replay/2026-11-14-session11-LS-verify-all.txt`,
    `docs/replay/2026-11-14-session11-LS-final-verify-all.txt`), whose watchers have no gap longer than two minutes.
51. **Assessing an external packet's Lean drafts before writing the statements costs the independence claim, and an
    unrecorded assessment costs the record.** Batch D4U (session 12): the lead elaborated an external packet's statement
    drafts and its blueprint (with a compiled reduction of both statements to S4.1′ and S4.2) in scratch, then wrote
    the statements fresh and followed the packet's decomposition in the route. The records first said "no proof before
    the reviews" held for the lead's Lean and that the route was the lead's; the adversarial post-proof referee found
    both overstated and no record of the packet or of the scratch work (MAJOR ×2). Rule: when a packet arrives with
    proofs, write its record (what it contained, what was compiled, when, and how the batch relates to it) in the same
    session, before the statements are frozen, and state the order claim at the strength the facts have: "no Lean
    proof in the repository before the reviews were answered and stamped". Check: `review/2026-11-15-D4U-packet-answers.md`.
52. **`HasCompactSupport.mul_left` against a pointwise lambda target times out at this pin.** Proving
    `HasCompactSupport (fun k => e k * F k)` from `HasCompactSupport F` with `hF.mul_left` spent 1.6M heartbeats in
    `isDefEq` (unifying `f * f'` with the lambda), in a file importing the whole library. Rule: derive it from
    `tsupport_mul_subset_right` (stated for the lambda) and `IsCompact.of_isClosed_subset`. Check:
    `OscInt.D4UniformAux.integrable_osc` (`OscInt/Front/D4UniformParts.lean`).
53. **A fixed number of free gigabytes is not the invariant.** Rule 7 asked for 15 GB free before a replay. The
    session machine has a 30 GB disk; after a stamp it had 11 to 12 GB free and the replay's own exports take 4 GB,
    so the rule could not be kept and was recorded as a deviation each time (session 13). What the rule protects is
    that a replay never dies on a full disk (32). Rule: require the part of the measured footprint that is not on
    disk yet plus a margin, check it by program, and log free space during the run. Check:
    `tools/replay_preflight.py --self-test`; `make verify-all` runs the preflight first.
54. **Twenty-six commits on a working branch were checked by no second machine.** `ci.yml` and `verify.yml` run on
    pull requests and on `main` only, and the session's instructions said no pull request unless asked; rule 18's
    "read the CI result of each push" could not be met and nobody noticed until a referee asked what a stranger
    could reproduce (session 13). Separately, the lead decided by judgement whether a push was "docs only", and once
    pushed with a failing docs-check. Rule: the gate script decides from the changed paths, a status claim counts
    as code, and the branch has a (draft) pull request from its first push. Check: `tools/push_gate.py --self-test`
    (13 planted cases); the CI run on the pull request's head.
55. **The status column said "machine-checked" before the replay.** The documentation check required that prefix
    for every row with a proving theorem, so rows that were only proved carried the stronger word, qualified in
    the cell and explained in a paragraph; the adversarial referee found it could mislead (session 13, batches PA
    and KL; the same wording had been used for batch D4U in session 12). Rule: two words for two kinds of evidence,
    enforced both ways by the check. Check: `tools/check_docs.py --self-test` ("status follows the replay evidence,
    both ways").
56. **Twenty-seven stamps had only pending OpenTimestamps proofs, some for eleven days.** A pending proof shows
    submission to a calendar server and depends on that server; upgrading it in place would rewrite files in stamp
    directories, which are history, so it was never done. Rule: upgraded copies out of place, checked against two
    block explorers, originals untouched. Check: `anchors/ots/LOG.txt` (54 proofs anchored, 2026-11-16);
    `tools/ots_anchor.py --self-test` (six planted defects).
57. **A replay died after two hours because the lead replaced the keep-alive by a scheduled message.** Session 13:
    the harness stopped the background task that waited on the replay's log at its two-hour limit, with a note not
    to restart a command that had the longest timeout. The lead scheduled a check-in instead of re-arming, the
    session went idle, the container was suspended about three minutes later and every process was gone
    (`docs/replay/2026-11-16-session13-PA-KL-partial.txt`). Entry 50 had already said to re-arm at once. Rule: the
    waits are built to end by themselves before the limit, so that nothing is "restarted", and the next wait starts
    in the same turn. Check: the watcher log of the replay of record has no gap longer than two minutes.
58. **A new script went up without its licence header; only the CI job `tools` runs `reuse lint`.** Session 13:
    `numerics/review/vc2_statement_checks.py` was pushed without the two SPDX lines, `make quick` and
    `make docs-check` passed locally, and the job failed on GitHub ("Files with copyright information: 1567 / 1568").
    Fixed in the next commit (header added, `reuse lint` run locally: compliant). Check before pushing a new file
    that is not covered by a `REUSE.toml` pattern: `reuse lint` in a throw-away environment, as the job does.
59. **The container restarted while nine agents and jobs were running; two referees and their computations died.**
    Session 13, about 23:57Z on 2026-11-16: the lead's shell command ended with exit code 137 and the machine came
    back with an uptime of zero minutes. Running at that moment: two blind referees, each with a heavy background
    computation of its own (a certified evaluation of a walk after 59320 steps; a full adversarial search), a second
    sanity agent just finished, and the lead's re-run of a plant generator. The cause was not measured; memory
    exhaustion is the likely one (15 GB, no swap). Nothing in the repository or in scratch was lost; the referees
    were resumed from their transcripts with an instruction not to relaunch heavy jobs, and their reports say what
    was left unfinished. Check for a brief that allows computation: a ceiling on memory and time per job, and no
    more than four compute-heavy agents at once on this machine.
60. **Three agents in one evening ran `git status` inside the repository although their briefs forbade git.** Session
    13: the sanity agent of batch HW and the proof agents FR3 and FR4 reported it themselves. Read-only and harmless
    here (the lead's `git status` was clean each time), but it is a rule broken by habit. The later briefs name the
    command explicitly ("no git command of any kind, including git status"), and the two agents given that wording
    reported no such slip.
61. **A "fresh-context" referee on the lead's machine is isolated by instruction only, and "read-only git" is not a
    list.** Session 13, post-proof round of batch HW: the adversarial referee reported that it could read the lead's
    whole scratch directory (paper routes, briefs, earlier reports, the other referees' working files); and its
    `git fsck --lost-found` wrote 41 files under `.git` although the brief said "no command that changes the
    repository". Rule from now on: (a) every packet for a referee or prover is a snapshot outside the lead's scratch
    tree, and the brief says which paths may be read; where that cannot be enforced, the answers file says
    "isolation by instruction"; (b) a brief that allows git lists the commands (`git log`, `git show`, `git diff`,
    `git ls-tree`, `git cat-file`, `git rev-parse`) and forbids every other one by name of the rule, not by
    "read-only"; (c) an agent's report that is returned as text is saved to a file by the lead at once and hashed.
62. **A usage limit stops the lead and every agent at once, without warning, and for days.** Session 13,
    2026-11-17 03:15Z to 2026-11-19 09:03Z: two of three post-proof referees were cut off mid-run and the lead with
    them. Nothing was lost, for three reasons that are rules already and are kept: the tree is frozen while agents
    run (so nothing was half-written), every unit of work is pushed before the next launch, and launch and finish
    are recorded separately (so the log showed exactly which launches had no finish). New: a long isolated replay
    is not started when the remaining allowance is unknown and other agents are running; and when agents are
    resumed instead of relaunched after such a stop, the answers file says so.
63. **A workflow file is linted only in CI (`actionlint` with `shellcheck`), like `reuse lint` in lesson 58.** Session
    13: the job `tools` failed on a style finding (SC2129) in a new workflow, one push after the local checks had
    passed. Before pushing a change under `.github/workflows/`, run `actionlint` at the version `ci.yml` installs,
    with `shellcheck` on the path (both install without root: `go install` and the `shellcheck-py` wheel).
64. **What the first review by another model family found that five same-family reviews had not (VC2, 2026-11-19).**
    (a) A count in a record header that the lead had taken with a pattern broader than the thing named (202 lines
    with the word, 201 modules). Rule: a count in a record is produced by a command that matches exactly the thing
    counted, and the command is in the log. (b) Check scripts that print FAIL and exit 0. Rule: every check script
    ends by failing the process if a check failed, and a new script is run once with a check forced to fail.
    (c) A sentence about what an author "did not know", inferred from a preprint; the published version differs.
    Rule: say what a named version of a text contains, never what its author knew. (d) Packets for a blind phase:
    the route page carried the history of earlier reviews. Rule: a page given to a blind reader ends before any
    section that restates reviews, or those sections live in another file.
65. **What the second external report found (PA, 2026-11-19): acceptance rules that were weaker than their
    descriptions.** (a) The replay driver exempted a checker's success phrase by switching its scan for
    PANIC/error/problem off for the whole output; it had been so since the first commit, through every review.
    Rule: an exemption in an output filter removes the exempt text and nothing else; every acceptance rule of a
    driver has a test whose input contains the exempt text together with something that must be rejected; the raw
    output of every checker step is kept. (b) Check scripts whose description said "at most the bound" tested "the
    bound plus 1e-25", and controls passed when a comparison was merely undecided. In a sibling script the slack
    had been deciding 46 of 120 comparisons, because the bound was below the working precision. Rule: description
    and code state the same predicate; a tolerance is named in the description and the output counts the
    comparisons it decided; a control passes only on a certified violation; a tolerance added because a test fails
    is a symptom to diagnose before it is a fix. (c) When a review finds a pattern in one file, sweep its siblings
    the same day; the pattern is rarely alone. (d) A false-alarm rate needs controls fixed and judged before the
    referee runs; rows the referee itself calls sound are not controls. (e) While fixing (a) the lead wrote into a
    comment what a tool prints before having its raw output; the sentence was false and was removed before the
    commit. A statement about a tool's output is a number like any other: after the command.
66. **What the last three external reports found (FR, KL, HW, 2026-11-19).** (a) The lead departed from a rule
    of the owner and wrote it down as compliance: sanity-layer MAJORs answered without a re-freeze in six batches,
    with the sentence "step 5 reserves a new statement for findings against the statement" in three answer files.
    No post-proof referee of those batches, all of the lead's model family, reported it. Rule: before an answers file
    says what a rule allows, the rule's text is quoted in it; a departure is named as one and goes to the owner
    the same day. (b) A clarification that was false (KL-F, the empty sum), endorsed by a referee, the lead and
    three later reviews. Rule: a sentence of the form "the hypothesis matters only when ..." is checked by
    writing the conclusion without the hypothesis in every degenerate case of the binders, empty ones first.
    (c) Rounded numbers written as bounds ("1.6208 at most", "0.03041, not a violation"). Rule: a number called a
    bound is rounded in the safe direction and comes from exact or enclosure arithmetic; a comment that compares
    two floating-point values says so. (d) A header describing code that was never written, and a comparison
    whose ten sample values were nine zeros. Rule: a description of a script is written after the script and
    checked against it; a comparison reports how many of its values are nonzero. (e) A second miscount in the
    same record header (22 comparator jobs; 23). Lesson 64a was already the rule; a header written from memory
    breaks it every time. (f) "Exchangeable" used where independence is needed, and pooled figures over rounds
    with different scoring rules: an interval is quoted only with the sampling model that gives it, and never
    pooled across designs. (g) The raw output kept since lesson 65 showed at once two facts no record had: a
    checker's standing "pretty printer errors" line, and a timing notice that makes a step's output differ from
    run to run.
67. **Attribution inside the files, and what it took (2026-11-19).** (a) The files that matter most, the frozen
    statements, were the ones that named no author: they were created without a header and the pin froze them
    that way. Rule: a new statement file, and a new record, is written with its copyright and licence lines; a
    central `REUSE.toml` entry is for machine output only. (b) A frozen file can be extended without weakening its
    pin if the extension is a constant of the tools at the end of the file and the pin is on the bytes before it;
    the proof that it is inert is the tools' own recomputation (commitments, challenge exports), not an argument.
    Before changing how a pin is compared, list every consumer of the pinned hash: here there were three, one of
    them a script that downstream users copy, and the change breaks old copies of it. (c) The lead edited a rule
    file (the order sentence of `CONTRIBUTING.md`) while answering a review and later told the owner it had not been
    edited. Rule: `git log -p` of a rule file is read before saying anything about its state, and an edit to a rule
    file is its own commit with the owner's decision named in it. (d) Strings that look like licence tags inside
    code (constants, test patterns) fail `reuse lint`; they are wrapped in REUSE-Ignore markers. (e) A detached
    replay is stopped by signalling its process group, and the tree is checked for stray processes and a clean
    status before anything is edited.

68. **Three things the proof phase of batch SPL taught (2026-11-20).** (a) The gate cannot run in a working tree
    in which proof agents are writing: the axiom audit compares the theorems it enumerates through the imports
    with the theorems the sources declare, and a part file that nothing imports yet makes the counts differ. Run
    the gate on a clean checkout: a git worktree at HEAD with exactly the staged change applied, sharing the build
    directories by symbolic links, under the session's Lean lock. That is also the better gate, because it tests
    what the commit will contain and nothing else. (b) The lead generated agent briefs with a shell here-document
    whose delimiter was not quoted; the shell ran every code span of the brief as a command, among them `make`
    and several git commands without arguments, until one blocked. Nothing changed (checked: clean status, HEAD
    equal to the pushed commit, empty stash list), by luck and not by design: the same text named two long-running
    targets further down. Rule: text for an agent is written with the file tool or through a quoted delimiter,
    never through an unquoted here-document; after any command that misfires, the tree is checked before the next
    edit. (c) A referee's brief that says nothing about running Lean leaves the referee free to run it, next to
    provers and outside the lock. Rule: every brief names the one allowed way to run Lean, also for agents that
    are asked only to read. (d) A referee that proves parts of what it reviews is useful and changes its role:
    record it where the parts are described, and let a fresh agent rewrite what the referee wrote.

69. **Two removed modules' build products cost a four-hour run (2026-12-01, session 20; rule entered 2026-12-02).**
    On 4495da7 the sources of two draft modules had been removed and their 16 build products left under
    `.lake/build/`; `make verify-all` failed closed only in the replay's stale-build step, after the expensive build
    (`docs/replay/2026-12-01-session20-4495da7-verify-all-fail-closed.txt`). The check did what it is for; it came too
    late. Since session 21 a read-only inventory with three modes (`tools/src/inventory.rs`) runs before the first step
    and names the files and the commands to move them; it never deletes (owner decision 7 of 2026-12-01).

70. **A line-wide pin rewrite changed a session log (2026-12-02, session 20).** The post-release job rewrote every
    line that matched a pin pattern and so changed one row of a past log. The correction made one definition of the
    managed pins (`tools/release_pins.py`), rewritten inside their tag slots only, with every other occurrence
    classified or failing (`docs/decisions/2026-12-02-release-pins-correction.md`).

71. **An agent's clean-up deleted a running gate's directory (2026-12-02, session 21).** An agent cleared its own
    leftovers with a pattern in the shared temporary directory and removed the directory a push gate's test was
    writing; the gate failed with an error that pointed nowhere near the cause, and was found only because the agent
    reported it. From then on every brief names a private `TMPDIR` and forbids deletion by pattern outside it.

72. **A test passed locally and failed on the runner's cargo (2026-12-02, session 21).** A new Rust test located a
    built example two directories above the test binary. That holds for the session's cargo and not for the runner's
    newer layout; the same command line had been run locally, as rule 18 asks, and proved nothing about the other
    version. The first fix still failed with a separate build directory, which the lead then reproduced locally.

73. **Four times in a session log were estimates (2026-12-02, session 21).** The lead wrote "17:02" for a commit
    made at 16:58:48Z, and three ranges from memory. Appended rows give the times from git and from tool records; the
    estimated rows stay. Rule 15 already said it for referees' provenance; it holds for every time in a record.

74. **A pipe hid a failed check, twice in one family (2026-12-02, session 21).** The lead wrote
    `make docs-check | tail -1 && git push`: the pipeline's status was `tail`'s, and a commit with a failing path
    citation was pushed. Lesson 2 (a checker's verdict is its acceptance line) and this are one rule from two sides:
    the producer's status must survive the logging. The gate is run alone, its output to a file, its status read,
    and only then anything else.

75. **A path check was satisfied by an unmerged local branch (2026-12-02, session 21).** `tools/check_docs.py` accepted
    a cited path that exists "in history", searched with `--all`; the lead's local worktree branch had the files, the
    runner's clone did not, and `quick` failed on two intermediate commits whose record cited files that entered one
    commit later (also a breach of rule 14 by the lead). The check is made relative to the commit under check, with
    a regression for a path that exists only on an unrelated local branch (owner decision of 2026-12-02).
