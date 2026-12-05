<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Session 22 closeout: session-wide adversarial review, dispositions, reconciliation, integration (2026-12-05)

Written by the lead, in the lead's words (rule 19, lesson 46). The reviewers' reports, the briefs and the transcripts
stay outside the tree, in the owner's private archive (revision 3). Labels: PROVEN, VALIDATED (with how),
CONJECTURED, PLAUSIBLE, as in `docs/lessons.md`. Owner decisions in force: `docs/decisions/2026-12-04-session22-owner-instruction.md`
and `docs/decisions/2026-12-05-session22-integration-authorisation.md`.

## 1. How the audit was run

- **Subject.** The branch `claude/beautiful-mayer-24iku4` at 5d0d94b (19 commits beyond `main` 406e3fa, 76 files),
  against the session-21 baseline 406e3fa. The acceptance replay's subject is eb0fb79.
- **Reviewers.** Six fresh-context agents, launched on 2026-12-04 from 23:57:21Z to 23:57:28Z (the session transcript's
  event times), each in its own detached worktree of 5d0d94b (created at 23:51:35Z and 23:55:33Z). They were read-only, ran no Lean, lake or make, used
  no network, and could not read the session's earlier referee reports or transcripts. Each had one area:

  | Id | Area |
  |---|---|
  | R1a | Batch SIM: statement fidelity, exact recomputation, proofs, dependencies, plants, review answers |
  | R1b | Chronology, time stamps, replay evidence, replay-subject correspondence, the obligation checkers |
  | R2 | The G0 fix: CPython behaviour, the fix, its tests, the PR34 no-op item, the records |
  | R3 | Python and Rust implementation, the SIM journey example, parity and packaging |
  | R4 | PCW mathematics and its exact checker |
  | R5 | REP-C measurements, documentation, licensing, private material, binding rules |

- The briefs and run times are in the private archive. Four reviewers could not write report files (the harness
  refused it); their reports are in their transcripts.
- **What the lead did with the reports.** The lead checked every BLOCKER, MAJOR and every MINOR that led to a change
  against the files or by rerunning the reviewer's evidence. For example, the lead reproduced R1b's first altered log
  with both checkers, and rechecked R4's ledger command and R5's earlier replay times.

## 2. Result

- **No BLOCKER.** The SIM acceptance stands. R1a recomputed every constant of both statements exactly, and found that
  the statements say what the documents say and that the proofs prove the frozen statements (PROVEN by reading and
  exact arithmetic; compilation itself rests on the recorded logs). R1b independently re-verified the replay log
  against git objects of eb0fb79.
- **Three MAJOR, all resolved or carried with an owner decision:**
  - R1b-1: both obligation checkers missed altered logs. A binding check was added (section 3).
  - R2-1: the PR34 no-op failure was recorded by name only. It now has a ledger row and a diagnosable test detail.
  - R5-1: the REP-C baseline ignored faster earlier replays. A revision of the design document corrects it.
- **Minor and note findings.** Each has a disposition below: fixed, recorded, or carried as an open obligation.

## 3. Findings and dispositions

Severity as the reviewer gave it. "Fixed" means changed in the closeout commit and checked as stated.

**R1a (SIM mathematics).**
- R1a-1 MINOR. The plant record names a second line of evidence (HOP-E on each mutant) that the script never
  computed. The record is pinned, so it is not edited. The correction is appended to `docs/statements.md`. The
  reviewer's own HOP-E evaluation of every mutant (N = 12, exact) agrees with every verdict.
- R1a-2 MINOR. "Shifted by its width" is twice the width in the code. The verdict is unchanged. Corrected by the same
  appended note.
- R1a-3 MINOR. The route says every Mathlib name was `#check`ed, but `map_ofNat` and `Real.norm_of_nonneg` are not in
  `MathlibNames.lean`. **Carried**: adding them changes a Lean input of `make verify-all`, which would break the
  reconciliation of the replay subject. Owed with the next batch.
- R1a notes, all recorded:
  - N = 8 was frozen in the same batch (owner to confirm the reading);
  - one sanity-layer lemma is used by the proof (disclosed in the route; precedent exists);
  - plant coverage is uneven (every constant is recomputed exactly, so the risk is low);
  - the README row omits the phase caveat that STATUS and the API index carry.

**R1b (chronology and replay).**
- R1b-1 **MAJOR**. Eight altered logs that show a failed or incomplete replay pass both the pre-registered check and the
  supplementary check. Examples: a SIM comparator block copied from another configuration, a stamp block naming the
  wrong commit, all commitment hashes deleted. The lead reproduced the first.
  - **Resolved:** the lead wrote a third check, labelled as written after the run (scratch `closeout/lead/binding.py`,
    SHA-256 054e3462…deea). It ties each comparator block to its configuration, pin, stamped export and targets, and
    each stamp block to its own manifest, and checks the full build, positive module times, the 136 commitments
    against their stamps, and the test binaries.
  - On the real log it passes, 6 of 6. Each of 20 altered logs is caught by at least one of the three checks.
    Recorded in `docs/replay/2026-12-04-session22-SIM-verify-all-addendum-2.txt`, with what none of the three covers.
- R1b-2 MINOR. Three cited hashes have wrong last characters: the ts.log hash in the record, and two manifest hashes in
  the log. Full values in the second addendum.
- R1b-3 MINOR. The gate and push of 5d0d94b were not recorded.
  - Evidence: `make push-gate` printed "push-gate: PASS" (it required `make docs-check`) before the push.
  - Pushed at 2026-12-04T23:26:04Z (remote-tracking reflog).
  - Recorded in an appended log row.
- R1b-4 MINOR. Corrections 1 and 8 of the first addendum were incomplete. Completed in the second addendum.
- R1b-5 MINOR. A log correction row quotes a phrase that was not in the rows it corrects. Recorded in an appended
  log row.
- R1b-6 NOTE. Commit cbb7968 edited a committed log row in place (only `|` to `\|`, disclosed then). Noted;
  CONTRIBUTING forbids it, and the next sessions append instead.
- R1b-7 NOTE. Limits of what the evidence binds: the log names no commit; times come from the local clock; the
  runner's hash was not recorded at run time. Recorded in the second addendum.
- R1b-8 NOTE. The anchors were due. **Fixed:** upgraded and checked on 2026-12-05 (section 6).
- R1b-9 NOTE. One time in the record (19:34:26Z) had no cited command output. It is backed by the session
  transcript's event time 19:34:26.950Z (second addendum).

**R2 (G0).**
- R2-1 **MAJOR**. The PR34 no-op failure was recorded by name only. It is undiagnosed, and its test reported only the
  return code and output. Facts:
  - CI run 47292227054, attempt 1, job 144903124059 on PR34 head 5873f85: 405 of 406 release-pin cases, with rc 0 in
    the case "an existing record on which HEAD, the index and the bytes on disk agree is accepted (nothing to write)".
  - Attempt 2 passed 406 of 406.
  - It is not the G0 mechanism: that one ends only in a timeout and a nonzero exit (PROVEN by reading the code).

  **Resolved as far as the closeout can:**
  - new ledger row PR34-NOOP with the identifiers and the verbatim failure;
  - the case's failure detail now names the changed snapshot keys and paths, with an unchanged predicate and a
    planted control (`tools/test_release_pins.py`, 409 cases);
  - the hand-off says to diagnose before any closure of G0-CI-22.

  The owner decides how a red post-merge CI caused only by this case is recorded.
- R2-2 MINOR. The hand-off said the cause was "proved". Precisely: the CPython 3.11 and 3.12 behaviour is read from
  the source and reproduced (exactly 65536 of 200000 bytes written); that it caused the CI failure is VALIDATED, not
  proved. The new hand-off block says so.
- R2-3 MINOR. The failure was intermittent: the same code passed CI twice before. Recorded in the hand-off, and the
  closing record must cite the new deterministic case's lines in the post-merge job log.
- R2-4 MINOR. The fix's earlier review has no answers file in the tree. This file is the in-tree record of an
  independent review of the fix:
  - root cause exact;
  - the fix covers all three call sites;
  - no deadlock with 1 MB in and out;
  - no fail-open behaviour; exit codes unchanged;
  - the regression test fails on the old code under 3.11 and 3.12 and passes on the new;
  - suite 408 of 408 at 5d0d94b under 3.11.18, 3.12.3 and 3.13.18 (VALIDATED by the reviewer).
- R2-5 MINOR. No CHANGELOG entry. **Fixed** ("Other changes (session 22)").
- R2 notes:
  - the governance was circular (resolved by the owner decision of 2026-12-05);
  - the docstrings say "up to 3.12" (3.11 and 3.12 verified affected, 3.13 fixed);
  - the suite writes a byte-code cache directory under tools/ through two subprocesses without `-B`. Git-ignored; carried.

**R3 (Python, Rust, packaging).**
- R3-1 MINOR (close to MAJOR). The packaging evidence was of 406e3fa, built before `oscint_cert.trajectory` existed;
  version 0.5.0 is unchanged.
  - **Resolved for qualification:** the lead built the wheel and sdist from the python/ tree of 5d0d94b (unchanged
    since) with the pinned build backend (setuptools 84.2.1, isolated build):
    - wheel `oscint_cert-0.5.0-py3-none-any.whl`, SHA-256 af7d6516…ba3b;
    - sdist SHA-256 2e835eaa…0680.
  - Both contain `trajectory.py`. Installed into fresh virtual environments of Python 3.11 and 3.13, with no index,
    `import oscint_cert.trajectory` resolves to the installed copy. `tests.test_trajectory` passes from the sdist
    against it: 26 tests, 2 skipped, NumPy absent. This needed the repository's fixture, example and source paths
    beside the extracted sdist, since four tests read them by path.
  - The version and the archive deficiencies are the owner's (section 7).
- R3-2 MINOR. The parity figure "1 967 inputs per backend" does not reproduce. Recomputed: the inputs itemised in the record sum to
  1 736; 1 972 runs per backend (harness 1 372 and semantic 600), with no failure. Scope limits not stated
  before:
  - the planted fault tests the success-path comparison only;
  - the semantic run does not record which Rust binary it used.
  Recorded in an appended log row.
- R3-3 MINOR. The journey test did not check level 1. A level-1 result with the opposite sign convention would still
  have passed. **Fixed:**
  - the example now requires the development label, the tolerance "met", and level-1 centres equal to the exact
    level-2 centres;
  - the test asserts those lines and the absence of "CERTIFIED";
  - a planted candidate in the opposite time convention must make the script exit 1, and does (level-1 centre
    DIFFERS, tolerance not-met).
  - Python 3.11, 3.12 and 3.13: 2 tests OK.
  - The planted test also exposed a zero lower bound in the new formatting, now handled.
- R3-4 MINOR. Level-1 intervals were printed rounded to nearest. **Fixed:** printed rounded outward to 15
  significant digits. 20 000 random rationals: lower ≤ q ≤ upper every time.
- R3-5 MINOR. Boundary details of the adapter:
  - an over-large integer site key raises `ModelError` rather than `TrajectoryInputError`;
  - a mapping cannot detect equal keys such as `0` and `False` (Python merges them before the adapter sees them);
  - integer key types are inconsistent between the two site forms;
  - the dataclass constructed directly gives `TypeError`.
  No silent wrong answer was found. **Carried** as documented limits (an interface change is outside the closeout).
- R3 notes:
  - the archive deficiencies are confirmed, plus: the sdist omits the differential tests; the long description is
    CC-BY-4.0 while the metadata says Apache-2.0;
  - the earlier installed-package runs had 6 environmental errors (tests that read source paths);
  - there is no guard if a development probability interval comes out inverted (it would signal that RES-G fails for
    that input);
  - the brief's own test command needed `-t .`.

**R4 (PCW).** Every drafted lemma is correct as stated: L0, L1a, L1b, L2, L3-real, L3-complex, L4(a)-(c) (checked
line by line by one reviewer; random exact falsification found nothing).
- R4-1 MINOR. The ledger's test command fails as written. **Fixed** to `cd experiments/pcw && python3 -m unittest -v
  test_pcw` (run: OK).
- R4-2 MINOR. The chain parameters come from the packet's reference code, not from its prose. **Fixed** in the
  README and the `chains.py` docstring.
- R4-3 MINOR. "L1a checked by the lead" has no record. **Withdrawn** from the ledger; the closeout reviewer's check
  replaces it, and it is not a referee's report.
- R4-4 MINOR. Two mutants of the checker survive the tests: a weakened dual check, and an L1b flag that ignores `c`.
  The refusal branch "neither L1a nor L1b" is never exercised. **Carried:** three tests are owed before PCW is used as
  evidence (ledger PCW).
- R4-5 MINOR. The "Combined use" paragraph named `I − MA` as invertible. **Fixed** to `MA = I − E`.
- R4-6 MINOR. Two status phrases were imprecise ("stamped"; the root README's description of `experiments/`).
  **Fixed.**
- R4 notes:
  - L4(c) cites one classical step;
  - the Lean drafts need `open Matrix` and `Matrix.dotProduct_mulVec`;
  - L1a and L3 presuppose L0 and L4(b) for an end-to-end bound (in the ledger for the owner's choice);
  - PCW was missing from the CHANGELOG (fixed);
  - small checker details.

**R5 (REP-C, documents, licensing, privacy, rules).**
- R5-1 **MAJOR**. The REP-C document called the CONE run the only earlier comparison. Replays of 3 h 47 min, 4 h 4 min
  and 4 h 13 min are in the tree. The lead verified them in their records: the c4e4576 run checked 342 modules in
  1633.1 s, against 2180 s for 357 modules here, 28 % slower per module. **Resolved:** an appended revision of
  `docs/design/2026-12-04-repc-replay-measurements.md` (section 5):
  - 5.2 h is one sample from a spread of about 3.8 h to 6.0 h;
  - the savings are read as fractions of the same run;
  - any qualification needs a back-to-back sequential baseline.
- R5-2 MINOR. The CPU share of `verify-toolchain` used another method. Revision note.
- R5-3 MINOR. A superseded total "about 2.5 to 3 h" is in a log row. Appended correction row.
- R5-4 MINOR. The ledger still said "checked as exact sets". **Fixed** (SIM row).
- R5-5 MINOR. The `lake` block range was understated. Revision note.
- R5-6 MINOR. There was no list of session 22's other changes. **Fixed** (CHANGELOG).
- R5-7 MINOR. A scratch path is in the pinned plant script (`docs/replay/plants/2026-12-04-SIM/plants.py.txt`, line 7).
  It cannot be edited without breaking its pins; older records have the same. No prompt or chat text is involved.
  **Carried** to the owner. From now on, scratch paths are stripped before a copy enters the tree.
- R5-8 MINOR. No CI ran on any branch commit, and the hand-off did not say so. **Fixed** in the hand-off; the pull
  request runs CI.
- R5-9 MINOR. Rule 22 was not met by one background wait. Disclosed in the first addendum; the replay was covered by
  30-minute watches.
- R5-10 MINOR. The hand-off named only archive revision 1. **Fixed.**
- R5-11 NOTE. Option O1 already has the owner's approval for qualification (decision 8 of 2026-12-01). Revision note.
- R5 other notes:
  - N = 8 and route-time drafting (owner to confirm);
  - the archive count: 1679 entries are the 1678 manifest files plus the manifest itself, which is consistent;
  - the anchors (done);
  - the packet's diagnostic patch is in `tools/test_release_pins.py`. It is disclosed in the commit message of
    3378e48; the owner confirms its authorship and licence, since the packet is the owner's;
  - `REUSE.toml`'s comment on headerless frozen files is stale (no licence gap).
- Licensing: `reuse lint` 6.3.0 (the CI-pinned version) passes on 5d0d94b, 5005 of 5005 files. It is rerun on the
  final commit (section 5).

## 4. Replay subject and final head (condition 3)

- The replay ran on eb0fb79 (tree b53378ac…a107). Rule 20 allows "machine-checked as stated" only with a cited replay
  record, and CONTRIBUTING makes the replay the regression test of the Lean content.
- The inputs of every stage of `make verify-all` are fixed by the Makefile and the tools. R1b read them, and the lead
  checked the Makefile and grepped the tool sources:
  - `LEAN_INPUTS`: every `.lean` file under OscInt, Blueprint, Challenge and tools/lean, the root Lean files,
    `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`;
  - the guard: OscInt, Blueprint, the root Lean files, `comparator*.json`;
  - the tools: `tools/src`, `tools/Cargo.*`;
  - `stamps/` and its pins, the statement sources, `toolchain.sha256`.

  No tool reads `anchors/`, `docs/`, `examples/`, `experiments/`, `python/` or `tools/test_release_pins.py`.
- From eb0fb79 to the closeout commit, the changed paths are only:
  - documents and records: CHANGELOG, README, HANDOFF, STATUS, `docs/statements.md`, `docs/design/`,
    `docs/progress/`, `docs/replay/` addenda and record, `docs/decisions/`, `review/`;
  - `anchors/ots/`;
  - `examples/python/sim_entry_journey.py`, `python/tests/test_sim_journey.py`;
  - `experiments/pcw/README.md` and `chains.py`;
  - `tools/test_release_pins.py`.

  None is a verify-all input (VALIDATED by `git diff --name-status` against the list above, re-run on the final
  commit).
- So a `make verify-all` of the final commit reads byte-identical inputs to the replay of eb0fb79, and the acceptance
  carries. This is a statement about inputs: the final commit itself was not replayed locally. The hosted `verify`
  workflow of the pull request replays it on a clean runner.
- The changed paths that the replay does not cover have their own gates: `make quick` (status claims, docs-check,
  statements, API), the Python unit tests including the journey test, the release-pin suite under Python 3.12 and
  3.13, the PCW tests, `reuse lint`, and the hosted `ci` workflow.

## 5. Gates on the final commit (condition 4) and conformity (condition 5)

The commands, their times and results are in the session log rows of 2026-12-05. In summary:
- `make push-gate RUN=1`, which runs `make quick`;
- the CI unit-test line verbatim under Python 3.13 and 3.12;
- `tools/test_release_pins.py` under Python 3.12 and 3.13;
- the PCW tests;
- `reuse lint`;
- `make anchors`;
- the binding check.

Conformity, checked by the lead on the final diff against 406e3fa:
- no frozen statement, challenge, stamp, pin or record edited (records are corrected by addenda and appended rows;
  R1b-6 is the one earlier exception);
- no `sorry`, `admit`, `native_decide` or new axiom (R1a);
- no Lean or tool change after the replay subject;
- no prompt, brief, verbatim report, transcript, email address other than the SPDX author's, or token (R5, and the
  lead's grep of the closeout diff);
- no package version bump, tag, release or activation.

## 6. Implementation inventory (406e3fa to the closeout commit)

- **Batch SIM.** `OscInt/Statements/SimEntry.lean`, `Challenge/SimEntry.lean`, `comparator-SIM.json`, `Blueprint/SimEntry.lean`,
  `OscInt/Front/SimEntry{Parts,Assembly,Final,Sanity}.lean`, and additions to `OscInt/API.lean`, `StatementTypes.lean`,
  `MathlibNames.lean`, `Blueprint.lean`, `Challenge.lean`, `examples/api/Snippets.lean`.
  - Stamps: `stamps/20261204T143951Z-b0ce22d0ae83` (freeze), `…152441Z-2510460a7767` (pre-proof answers),
    `…170907Z-5f68ad1a548f` (post-proof answers); `stamps/pins.txt` and `stamps/statements.json` (136 entries).
  - `docs/proof-SIM.md`, the plants `docs/replay/plants/2026-12-04-SIM/`, the review answers
    `review/2026-12-04-SIM-*-answers.md`, the integration checks and the replay record with two addenda.
- **G0 fix.** `tools/release_pins.py` (3378e48) and `tools/test_release_pins.py`, including the closeout's diagnostic
  detail.
- **Development interface.** `python/oscint_cert/trajectory.py`, `python/tests/test_trajectory.py`,
  `python/tests/test_sim_journey.py`, `examples/python/trajectory_seed.py`, `examples/python/sim_entry_journey.py`,
  `python/README.md`, the CI test line. The Rust crate is unchanged: 222 tests pass on 1.97 and on the MSRV 1.79.0
  (VALIDATED by R3).
- **PCW.** `experiments/pcw/` (drafts, exact checker, 21 tests).
- **REP-C.** `docs/design/2026-12-04-repc-replay-measurements.md`.
- **Records.** The session-22 log and ledger, the packet answers, two owner-decision records, this file, the anchors
  under `anchors/ots/`, the hand-off, CHANGELOG, README, STATUS, `docs/statements.md`, `docs/prior_art.md`,
  `docs/api.json`, `docs/api/annotations.json`.

## 7. Remaining obligations and owner decisions

- **G0-CI-22** (open): merge by the owner, then green post-merge `ci` and `verify` on the actual `main` commit,
  inspected and recorded by the lead. The record cites the new deterministic case's "ok" lines.
- **PR34-NOOP** (open): undiagnosed; diagnose from the new detail if it recurs. The owner decides how a red run caused
  only by it is recorded.
- **Arb differential tests:** not executed (python-flint is not installed here).
- **Packaging** (owner): the sdist lacks `tests/__init__.py` and `tests/_activation.py`; neither archive has a LICENSE;
  0.5.0 now contains `trajectory.py` (bump or note); the licence of the long description.
- **Owner decisions:**
  - the REP-C default and order (O1 qualification already approved);
  - the first PCW statements to freeze;
  - confirmation of N = 8 in the same batch;
  - the scratch path in the pinned plant record;
  - the authorship and licence of the packet's diagnostic patch.
- **Owed by the next sessions:**
  - the `MathlibNames.lean` entries (R1a-3);
  - three PCW tests (R4-4);
  - the adapter boundary items (R3-5);
  - `-B` in two release-pin test subprocesses;
  - all three replay checks, with planted controls, in the next pre-registration.
- **Not authorised:** merge by the lead, release, tag, package publication, certificate activation, further research
  implementation.

## 8. Integration qualification procedure

1. **Local, before the push.** The gates of section 5 on the final commit, recorded in the log, and the push to the
   working branch.
2. **Pull request** from `claude/beautiful-mayer-24iku4` to `main`, ready for review (decision of 2026-12-05), with the
   text of section 9. `ci.yml` (quick, tools, consumer) and `verify.yml` (the clean-runner replay in parallel jobs,
   verdict `verify / verdict`) run on it.
3. **Hosted results.** Read every job's conclusion through the GitHub API, all pages (`per_page=100&page=N`):
   - `ci`: quick, tools, consumer, including the release-pin suite on the runner's Python 3.12.3 and the journey
     test;
   - `verify`: every comparator job (36), the static and replay jobs, and `verify / verdict` success.

   Run `tools/check_comparator_jobs.py` on the `verify` run. Check that the deterministic release-pin case
   `case_git_child_input_beyond_pipe` reports "ok" in the job log. If PR34's no-op case fails, read its new detail.
   Any failure is reported to the owner with its evidence, and nothing is skipped or weakened.
4. **Owner review and merge.** The owner reviews and, separately, authorises and performs the merge.
5. **Post-merge.** Read `ci` and `verify` on the actual merge commit of `main` in the same way. G0-CI-22 closes only
   when both are green and the lead has recorded them (an appended log row and the ledger). PR34-NOOP stays open
   unless diagnosed.

## 9. Pull request text

The description posted with the pull request is the following, in the repository's template.

> ## What this changes
>
> Session 22 (2026-12-04 and 2026-12-05).
> - **Batch SIM.** Two new pinned statements, SIM-ENTRY-2 and SIM-ENTRY-8: concrete instances of HOP-E on the chain,
>   for one amplitude, one time and one site, in the convention `u′ = iHu`. They were frozen, reviewed blind, proved
>   in Lean and replayed: `make verify-all` on eb0fb79, RESULT PASS, 136 of 136 statements, 36 of 36 comparator
>   configurations, six kernels. Both are machine-checked as stated.
> - **G0 fix.** The fix of the post-merge CI failure of `main` 406e3fa: `tools/release_pins.py` writes a git child's
>   whole input; regression tests are added. G0-CI-22 stays open until green post-merge CI.
> - **Development interface.** The typed development interface `oscint_cert.trajectory` (experimental, never
>   certified), with tests and the journey example.
> - **PCW.** Paper-level drafts with an exact checker; nothing frozen.
> - **REP-C.** Measurements and options for the owner.
> - **Records.** The session's records and the closeout audit (`review/2026-12-05-session22-closeout-answers.md`).
>
> Opened before G0-CI-22 closes by the owner decision of 2026-12-05
> (`docs/decisions/2026-12-05-session22-integration-authorisation.md`). For owner review; the merge needs the
> owner's separate authorisation.
>
> ## Checks run
>
> - `make quick` and the push gate on the final commit (session log, 2026-12-05).
> - Tool tests: `tools/test_release_pins.py` under Python 3.12 and 3.13. The Rust tools are unchanged, and
>   `make tools-test` ran in the replay.
> - `reuse lint` 6.3.0: compliant.
> - The Python unit-test line of `ci.yml` verbatim; the PCW tests.
> - The acceptance replay of eb0fb79. Its subject and this head differ only in files that no stage of
>   `make verify-all` reads (closeout answers, section 4).
>
> ## Rules
>
> - No frozen statement file, challenge file, stamp or record edited. Records are corrected by addenda and appended
>   rows; one earlier in-place escape of a pipe character is disclosed.
> - No statement or test weakened. No `sorry` and no new axiom.
> - Batch SIM followed the order: prose, statement with sanity layer and plants, challenge, stamp, blind review, route,
>   proofs, post-proof review, replay.
> - Every number in a record comes from a command; the commands are in the session log. Three abbreviated hashes with
>   wrong tails are corrected in an addendum.
> - STATUS claims only what the replay record supports.
> - AI use: the lead and its agents are AI. The agents drafted the G0 fix, the parity and packaging qualification,
>   the interface and the PCW drafts; the referees and the six closeout reviewers were fresh-context agents.
>
> ## Not done, or left open
>
> - **Open items:**
>   - G0-CI-22, which closes after the merge on green post-merge CI;
>   - PR34-NOOP, undiagnosed and intermittent; a release-pin case that may fail on CI with rc 0, and now reports what
>     changed.
> - **Not executed:** the Arb differential tests.
> - **Packaging items for the owner:** two test files missing from the sdist; no LICENSE; version 0.5.0 unchanged.
> - **Owner choices:** REP-C option defaults; the first PCW statements; N = 8 confirmation; a scratch path in a pinned
>   plant record.
> - **Owed by the next sessions:** two `MathlibNames.lean` entries, three PCW tests, adapter boundary items, and the
>   three replay checks in the next pre-registration.
> - Not authorised and not done: merge, release, tag, package publication, certificate activation.
