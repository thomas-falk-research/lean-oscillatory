<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Hand-off

For a reader who saw nothing. Read "Rules in force" at the top of `docs/lessons.md` first; it distils the numbered entries
below it, and every rule is binding.

## Resume here (session 25, ORD, 2027-01-02)

The [session log](progress/2027-01-01-session25-log.md) supersedes
earlier hand-offs on the following points.

* [Draft PR 42](https://github.com/thomas-falk-research/lean-oscillatory/pull/42)
  includes ORD-INDEX, ORD-SUM, ORD-PAIR and ORD-PERIOD. The accepted
  [second local replay](replay/2027-01-01-session25-ORD-verify-all.txt)
  covered all 145 statements at `7de80f906bb6618b544da1904031d7ee89883cf0`.
  Preserve the rejected attempt. Full hosted verification is skipped
  on a draft. Fetch the current state and check CI before new claims.
* The [review and replay records](progress/2027-01-01-session25-log.md)
  at `3f6e82123cec9487767d7dc30940bb8cacc73691` are covered by
  `stamps/20270102T071232Z-3f6e82123cec`. All [73 stamp directories](replay/2027-01-01-session25-ORD-stamps.txt)
  passed at `fdcc8cd`. The [three ORD manifests](replay/2027-01-01-session25-ORD-manifests.txt)
  were independently reconstructed. All [six upgraded receipts](replay/2027-01-01-session25-ORD-anchors.txt)
  matched both explorers. The original receipts remain untouched.
* Use the [ring example](../experiments/ring-lab/README.md#check-the-sparse-series-itself)
  for a series witness and the separate Taylor witness for a detector.
  The next formal target is the [factorization and all-rate estimates](ORD-factorization.md).
  Check a coordinate key before using its factorial tail. The mixed-key
  example in that note rules out automatic transfer to arbitrary keys.
  Keep the existing certificate contract and trust boundary.
* The [six-site example](../experiments/ring-lab/SixSites.lean) bounds
  a periodic lift. Explicit device indexing, edge conditions and
  parameter uncertainty are further obligations for laboratory use.
* Release v0.8.0 has 129 statements. The new development registry digest
  is `16f8b47b477999cc0f413010d2a3cee280c53a305107b63adec63eb8a8ea0cb9`.

## Resume here (session 24, SPARSE, 2026-12-31)

The [session log](progress/2026-12-31-session24-log.md) identifies the exact proofs,
controls and [review answers](../review/2026-12-31-SPARSE-post-proof-answers.md).
The earlier hand-off is historical on these points. Its open obligations remain.

* [Draft PR 42](https://github.com/thomas-falk-research/lean-oscillatory/pull/42)
  adds four statements. The [isolated replay](replay/2026-12-31-session24-SPARSE-verify-all.txt)
  of `64cccb7c800a6935561e9233038d9b4f9f340696` passed for 141 statements.
  The follow-up records at `2330d30` are covered by `stamps/20261231T223353Z-2330d3007952`.
  Check the latest remote head and hosted jobs before the next claim. Full
  hosted verification is skipped on a draft. All 70 stamp directories passed
  a separate check. The [eight upgraded receipts](replay/2026-12-31-session24-SPARSE-anchors.txt)
  were checked against both explorers. Keep the original receipts intact.
* The [lab example](../experiments/ring-lab/README.md#check-a-detector-result-in-lean)
  demonstrates how to certify six endpoints on a literal model with
  `OscInt.API.sparseEntry`. The general sparse estimate still assumes the
  term decomposition, gap, exterior and factor bounds. The Python tool and
  its JSON translation remain untrusted. No certificate format was activated.
* v0.8.0 remains a 129-statement release. Do not use its digest for a
  development checkout. The new statement registry SHA-256 is
  `4597d2f4bdbde5fdf504008c0ec66523d335206819cf7aabca856e0394c941ff`.

## Resume here (session 23, closeout of 2026-12-06 after the merge of pull request 37; read first)

The blocks below this one are historical where this block differs. The authoritative ledger is
`docs/progress/2026-12-05-session23-ledger.tsv`; the session log is `docs/progress/2026-12-05-session23-log.md`.

- **Where things stand.**
  - `main` is 6315fa9: the owner merged pull request 37 at 2026-12-06T12:33:58Z with an ordinary merge commit (parents
    f13cf78 and ebe7b72). Its tree, 9934df03, is the reviewed head's. The post-merge hosted runs pass: `ci` 3 of 3 jobs,
    `verify` 42 of 42 jobs, 37 of 37 comparator configurations, replay RESULT PASS (log; ledger row POSTMERGE-23).
  - 137 statements, all machine-checked as stated; v0.8.0 remains the latest release.
  - One follow-up pull request is open from this branch, under the owner's authorisation of 2026-12-06
    (`docs/decisions/2026-12-06-session23-owner-approval-and-closeout.md`, point 8). It holds the post-merge record,
    replay checking method version 2 and these records. The owner decides on its merge; the lead does not merge.
  - Not authorised: a release, tag, publication, certificate activation, new trusted dependency, or any weakening of
    the trust architecture. No R7 implementation and no further research in session 23.
- **Replay checking method version 2** (`docs/replay/method/2026-12-06-replay-checks-v2/`; ledger row
  REPLAY-CHECKS-V2).
  - `METHOD.md` gives the method, its acceptance rule and its limits.
  - `REVIEWS.md` gives two fresh-context reviews' findings and their dispositions.
  - `KNOWN-UNDETECTED.md` gives the 22 alterations known to pass all four checks, each with its significance.
  - `calibration/` holds every control's output: 91 plants caught for their intended reasons, 37 of 37 conditions
    killed by mutation, 15 of 15 registration-verifier controls, and the runner dry runs.
  - It is qualified at L1 on one base, and has not been used on a replay. The next acceptance replay that registers it
    is its first real use.
  - It is not exhaustive protection against manipulated evidence.
- **The open evidence-binding obligation** (ledger row EVID-BIND). The 22 known undetected alterations (U1 to U22)
  are recorded, not fixed, by the owner's instruction. Future work starts with the 11 of priority P1, which concern
  proof-critical identity and execution integrity. A longer-term alternative is structured, content-addressed
  execution evidence instead of more log parsing. It needs its own design and an owner decision.
- **USER-SIM-1** (`OscInt/Statements/UserSim.lean`, `OscInt.API.userSimOne`): machine-checked as stated and now on
  `main`. See the block below for its chain, and `docs/replay/2026-12-05-session23-USIM-verify-all-addendum.txt` for the
  audit's findings and the post-hoc strict check.
- **The private continuity archive.** It was delivered to the owner at closeout, outside the repository, with a
  manifest and a separate transport receipt holding its SHA-256. It holds:
  - the 13 subagent reports and the transcripts;
  - the audit's and the reviewers' alterations;
  - the gate logs, the replay directories and the post-merge evidence.
- **Owner decisions in force.**
  - `docs/decisions/2026-12-06-session23-owner-approval-and-closeout.md`;
  - `docs/decisions/2026-12-05-session23-owner-decisions-after-reconciliation.md`: R5 original intake archival only;
    ADOPT-T-RUST kept, `libc` not authorised; ledger consolidations planning only; DOI-080 needs the version DOI, not
    the concept DOI; the ledger verifier as option (iii), staged and advisory;
  - the earlier decisions they name.
- **Owner decisions needed.**
  - The follow-up pull request: review, and merge or not.
  - The order of the next work, after the owner reconciles the R7 research packet against this integrated baseline (the
    owner's stated next step; R7 is not started).
  - EVID-BIND: when, and in what order, to bind the P1 values; whether to design content-addressed execution evidence.
  - Carried, unchanged:
    - the R5 recovery volumes (INTAKE-23 PARTLY DONE);
    - DOI-080 (the version DOI);
    - PR34-NOOP;
    - R14-DERIV and ACCEPT-R14;
    - DEP-PRS and OWNER-OPEN.
- **Next, when the owner sets the priorities** (one at a time; none started in session 23's closeout):
  - LEDGER-VERIFY, advisory version (`docs/design/2026-12-05-ledger-continuity-verifier.md`);
  - the bounded ADOPT-T-RUST comparison of isolation mechanisms;
  - the PCW dependency and statement plan;
  - the PKG-REMED proposal;
  - EVID-BIND's P1 bindings.

  FIN-CUT-* and the other consolidated rows are planning only. Every outstanding ledger row is carried unchanged
  unless the log says otherwise.

## Resume here (session 23, state of 2026-12-06 before the merge of pull request 37; historical where the block above differs)

The blocks below this one are historical where this block differs. The authoritative ledger is
`docs/progress/2026-12-05-session23-ledger.tsv`; the session log is `docs/progress/2026-12-05-session23-log.md`.

- **Where things stand.**
  - `main` is still f13cf78. This branch is ahead of it by the session-23 records, the USER-SIM batch (statement,
    route, proof, checks, stamps, replay record and addendum), one experiment script
    (`experiments/convention/convention_controls.py`) and an API snippet (`examples/api/Snippets.lean`). Every pushed head passed
    `make push-gate RUN=1` before its push.
  - 137 statements, all machine-checked as stated; the new one is USER-SIM-1. v0.8.0 remains the latest release.
  - The one authorised Session 23 qualification pull request is open: pull request 37, head 6116e1e, for review and
    qualification only. Its hosted `ci` (47598702684) and `verify` (47598702741, 42 of 42 jobs, replay RESULT PASS)
    are green and were read (log). The lead does not merge it. No release, tag, publication, certificate activation, new trusted dependency or weakening
    of the trust chain is authorised.
- **Owner decisions in force.** `docs/decisions/2026-12-05-session23-owner-decisions-after-reconciliation.md` (USER-SIM
  authorised and specified; R5 original intake archival only; ADOPT-T-RUST kept, `libc` not authorised; ledger
  consolidations planning only; DOI-080 needs the version DOI, not the concept DOI; the ledger verifier as option (iii),
  staged and advisory, after USER-SIM; one qualification pull request).
- **USER-SIM-1** (`OscInt/Statements/UserSim.lean`, `OscInt.API.userSimOne`).
  - The owner's model: ℓ²(ℤ; ℂ), `(H_phys ψ)_n = (1/3) ψ_n + (−1 + i/2) ψ_{n−1} + (−1 − i/2) ψ_{n+1}`, in the
    repository's convention `u′ = i H u` with `H = −H_phys` (time not also reversed), datum δ₋₂, detector −1, time 1/5,
    infinite lattice. Proved: existence, uniqueness, and rational enclosures of Re u, Im u and |u|², each of width at
    most 10⁻⁶ (`docs/statements.md`, Batch USIM, with its clarifications and its 2026-12-06 addendum).
  - Chain: frozen and stamped (`stamps/20261205T170834Z-299b747f7623`); blind pre-proof review answered and stamped;
    route reviewed; proved in Lean (af95fbc); comparator-USIM accepted by six kernels; blind post-proof reviews answered
    and stamped (`stamps/20261205T194914Z-50738c83bbf4`); registered isolated `make verify-all` on a790848, RESULT PASS
    (`docs/replay/2026-12-05-session23-USIM-verify-all.txt`).
  - The registration (`docs/replay/prereg/2026-12-05-session23-USIM/`) was time-stamped before the launch. It fixed:
    - the three replay-obligation checks, `check.py`, `supplement.py` and `binding.py`;
    - their 51 planted controls (`plants.py`);
    - the actual configuration, the manifest and the subject binding.
    All four registered conditions hold.
  - A fresh-context audit of the record then built 16 altered logs that the three registered checks also pass. The
    lead's answer is `docs/replay/2026-12-05-session23-USIM-verify-all-addendum.txt`. A strict structural check written
    after the run, not pre-registered, is in `docs/replay/prereg/2026-12-05-session23-USIM-posthoc/`. It catches all 16
    and passes the real run, 9 of 9. Every check reproduces byte for byte from the repository's material.
  - So the status rests on the registered checks, the post-hoc strict check, the reading of the log and the audit
    together.
- **Owner decisions needed.**
  - The qualification pull request: review, and merge or not (the owner merges).
  - Whether the next replay pre-registers the strict check with the other three, and whether the runner records the
    tree after the run (the addendum's proposal; no tool or workflow was changed).
  - The private archive: the session scratch holds material that stays outside the repository. That includes the
    audit's altered copies (forge-copies.tar, 28f9e57f…1828), the push-gate logs and the run's scratch directory.
  - Carried, unchanged: the R5 recovery volumes (INTAKE-23 PARTLY DONE); DOI-080 (the version DOI); PR34-NOOP; R14-DERIV
    and ACCEPT-R14.
- **Next, in order, once the pull request is open** (secondary to USER-SIM by the owner's decision; one at a time):
  - LEDGER-VERIFY, advisory version (`docs/design/2026-12-05-ledger-continuity-verifier.md`);
  - the bounded ADOPT-T-RUST comparison of isolation mechanisms;
  - the PCW dependency and statement plan;
  - the PKG-REMED proposal.
  FIN-CUT-* and the other consolidated rows are planning only.

## Resume here (session 23, state of 2026-12-05 before USER-SIM was authorised; historical where the block above differs)

The blocks below this one are historical where this block differs. The authoritative ledger is
`docs/progress/2026-12-05-session23-ledger.tsv`; the session log is `docs/progress/2026-12-05-session23-log.md`.

- **Where things stand.**
  - `main` is f13cf78, the merge of pull request 36 (head 00bbdfd) from the owner's account, author time
    2026-12-05T13:13:19Z. Its tree, 78c3d867, equals the head's.
  - Its post-merge `ci` 47523825131 and `verify` 47523825176 are green and were read in substance (comparator jobs
    RESULT PASS 36 of 36, replay RESULT PASS, `test_release_pins` 409 of 409). POSTMERGE-22 is DONE as a process row.
  - 136 statements, all machine-checked as stated. v0.8.0 remains the latest release. No release, tag, merge by the
    lead, certificate activation, acceptance or new proof batch is authorised.
  - This branch holds records, one design note and one standard-library experiment script only. No pull request has
    been opened; the owner has not asked for one.
- **Owner decisions in force this session.** `docs/decisions/2026-12-05-session23-owner-instruction.md` (intake of
  research revision 5) and `docs/decisions/2026-12-05-session23-reconciliation-authorisation.md` (ledger continuity,
  the convention translation, the capability reconciliation, the post-merge reconciliation; records and design only).
- **What session 23 did.**
  - Intake of research revision 5 from its compact transport: verified and replayed (INTAKE-23 PARTLY DONE; the exact
    original needs the recovery volumes, and continuity revisions 2 and 3 were not supplied). The owner's private
    supplementary archive (805c2525…) was verified and kept outside the repository; it confirms the PR 36 rows.
  - Ledger continuity: twelve not-terminal obligations dropped by earlier ledger copies were restored with their
    source rows, among them ACCEPT-M (an explicit acceptance dependency of ACCEPT-C and HOPE-ACT), ACCEPT-R2,
    ADOPT-T-RUST, DEVICE, OPT and QUOTIENT-REGION. Four of them were dropped when the session-20 ledger was created
    and the others at the session-21 ledger (the commit message of 3405c8e says session 21 for all; the log corrects
    it). Rows that could not be settled say AWAITING RECONCILIATION or UNRESOLVED.
  - Convention finding `review/2026-12-05-session23-convention-answers.md`: the packet's `i ψ′ = H_phys ψ` is the
    repository's `u′ = i H u` with `H = −H_phys` (or `t → −t`, never both). Exact controls in
    `experiments/convention/convention_controls.py`: 28 identities hold, 14 planted wrong translations fail.
  - Capability reconciliation `review/2026-12-05-session23-packet-answers.md`: GOAL has no repository presence; the
    packet's balanced moment is the proved RES-M, but no evaluator computes its radius; four checker kinds answer
    CERTIFIED, `hop-entry` is gated.
  - Design proposal `docs/design/2026-12-05-ledger-continuity-verifier.md` (not implemented; needs its own decision).
  - Three fresh-context agents checked the work; every finding was verified and answered (log).
- **Owner decisions still needed.**
  - USER-SIM: authorisation and the exact request (model and hopping, convention and sign, datum, detector site, time,
    precision). It is the first item of the proposed sequence, and nothing else should delay it.
  - The recovery volumes (or a decision that the compact intake suffices), and continuity revisions 2 and 3.
  - ADOPT-T-RUST: authorise `libc`, choose another mechanism, or withdraw.
  - DEVICE against FIN-CUT (consolidate or keep separate); where PROP-B's path exclusion goes; whether the periodic
    boxes belong to QUOTIENT-REGION (the lead's proposal).
  - DOI-080: the v0.8.0 version DOI.
  - The verifier: implement it or not, and integration option (i), (ii) or (iii) (the lead recommends (iii)).
  - Unchanged from session 22: PR34-NOOP stays open and undiagnosed; REP-C order; PCW's first statements; the
    packaging items; R14-DERIV and ACCEPT-R14 not started.
- **Stale blockers marked, not resolved.** ANALYTIC and FIN-CUT named CONE as a blocker; CONE is machine-checked, so
  that part is marked stale in the ledger; RES-G stands.

## Resume here (session 22, final hand-over of 2026-12-05 after the merge of pull request 35; historical where the block above differs)

The blocks below this one are historical where this block differs.

- **Where things stand.**
  - `main` is f8fe070, the merge of pull request 35 (session 22, head cf3e2e4) from the owner's account at
    2026-12-05T08:00:13Z, which the owner's message confirms.
  - Its tree, 0888296c, is the tree that the pull request's `ci` and `verify` tested.
  - The branch has 136 statements, all machine-checked as stated, and `main` now has them too. v0.8.0 (129 statements) remains the latest release. No release, tag, package publication or certificate activation is authorised.
- **G0-CI-22 is closed** (ledger) on green post-merge `ci` 47496839319 and `verify` 47496839374 of f8fe070. The evidence:
  - 41 of 41 `verify` jobs and 3 of 3 `ci` jobs;
  - 44 of 44 check runs;
  - `tools/check_comparator_jobs.py` RESULT PASS, 36 of 36 configurations against their pinned stamps, cross-checked by the lead from the git objects;
  - `test_release_pins` 409 of 409, with both "ok" lines of the G0 case.

  The record is in the session log, row 08:00:16-10:31:57.
- **Follow-up pull request (ledger POSTMERGE-22).** By the owner decision `docs/decisions/2026-12-05-session22-postmerge-followup-authorisation.md`, one follow-up pull request carries only records:
  - this block;
  - the post-merge record;
  - the log row of the cf3e2e4 gate;
  - the ledger changes;
  - the decision record.

  It changes no statement, proof, production code or verification semantics. The owner reviews it and decides its merge separately.
- **PR34-NOOP is open.** The no-op release-pin case failed once, on PR34's first CI attempt, with rc 0. It printed ok in all four hosted runs after that failure, but it is not diagnosed. If it fails again, its detail names the changed snapshot keys; diagnose from them. The owner decides how a red run caused only by this case is recorded.
- **Anchors: none owed.** `anchors/ots/LOG.txt`: 126 anchored and checked, 0 pending, 0 failed. Every stamp, including the three of session 22, is anchored. The next stamp needs its anchors a day later (rule 21).
- **Acceptance and activation obligations, unchanged.**
  - R14-DERIV is not started: the owner's original archive was not attached.
  - ACCEPT-R14 is not started.
  - ACCEPT-C is carried: the implementation is done, but the acceptance side is blocked.
  - HOPE-ACT is gated by design.
  - CHEB-K and FIN-CUT are blocked.
  - The research drafts RES-G and LCOMP are not frozen.
- **Not done, still owed.**
  - The Arb differential tests were not executed (python-flint is not installed in this environment).
  - Two `MathlibNames.lean` entries (closeout R1a-3).
  - Three missing PCW tests (R4-4).
  - The adapter boundary items (R3-5).
  - All three replay checks, with planted controls, in the next replay's pre-registration (replay addendum 2).
  - `-B` in two release-pin test subprocesses.
- **Open, for the owner:**
  - the default and order of the REP-C options (O1 qualification already approved);
  - the first PCW statements to freeze;
  - the packaging items: the sdist lacks two test files; neither archive has a LICENSE; version 0.5.0 is unchanged although `oscint_cert.trajectory` was added; the licence of the long description;
  - whether N = 8 in the same batch as N = 2 was the intended reading;
  - the scratch path in the pinned plant record `docs/replay/plants/2026-12-04-SIM/plants.py.txt`;
  - the authorship and licence of the packet's diagnostic patch;
  - DEP-PRS and OWNER-OPEN;
  - the release transition.

  The full list with its sources is section 7 of `review/2026-12-05-session22-closeout-answers.md`.
- **Other open ledger rows, unchanged:** REPC-5 (decided; implementation not started), REPC-6, REPC-8, REPC-9 and
  REPC-10 (not started), REPB-Q (authorised; not started), PUBLISH-PORT (implemented and reviewed; not integrated; not
  verified on macOS), SWEEP, ROBUST, SPEC, ADOPT-M2 and ANALYTIC (not started), HYG-README (partly done) and P2-P3
  (deferred).
- **Next.** The owner plans a fresh independent research cycle, then a fresh session. Session 22 starts no further implementation. The ledger orders the remaining lanes.
- **Private, with the owner only.**
  - Continuity archives revisions 1 to 3 of session 22. Revision 3 has SHA-256 dac7e05426390c226b172b9b600e392f3c63a32614633bdd23b79e2a1ffc64c6 (session log, row 01:20:49).
  - A supplementary archive with the hosted logs of pull request 35, the post-merge logs and this pull request's
    logs. It is built and delivered after this pull request's hosted results, so its digest cannot be in this
    commit; it is in the lead's message to the owner.

## Resume here (session 22, closeout state of 2026-12-05 before the merge of pull request 35; historical)

Superseded by the block above where they differ.

- **Where things stand.** `main` is 406e3fa. Session 22's work is on `claude/beautiful-mayer-24iku4`, every commit
  pushed after its local gate. By the owner decision of 2026-12-05
  (`docs/decisions/2026-12-05-session22-integration-authorisation.md`) the lead opens one pull request from this branch
  to `main`, ready for review, after the closeout commit. The owner reviews it and decides the merge separately. No
  merge by the lead, release, tag, publication, package upload or certificate activation is authorised. Until that
  pull request, no commit of session 22 had run on a CI runner (rule 18 could not be met; the decision resolves this).
- **Closeout audit.** Six fresh-context reviewers audited the branch at 5d0d94b against 406e3fa (SIM mathematics;
  chronology and replay evidence; the G0 fix; Python, Rust and packaging; PCW; REP-C, documents, licensing, privacy
  and rules). There were no BLOCKER findings and three MAJOR, each resolved or carried with an owner decision. Findings,
  dispositions, the replay-subject reconciliation, the pull request's text and the qualification procedure are in
  `review/2026-12-05-session22-closeout-answers.md`.
- **Batch SIM is machine-checked as stated** (replay of eb0fb79; record and two addenda in `docs/replay/`). The second
  addendum records that both obligation checks missed altered logs whose blocks were not bound to their
  configurations or manifests, and a third check of those bindings that passes on the real log. The next replay's
  pre-registration should include all three checks with planted controls. The replay subject eb0fb79 and the head
  differ only in files that no stage of `make verify-all` reads (documents, records, examples, tests, the tools' test
  file, anchors and the PCW experiment); the closeout answers list them.
- **G0-CI-22 is open.** The fix (3378e48) is reviewed; the cause is established (the CPython 3.12 library behaviour is
  read from its source and reproduced; that it caused the CI failure is validated, not proved). The failure was
  intermittent: the same code passed CI twice before. The row closes only after the owner's merge and the lead's
  record of green post-merge `ci` and `verify` on the actual `main` commit, citing the two "ok" lines of the new
  deterministic case in that job's log.
- **PR34-NOOP is open** (new ledger row). The first CI attempt of PR34 failed one release-pin case with rc 0. It is
  not diagnosed, and it is not the G0 mechanism. The case now names the changed snapshot keys in its failure detail.
  If it fails again, diagnose from that detail before any closure of G0-CI-22; the owner decides how such a red run is
  recorded.
- **Anchors done.** The OpenTimestamps proofs of the three session-22 stamps were upgraded and checked on 2026-12-05
  (`anchors/ots/`; 126 anchored and checked, 0 pending, 0 failed).
- **Open, for the owner:**
  - the default and order of the REP-C options (O1 qualification is already approved);
  - the first PCW statements to freeze;
  - the packaging items (the sdist lacks two test files; neither archive has a LICENSE; version 0.5.0 unchanged
    though `oscint_cert.trajectory` was added; the head's wheel and sdist now build and clean-install on Python 3.11
    and 3.13);
  - whether N = 8 in the same batch as N = 2 was the intended reading of the session-22 instruction;
  - a scratch path in a pinned plant record (`docs/replay/plants/2026-12-04-SIM/plants.py.txt`, line 7), which
    cannot be edited without breaking its pins.
- **Not done, still owed:** the Arb differential tests (python-flint is not installed in this environment); the
  three missing PCW tests and the `MathlibNames.lean` entries of finding R1a-3 (a Lean file, left for the next
  batch so that the replay subject stays reconciled).
- **Private, with the owner only:** the continuity archives of session 22 (revision 1 before the replay, revision 2
  after it, and revision 3 after the closeout, with the closeout reviewers' reports and the final identities). Their
  SHA-256 digests are in the session log and in the lead's messages.

## Resume here (session 22, state of 2026-12-04 after the SIM replay; historical)

Superseded by the block above where they differ.

- **Baseline and branch.** `main` is 406e3fa (pull request 34). The session works on `claude/beautiful-mayer-24iku4`.
  Every commit is pushed after its local gate, and no pull request is open (decision of 2026-12-02: none before ledger
  row G0-CI closes). No release, tag or publication is authorised. Records: the log
  `docs/progress/2026-12-04-session22-log.md`, the ledger `docs/progress/2026-12-04-session22-ledger.tsv` (read it
  first; it carries the session-21 rows), and the owner instruction `docs/decisions/2026-12-04-session22-owner-instruction.md`.
- **Batch SIM is machine-checked as stated.** SIM-ENTRY-2 and SIM-ENTRY-8 are concrete instances of HOP-E on the chain,
  for one amplitude, at one time and one site, in the convention `u′ = i H u` (read the Batch SIM clarifications in
  `docs/statements.md`). The trail: freeze stamp `20261204T143951Z-b0ce22d0ae83`; blind pre-proof, route and
  post-proof reviews answered (`review/2026-12-04-SIM-*-answers.md`; the post-proof answers stamped in
  `20261204T170907Z-5f68ad1a548f`); integration checks `docs/replay/2026-12-04-session22-SIM-integration-checks.txt`;
  and the acceptance replay `docs/replay/2026-12-04-session22-SIM-verify-all.txt` (eb0fb79, RESULT PASS). That replay's
  obligations were registered before the launch (RFC 3161 tokens on the hash list) and all hold, 32 of 32. A
  fresh-context audit found the pre-registered checker weaker than described; read the addendum
  `docs/replay/2026-12-04-session22-SIM-verify-all-addendum.txt`, whose supplementary check (written after the run)
  passes and catches the audit's altered logs. The next replay's pre-registration should include those checks.
  The branch has 136 statements, all machine-checked as stated; `main` has 134; v0.8.0 (129) remains the latest release.
- **G0-CI-22 is open.** The post-merge CI of `main` 406e3fa failed in the release-pin tests. The cause is proved from the
  CPython source: under Python 3.12, `Popen.communicate` does not resume writing stdin after a timeout. The fix is
  reviewed and on the branch (3378e48). The row closes only after the owner opens and merges a pull request and the
  post-merge CI of `main` is green. The PR34 no-op discrepancy is a separate item.
- **Anchors owed from 2026-12-05 (rule 21, ledger ANCHOR-S22):** the OpenTimestamps proofs of the three session-22
  stamps `20261204T143951Z-b0ce22d0ae83`, `20261204T152441Z-2510460a7767` and `20261204T170907Z-5f68ad1a548f`
  (`make anchors OTS_PYTHON=…`).
- **REP-C evidence for the owner.** `docs/design/2026-12-04-repc-replay-measurements.md` measures where the replay's
  5.2 h go: the comparator 69 %, `lean-replay` 21 %, and about one CPU of four busy. It gives five options that keep
  every obligation (O1 to O5, estimated 2 to 2.7 h on this machine, CONJECTURED), each awaiting an owner decision and a
  qualification run. The replay's instrumented runner, expectation and obligation scripts are in the owner's private
  archive, not in the tree.
- **Done in session 22, in the tree:** Python/Rust parity of the development evaluator and clean-install packaging
  (RES-PARITY; MINOR packaging items open, an owner choice: the sdist lacks two test files, and neither wheel nor sdist
  has a LICENSE); the typed trajectory adapter and the SIM journey example with its CI test (ADAPT-TRAJ; development
  results, never CERTIFIED); the PCW reference checker and paper-level drafts in `experiments/pcw/` (nothing frozen; the
  owner chooses the first statements, and the agent recommended L1a and L3-real).
- **Private, with the owner only:** `session22-continuity-private.tar.gz` (SHA-256 3ef157a9…00b1, 1678 files, delivered
  2026-12-04 before the replay). It holds the scratch work, the session's and the subagents' transcripts with the
  referees' reports, a git bundle of the branch and the three agent branches, identities, and the replay's
  pre-registration. The research packet of session 22 also stays private (rule 19).
- **Next lanes, each through its own gates:** G0 closure (owner); anchors (2026-12-05); the owner's decision on the
  REP-C options, then their qualification (items 8 and REPB-Q first); PCW freeze after the owner's choice; RESG, LCOMP
  and the remaining REP-C items as the ledger orders them.
- **Environment notes.** The comparator needs `bwrap` (`apt-get install -y bubblewrap zstd`). The three finished agent
  worktrees under `.claude/worktrees/` are git-ignored and outside every replay input; their branches
  `worktree-agent-*` are local only and are in the private archive's bundle.

## Resume here (session 21, state of 2026-12-04 after the merges of pull requests 32 and 33; historical)

The blocks below this one are historical where this block differs.

- **Baseline.** `main` e879d66 = pull request 32 (batch CONE and the other session-21 deliverables, merged by the
  owner as 933461d on 2026-12-03) + pull request 33 (PINS-TXN, merged by the owner as e879d66 on 2026-12-04). No
  release and no tag is authorised; v0.8.0 remains the latest release (129 statements; `main` has 134). Records:
  session log `docs/progress/2026-12-02-session21-log.md`, ledger `docs/progress/2026-12-02-session21-ledger.tsv`
  (read it first), decisions `docs/decisions/2026-12-03-session21-pr32-milestone.md` and the three of 2026-12-02.
  Rules in force are 1 to 29 (`docs/lessons.md`).
- **Batch CONE: machine-checked as stated** (`docs/replay/2026-12-03-session21-CONE-verify-all.txt`, replay of
  6192a52). Read the log rows of 2026-12-03 20:15 for what that record does not say: the replay ran on a warm build
  tree, and its commit is attested by the run script's record, not printed in the log. Hosted verification with all
  35 comparator acceptances by identity passed on the pull request's merge-test commit and again on `main` 933461d.
- **Anchors: none owed.** `anchors/ots/LOG.txt`: 120 anchored and checked, 0 pending. The next stamp needs its
  anchors a day later (rule 21).
- **PINS-TXN is on `main`.** Its two minor findings are known limits in the tool's documentation (children that
  survive SIGKILL of the tool; `recover` under another `GIT_INDEX_FILE` is refused until the environment is restored).
- **Next lanes, none started, each through its own gates and its own pull request:**
  - Release portability (`tools/publish_release.sh`): reviewed, on the backup branch
    `claude/magical-mendel-lxb8rz-wip-publish` (a324422); not verified on macOS.
  - RESG (global residual batch), LCOMP, the implementation of REP-C item 5 (then items 6, 10, 8, 9): preserved as
    the next block describes and in the owner's private continuity archive. The RESG numeric test program has never
    been executed and must be registered before its first run.
- **Housekeeping for the owner.** The backup branches `…-wip-notes`, `…-wip-publish`, `…-wip-lcomp`, `…-wip-resg` and
  `…-wip-pins-txn` were pushed without the gate on 2026-12-02 (recorded deviations); never merge them wholesale;
  `…-wip-pins-txn` is obsolete. Owner inputs still open: the R14 archive and the release evidence archive.

## Resume here (session 21, state of 2026-12-03 at the close of pull request 32 and before; historical)

The block below this one was written at 18:45Z on 2026-12-02 and is historical where this block differs.

- **Baseline.** `main` b7d1db1. Working branch `claude/magical-mendel-lxb8rz`, draft pull request 32. Records:
  session log `docs/progress/2026-12-02-session21-log.md`, ledger `docs/progress/2026-12-02-session21-ledger.tsv`
  (read it first), owner decisions `docs/decisions/2026-12-02-session21-g0-development-authorisation.md`,
  `…-owner-decisions-2.md`, `…-owner-decisions-3.md`. Rules in force are now 1 to 29 (`docs/lessons.md`).
- **Batch CONE: proved in Lean; replay pending.** Frozen (stamp `stamps/20261202T165633Z-21affbe4ee5e`), pre-proof
  answers stamped (`stamps/20261202T180034Z-4ba28023dd56`), route refereed, proved (parts K1 to K4, five finals),
  post-proof review answered (`review/2026-12-02-CONE-post-proof-answers.md`), comparator accepted
  (`docs/replay/2026-12-02-session21-CONE-integration-checks.txt`). **The first acceptance replay was cut off** when
  the session hit its usage limit and the container was suspended: `docs/replay/2026-12-02-session21-CONE-verify-all-partial.txt`
  is PARTIAL and supports nothing. Owed: a new isolated `make verify-all` (about four hours; start it only when the
  session can stay busy for that long, with waits re-armed as rule 22 says; no other Lean process, no stand-in
  `lake` executables, agents limited to two processes); then the replay record, STATUS, the stamp of the route and
  post-proof answers. The **anchors** of the two stamps of 2026-12-02 were made and checked on 2026-12-03
  (`anchors/ots/LOG.txt`: 118 anchored, 0 pending); the next stamp needs its anchors a day later (rule 21).
- **Not in this branch; on public backup branches pushed without the gate on 2026-12-02 (recorded deviations; never
  merge them wholesale; integrate lane by lane through gate and review):**
  - `claude/magical-mendel-lxb8rz-wip-publish` (a324422): `tools/publish_release.sh` portability, reviewed (no
    BLOCKER, no MAJOR), accepted on the real v0.8.0 and v0.7.0 assets; not verified on macOS (the owner runs
    `bash tools/publish_release.sh --self-test > publish-self-test.txt 2>&1; echo "exit status $?"` there).
  - `claude/magical-mendel-lxb8rz-wip-resg` (81d4dba): sanity layer (135 theorems) and plant record (41 plants)
    for version 1 of the RESG statements. The command file lean.sh.txt of its plant record (under docs/replay/plants/, on that branch only) holds
    container-local paths (lines 3, 6, 7): handle before integration.
  - `claude/magical-mendel-lxb8rz-wip-notes` (325b08c): the lead's scratch drafts: RESG statement versions 1 to 3
    (3 is current: partial-time energy, weighted energy `F`, cross-energy `J`), the prose, the exploration scripts,
    and the numeric test program **which has never been executed and must be registered before its first run**.
  - `claude/magical-mendel-lxb8rz-wip-lcomp` (29ec4b8): LCOMP drafts (a drafts directory under docs/, on that branch only).
  - `claude/magical-mendel-lxb8rz-wip-pins-txn` (785e142): an early snapshot of PINS-TXN round 3. The committed
    round 3 (5030a64) is only in the session's container and in the owner's private archive; it has no review yet
    (round 2 failed with 2 BLOCKER and 1 MAJOR; the round-3 review was cut off). No pull request before a review
    with no BLOCKER and no MAJOR.
- **Private, with the owner only:** the research packet, two supplements (intake:
  `review/2026-12-02-session21-supplements-answers.md`), and three archives of 2026-12-02 (continuity; PINS-TXN in two
  revisions) with a restart brief.
- **Next, in order:** a stable head; the CONE acceptance replay; meanwhile and after it, without Lean:
  the PINS-TXN round-3 review; integration of the portability change. With Lean free: RESG (compile version 3,
  update the affected sanity theorems and plants, register, run, freeze, blind review, route, proofs); LCOMP
  (integer witness, composite-modulus control, compile, sanity, freeze); REP-C item 5 implementation (decided:
  option (ii) of `docs/design/2026-12-02-repc5-consumer-coverage.md` with the owner's answers; its tests use
  stand-in executables, so never during a replay), then items 6, 10, 8, 9.
- **Open for the owner:** the R14 archive and the release evidence archive (not attached); whether the backup
  branches are deleted; the dependency pull requests 30, 20 and 7; packaging items of the clean-install check.

## Resume here (session 21 in progress, 2026-12-02, branch `claude/magical-mendel-lxb8rz`, draft pull request 32)

Kept current at each checkpoint; the block below it was written before the session and is historical from here on.

- **Where things stand.** `main` is b7d1db1; its post-merge CI is recorded as green with the comparator check (ledger
  row G0-CI, DONE). The working branch holds the session-20 records, the session-21 intake
  (`review/2026-12-02-session21-packet-answers.md`; the revised research packet is private and outside the tree), the
  log `docs/progress/2026-12-02-session21-log.md` and the ledger `docs/progress/2026-12-02-session21-ledger.tsv`
  (read the ledger before starting anything). Owner decision of 2026-12-02 on the release-transition gate:
  `docs/decisions/2026-12-02-session21-g0-development-authorisation.md` (development is not acceptance; nine
  constraints).
- **Batch CONE is frozen and reviewed, not proved.** Stamp `stamps/20261202T165633Z-21affbe4ee5e` (statements), stamp
  `stamps/20261202T180034Z-4ba28023dd56` (pre-proof answers, `review/2026-12-02-CONE-preproof-answers.md`: five
  FAITHFUL, no counterexample, no BLOCKER, no MAJOR). 134 pinned statements, 129 proved. Next for CONE: the route
  `docs/proof-CONE.md`, the blueprint and the assembly (an agent was writing them in a worktree when this block was
  written; nothing of it is in the tree until the lead integrates it), a route referee, the proofs of the parts,
  `make verify-all` (isolated), post-proof review. Route in one line: conjugate the hopping by the weight
  (`h_w(z) = h(z) w_q(z)`, a finite-range hopping, no unbounded operator), identify `w·u` with the FRG-E solution for
  `h_w`, and bound `d/dt ‖v‖²` by `2 B_q ‖v‖²` through the anti-Hermitian part. Anchors for both stamps are due by
  2026-12-03 (rule 21; `make anchors` needs the pinned environment of `tools/requirements-ots.txt`).
- **Done this session, in the tree:** REP-C item 7 (`tools/src/inventory.rs`, `tools/src/bin/inventory.rs`,
  `make inventory`, the preflight of `verify_all`; two review passes; on this session's real build tree PASS in all
  three modes); limits and retries around `apt-get` in `.github/actions/setup-lean` (`apt-install.sh`); the residual
  evaluator as a development backend without kind or verdict (`docs/dev/residual-evaluator-spec.md`, 146 fixtures,
  `python/oscint_cert/residual.py`, `rust/oscint-cert/src/residual.rs`; each 146 of 146; a 3000-input differential
  with no disagreement); the clean-install check and the refreshed consumer guide; the fix of the Python package's
  import on Python 3.11.
- **Not in the tree:**
  - PINS-TXN, on branch `claude/magical-mendel-lxb8rz-pins-txn` (local to the session until pushed): implemented as a
    journaled transaction; its independent review found 2 BLOCKER and 2 MAJOR in rollback and recovery (session log,
    row 17:29–17:49); a fix round was running. It needs a fresh review with no BLOCKER and no MAJOR before any push,
    and then its own pull request.
  - Batch RESG (global residual bounds RES-G, RES-B, RES-D for polynomial candidates): draft statements and prose by
    the lead in the session scratch, checked on 300 random models in scratch; a sanity agent and a test author were
    at work. Order still owed: sanity layer and plants, registration of the numeric test before its first run, the
    run, the freeze, blind review. No proof exists and none may be written before the answers are stamped.
- **Proposed lessons, for the owner (rule-file procedure; `docs/lessons.md` is unchanged):**
  1. Removing, renaming or moving a module reconciles its build products under `.lake/build/` in the same operation;
     `make inventory` (and `verify_all` before its first step) checks this read-only and prints the exact files; it
     never deletes (owner decision 7 of 2026-12-01; the 4495da7 run).
  2. A repository-wide rewrite never touches records: managed lines are rewritten inside their slots only, and an
     unclassified occurrence fails (the v0.8.0 pins incident).
  3. An agent gets its own temporary directory and never deletes by pattern in a shared one (this session: an agent's
     clean-up removed a running push gate's test directory).
  4. "Run every CI command locally" does not cover a different tool version on the runner: read the first CI run of
     every new test (this session: a Rust test helper that depended on cargo's directory layout).
  5. A time in a log row is read from a command, never estimated (this session: four estimated times, corrected by
     appended rows).
- **Open for the owner:** FRG finding C-1; HOP-E activation; the R14 original archive and the release evidence
  archive (neither was attached to this session, so R14-DERIV, ACCEPT-R14 and the fixtures of REP-C item 10 are
  blocked); the dependency pull requests 30, 20 and 7; whether the fixture directory of the residual evaluator stays
  Apache-2.0 (as test data) or follows `docs/**` (CC-BY-4.0); packaging items found by the clean-install check
  (licence files in the wheel, sdist and crate; a `kinds` subcommand for the Rust command line).
- **Next, in the owner's order:** REP-C item 5 (one consumer verification: the coverage relation of the two
  invocations in `ci.yml`'s consumer job first), then items 6, 10, 8, 9; alongside, CONE's proofs and replay, RESG's
  freeze, and the remaining rows of the ledger (SWEEP, ROBUST, LCOMP, ADOPT-M2, SPEC, the analytic lane).
- **Environment.** As the block below says; in addition this session keeps Lean worktrees with their own copies of
  `.lake/build` and hard-linked `.lake/packages` (2.4 GB each), which Lake accepts without rebuilding.

## Resume here (session 21, prepared 2026-12-02; historical once the session started)

- **Baseline.** `main` is b7d1db1 (2026-12-02T15:09:59Z): the merge of pull request 31 into ba6df4c, the commit of
  v0.8.0; its tree bba22a7f is the one verify run 46890243040 checked and the comparator check passed (34 of 34). The
  session-20 records after ba6df4c (log rows, ledger rows REL-080, PINS-080 and PINS-TXN, this hand-off, and
  `tools/check_comparator_jobs.py`) are on branch `claude/nice-johnson-1vq2nh`, which has `main` merged in (9265300);
  no pull request is open for it. They reach `main` through a pull request the owner merges; until then session 21
  starts from that branch, not from `main` alone. The post-merge CI of b7d1db1 (`ci` run 46911257834, `verify` run
  46911258579) was still running when session 20 ended: read its result from GitHub and record it in the session-21
  log first.
- **v0.8.0 is published and unchanged:** annotated tag `v0.8.0` (81fb6570) on ba6df4c; release 465848230, its body
  and its three assets checked byte for byte again after the merge (session log, 2026-12-02 15:12–15:13).
- **Inputs only the owner holds** (private; never in the repository or its history: rule 19, lessons 46, owner
  decision 16 of 2026-12-01):
  - the revised research packet for session 21. It was not in the session-20 container (only the session-20 packet
    was). At intake: record its SHA-256 and check it against the owner's value; write the intake in the lead's words
    (as `review/2026-11-30-session20-packet-answers.md` did); keep its master prompt and any verbatim text out;
  - the original R14 archive (SHA-256 2e5bc475…f680), for the repository-safe derivative of decision 16;
  - `session20-release080-evidence.tar.gz` (SHA-256 ca69a06e…2d9f), for the path-clean fixtures of REP-C item 10.
- **Decisions in force:** `docs/decisions/2026-11-30-session20-owner-decisions.md`,
  `docs/decisions/2026-12-01-session20-owner-decisions.md` (decisions 1 to 16 and "Order after the release" under
  "How the lead applies it"), `docs/decisions/2026-12-02-release-pins-correction.md`, and the session log rows of
  2026-12-02 (pull request 31 accepted and merged; work package closed; this preparation). Still open for the owner:
  FRG C-1 and HOP-E activation. Where the revised packet differs from these, ask the owner which governs and record
  the answer.
- **Done; do not redo:** release v0.8.0 and its post-release checks; the release-pins correction
  (`tools/release_pins.py` as the one definition, `tools/test_release_pins.py`, the record above); the comparator
  check script, committed byte for byte (read-only, not wired into CI); 129 of 129 pinned statements machine-checked
  as stated (`docs/STATUS.md`); the R14 original exported to the owner; the evidence archive exported to the owner.
- **Acceptance requirements unchanged.** Nothing here lowers them: the local full acceptance replay is not replaced by
  CI evidence (decision 9); green aggregate status is not acceptance, and every comparator and mandatory obligation
  must be shown to have run and been accepted (decisions 3, 10, 15); ACCEPT-R14 stays unaccepted until its fresh
  review and the other gates pass (decision 16); CONE stays unfrozen until it returns from 01d8042 and is frozen
  through the normal procedure (decision 1); rule 18 (push gate before every push) and the exclusive Lean lock hold.
- **Session-21 assurance backlog**, in the owner's order ("Order after the release"): REP-C item 7 (early stale-build
  inventory; the lesson through the rule-file procedure) and item 5 (one consumer verification); then items 6
  (sharded replay), 10 (CI aggregation and comparator exit 3; run 46461649501 is the regression case), 8 (comparator
  scheduler, with REP-B) and 9 (reuse research), interleaved with CONE's return and freeze and the fresh review of
  R14, under the exclusive Lean lock. Carried items: **PINS-TXN** (new, non-blocking: `record-release` all-or-nothing
  in the checkout it runs in, files replaced atomically; ledger row PINS-TXN gives the acceptance tests); a lesson on
  records and repository-wide rewrites (rule-file procedure); `setup-lean` `apt-get` timeout and retries;
  `tools/publish_release.sh` portability and its tool requirements in the notes; the R14 derivative; ACCEPT-C.
- **Research alongside** (decision 11): CONE, conditional HOP-E, ADOPT-M1, the computational optimisation work, and
  the Lattices, Asymptotic Spectra and Certified Propagation bridges through the normal research-packet intake.
  Verification work must not consume the whole campaign.
- **Environment.** A fresh container has no Lean toolchain outside the checkout: install the one `lean-toolchain`
  names, as `.github/actions/setup-lean` does, before `make quick`. The owner's macOS needs GNU findutils and
  coreutils first on the path for `tools/publish_release.sh`.

## Resume here (session-20 wrap-up, 2026-12-02; historical up to the merge of pull request 31)

- **v0.8.0 is published** (by the owner, 2026-12-02T05:16:49Z, with `tools/publish_release.sh`): the annotated tag
  `v0.8.0` points at ba6df4c, the merge of pull request 29 into `main`. Its tree equals that of 96c1ca3 (the pull
  request's head, the evidence commit) and of the merge-test commit 276c43c that the final verify run tested. The
  release's assets and body are byte for byte those of `release-candidate` run 46721147907 (44 of 44 jobs passed);
  the comparator check (owner decision 15) passed on that run and on the pull request's final verify run (46680599806,
  attempt 2; attempt 1 was cancelled by a runner hang and is kept). c4e4576 is the replayed commit, not the tagged
  one. Details: session log rows from 15:25 on 2026-12-01; ledger row REL-080.
- **Pull request 31 (`release/v0.8.0-pins`), corrected before the merge, was merged by the owner as b7d1db1.**
  `post-release.yml` run 46815947021 passed and opened it, but its line-wide pin rewrite had also changed row
  "01:31–01:45" of the session-20 log. Owner decision of 2026-12-02: correct it before the merge, in new commits.
  4f3fecd and 8101a18 (fast-forwards; no force-push, no tag moved) restore the row byte for byte and add
  tools/release_pins.py, the one definition of the release pins that the post-release rewrite, `tools/check_docs.py`
  and `tools/check_release_pin.sh` read: managed pin lines are rewritten inside their tag slots only, records never,
  and an unclassified pin fails. Its tests run the real rewrite on disposable repositories; the record is
  docs/decisions/2026-12-02-release-pins-correction.md (both on that branch until the merge). On 8101a18: push gate
  exit 0, `ci` and `verify` green (42 of 42 check runs), comparator check PASS (34 of 34). After the merge the owner
  records the Zenodo version DOI (`CITATION.cff`, README). Details: session log rows from 05:42 on 2026-12-02;
  ledger row PINS-080.
- **Order of work now** (`docs/decisions/2026-12-01-session20-owner-decisions.md`, "Order after the release"): REP-C
  item 7 (early stale-build inventory; the new lesson goes through the rule-file procedure) and item 5 (one consumer
  verification); then items 6, 10, 8, 9, interleaved with CONE's return from 01d8042 and its freeze, and the fresh
  review of ACCEPT-R14, under the exclusive Lean lock. The research programme continues alongside (decision 11).
- **Comparator check:** `tools/check_comparator_jobs.py` is the script used for the release, committed byte for byte
  (SHA-256 8874d003…9cdc, read-only, not wired into CI; its docstring states the rule). It passes runs 46592820593,
  46680599806 (attempt 2) and 46721147907, and fails 46461649501 (CHEB and SPLIT skipped), 46552605211, a wrong subject
  or workflow, `ci.yml` run 46592820546 and 46680599806 attempt 1. Its raw material (the recorded API responses of
  46461649501, the 15 mutations and their stub `gh` scripts, which hold the old session's scratch paths) is in the
  owner's private archive `session20-release080-evidence.tar.gz` (SHA-256 ca69a06e…2d9f); REP-C item 10 makes
  path-clean committed fixtures from it. Ask the owner for it; the public runs' logs can also be recorded again from
  GitHub while GitHub keeps them.
- **ACCEPT-R14:** the original archive (tarball SHA-256 2e5bc475…f680, 88 files) is the owner's private copy and
  never enters the repository. The repository-safe derivative (owner decision 16) needs that archive from the owner.
  Known: `accept-r14.patch` changes six files (`Makefile`, `docs/acceptance/README.md`, `tools/acceptance.py`,
  `tools/test_acceptance.py`, `tools/release_preflight.sh`, `tools/src/bin/verify_all.rs`) and adds a seventh, the
  receipt producer replay_receipt.py in the tools directory (not in the tree); its base blobs are unchanged from a5ade5e through ba6df4c, and `git apply --check`
  passes on ba6df4c. Leave out the brief, the agent's report and `start.txt`; the outputs hold scratch paths; inspect
  every other file before anything enters the tree. R14 stays unaccepted until its fresh review.
- **Follow-ups from this release (for REP-C):** a timeout and retries on the `apt-get` step of `setup-lean`; the replay
  job's runtime varies by runner (lean-replay step 48.5 and 77.3 min on the same commit; the release-candidate replay
  job 85 of its 120 min); `tools/publish_release.sh` portability (GNU `find -printf` and `sha256sum --strict --quiet`
  stopped the owner's macOS dry run for v0.7.0 and again for v0.8.0; GNU findutils and coreutils first on the path
  worked both times) and its tool requirements in the notes' publishing section, which the lead's hand-off of
  v0.8.0 omitted (process deviation, logged).
- **Still current from the block below:** the owner decisions open (FRG C-1; HOP-E activation), CONE's state, the
  development checkers, and the open items carried.

## Resume here (session 20, 2026-11-30/12-01, branch `claude/nice-johnson-1vq2nh`, pull request 29, merged 2026-12-01; historical up to the release)

- **Where things stand.** Branch base: `main` at ffb623e (merge of pull request 28). The owner's directives and
  decisions of 2026-11-30 and 2026-12-01 (`docs/decisions/2026-11-30-session20-owner-decisions.md`; later decisions in
  the session log, rows from 22:56 on 2026-11-30; those of 2026-12-01 from 11:16 on in
  `docs/decisions/2026-12-01-session20-owner-decisions.md`) drive the session; session log
  `docs/progress/2026-11-30-session20-log.md`; ledger `docs/progress/2026-11-30-session20-ledger.tsv` (read it before
  starting anything). Pull request 29 is open; the owner merges, tags and publishes, nobody else.
- **Release v0.8.0 is prepared in this pull request** (owner decisions of 2026-12-01,
  `docs/decisions/2026-12-01-session20-owner-decisions.md`; ledger row REL-080): versions in the four metadata files,
  publication date 2026-12-02 (not earlier; CHANGELOG `## v0.8.0 — 2026-12-02`), `docs/release-notes/v0.8.0.md`;
  `tools/release_preflight.sh 0.8.0` passes. The acceptance replay of the release-preparation commit c4e4576 passed
  (`docs/replay/2026-12-01-session20-c4e4576-verify-all.txt`); a full run of 4495da7 had failed closed on build
  products the CONE draft files had left in `.lake/build/` (`docs/replay/2026-12-01-session20-4495da7-verify-all-fail-closed.txt`,
  kept, not acceptance evidence). Still owed: the final push with full CI and the comparator check of its verify run
  (scratch `release080/check_comparator_jobs.py`, owner decision 15); then the owner merges and dispatches
  `release-candidate`, the lead runs the comparator check on that run, and the owner publishes. If publication slips
  past 2026-12-02, the three dates change first (Publishing, step 1, of the notes). No release stamp (owner decision
  14). The session's stamps are anchored (rule 21, 2026-12-01). CI is batched by checkpoint: interim pushes carry
  `[skip ci]` in the head commit.
- **Machine-checked as stated (129 of 129 pinned statements).** This session added batches SPLX (4), CHEB (7) and SPLIT
  (3) (replays `docs/replay/2026-11-30-session20-SPLX-verify-all.txt`, 9668d7d, and
  `docs/replay/2026-11-30-session20-CHEB-SPLIT-verify-all.txt`, f3a2d6d; the second records an isolation-watcher sample
  that saw stub scripts named `lake` from an agent's cargo test).
- **Batch CONE (packet step 10)** has five draft statements, a sanity layer (94 theorems) with 30 planted controls, and
  a registered numeric test that passed (`docs/prereg/2026-11-30-CONE.md`); it is not frozen. Its four Lean files were
  taken out of the tree for release 0.8.0 (owner decision) and are in the history at 01d8042: restore them unchanged on
  the next branch after the release, then freeze (`docs/statements.md`, "Batch CONE", item 8 lists the sanity findings).
- **Checkers (development, not published):** 0.5.0 in both languages (contract 0.3 opt-in; `hop-entry` gated), the
  half-depth numerator, the target-cone recurrence, the Python worker wrapper, and the experimental workflow facade
  `oscint_cert.workflow` (ADOPT-M1; three rounds, the second reviewed with no BLOCKER and no MAJOR).
- **Not committed, in the session scratch (lost with the container; the ledger says how to redo them):** the
  acceptance producer, round R14 (`tools/acceptance.py`, a receipt producer, an owner script; R13 found one BLOCKER and
  three MAJOR in R12, R14 answers them with content-based rules and needs a fresh review before any commit). Its
  original archive (88 files with SHA-256 sums, among them the brief and the agent's report) was exported privately to
  the owner on 2026-12-01 and never enters the repository (rule 19, lessons 46, owner decision 16); after the release
  a separate repository-safe archive with its own manifest is prepared, every file inspected.
- **Owner decisions open:** FRG post-proof finding C-1 (a recorded rule-4 breach) for the acceptance manifest; HOP-E
  activation (owner decision 5).
- **Next steps after the release:** restore and freeze CONE; a fresh review of ACCEPT-R14; the REP-B memory
  qualification in an exclusive Lean window; anchors a day after every new stamp (rule 21).
- **Open items carried:** Rust `SITE_WORK_BUDGET` 4.096·10⁷ against Python's 2·10⁷ (both outside the envelope);
  the README allowlist caveat (lakefile `readmeFile`); duplicated helper lemmas across the CHEB/SPLIT parts (B-PP-1);
  `splx*_hasDerivAt_K1` duplicated (NIT).

## Resume here (session 18, 2026-11-29, branch `claude/bold-cori-toruaj`, pull request 28, merged; historical)

- **What this session did** (the session-18 revised packet, intake `review/2026-11-29-session18-packet-answers.md`;
  coordination ledger `docs/progress/2026-11-29-session18-ledger.tsv`; the owner's decision of 2026-11-29 after the
  first tranche: draft pull request, the five certificate decisions, assurance findings before merge, the next batch):
  - **Batch FRG, four statements, machine-checked as stated** (replay `docs/replay/2026-11-29-session18-verify-all.txt`,
    8240068).
  - **Batch PRP, five statements, machine-checked as stated** (replay `docs/replay/2026-11-29-session18-PRP-verify-all.txt`,
    c9a7bda; `OscInt/Statements/FiniteRangePropagation.lean`,
    frozen at `stamps/20261129T112906Z-0ccafd7f37d8`; pre-proof answers stamped `stamps/20261129T131153Z-865ea680ab04`;
    route `docs/proof-PRP.md`; post-proof and claims answers `review/2026-11-29-PRP-post-proof-answers.md`): PROP-P,
    PROP-S, PROP-U, PROP-R (the exact Gaussian-integer recurrence is the Taylor polynomial) and HOP-E (the single
    statement of the certificate kind `hop-entry`). See `docs/STATUS.md` for the current status words.
  - **Certificate contract 0.2** (`docs/contract/certificate-v0.2.md`, revisions 1 and 2) and the checkers 0.3.0/0.4.0
    of both languages (two separate implementers); `hop-entry` implemented and gated: never CERTIFIED until HOP-E has
    passed the acceptance protocol and the owner has decided `docs/design/2026-11-29-acceptance-provenance.md`.
    Engineering review answered (`review/2026-11-29-contract-v02-review-answers.md`): E-6 closed (M-1, M-2), Rust trust
    boundary closed, differential with expected statuses (`python/tests/differential-2026-11-29-hop-entry.txt`).
    Second engineering review, of hop-entry 0.4.0 and REP-B, answered (`review/2026-11-29-hop-entry-repb-review-answers.md`):
    no HIGH; the stale "HOP-E has no proof in the shipped list" wording corrected (there the gate alone stands).
  - **Assurance:** fail-closed enumeration in commit, challenge, stamp and the audited tools (9070ff8), E-3 and E-5
    controls, the README control in `make docs-check`.
  - **REP-B:** the bounded pool for the per-module replay step is integrated with default 1 (sequential); its
    qualification on the real workload passed equivalence, fault injection and isolation, not memory
    (`docs/replay/2026-11-29-REP-B-equivalence.txt`); enabling it by default is an owner decision after a memory
    measurement.
  - **Process deviations,** recorded in the session log (correction rows) and in the answers files: commits, push gates
    and Lean jobs during review windows; claims written before their evidence (a commit message; contract section 8's
    0.4.0 sentence); briefs of the first hours not kept as files (from 09:44Z all briefs and task texts are kept with
    their SHA-256).
- **Exact next step.** The owner's decisions: the acceptance-provenance design (then whether to lift the hop-entry
  gate, which needs a contract revision and new checker versions); marking pull request 28 ready, so that `verify.yml`
  runs its full replay on the head (or running `verify.yml` by `workflow_dispatch`), then merge; enabling REP-B by
  default (after a memory measurement); any release (none approved). The commits after c9a7bda change no Lean file,
  statement, stamp, comparator or file under `tools/` (in the checkers only comments, documentation, one test's text
  and one unreachable reason's wording); a replay of the final head is the CI's `verify / verdict` once the pull
  request is ready.
- **Not done, with the reason (ledger):** PROP-B and HOP2 (finite devices, path exclusion), LOC-S, TRANS, A5L, D4,
  PDE: not started (session capacity). The arithmetic/RH work package: deferred by the owner. Report D: absent; no
  claim. Open engineering items: N-6 of the engineering review (two tools ignore a malformed pin line; never a PASS);
  REP-B memory not measured; Rust closed-stdin behaviour (a recorded contract difference); from the second engineering
  review, L1 (the checkers' budgets and so their statuses differ outside the hop-entry envelope; permitted), L3 and N2
  (the Makefile's `JOBS` taken from the environment, and its quoting), N1 (standard output with JOBS > 1), N3 (a
  worker panic drops that worker's earlier results; fails closed).
- Session record: `docs/progress/2026-11-29-session18-log.md`.

## Resume here (session 17, 2026-11-28, branch `claude/sleepy-davinci-0hoj9d`, pull request 27; historical)

- **What this session did** (one consolidated branch and pull request at the owner's request, from the post-K2
  research packet; intake `review/2026-11-28-postK2-packet-answers.md`):
  - **Three batches, six statements, all proved in Lean**, frozen at `stamps/20261128T135153Z-9d2a650ee1ec` before
    any proof (registry 106):
    - SPL-N (`OscInt/Statements/StationaryLeadingSharp.lean`): `splKernelCap`, `splKernelLower`,
      `stationaryLeadingSharp` and `stationaryLeadingSharpness`. The best constant of SPL-K lies in
      `(72197399/10⁸, 360987/500000]`; nothing is claimed about where the maximum is.
    - A5U (`OscInt/Statements/TriangularCrossover.lean`): `triCrossoverUpper`, decay uniform across `a₀ = ±1/(2√2)`
      with the envelope `E`; an upper bound only.
    - LOC2 (`OscInt/Statements/TorusLocalizationC2.lean`): `torusLocalizationC2`, K2-F for `C²` cutoffs with an
      explicit constant.
  - **Reviews.** Blind pre-proof reviews were answered and stamped (`stamps/20261128T154444Z-e9c0ea9fb732`). The
    routes are `docs/proof-SPLN.md`, `docs/proof-A5U.md` and `docs/proof-LOC2.md`, with the route-referee answers in
    `review/`. Post-proof reviews were answered (`review/2026-11-28-SPLN-LOC2-post-proof-answers.md`,
    `review/2026-11-28-A5U-post-proof-answers.md`), stamped `stamps/20261128T174120Z-0300fe13b7d5`: no BLOCKER; one
    MAJOR against a record, corrected.
  - **Plants.** The owed plants have compiled witnesses (`docs/replay/plants/2026-11-28-owed-A-2-L-i/`), and so has
    K2's F-a (`docs/replay/plants/2026-11-28-K2-F-a-witness/`).
  - **Push gate.** Made fail-closed (`review/2026-11-28-push-gate-review-answers.md`); no hook is installed.
- **Final replay done.** The isolated `make verify-all` of f5d53bd passed (RESULT PASS, exit 0, watcher 202 of 202
  samples clean; `docs/replay/2026-11-28-session17-verify-all.txt`), so the six STATUS rows say "machine-checked as
  stated (replay of f5d53bd)". Later commits change records and CI time limits only.
- **Exact next step.** Pull request 27 is marked ready for review, so `verify.yml` runs on the clean runner. Read the
  CI result of its head: `ci.yml` (`quick`, `tools`, `consumer` with its negative controls) and `verify.yml`
  (`build`, `replay` with nanoda from source, `commitments`, 29 comparator jobs, `verdict`). If a job fails, fix
  it on this branch, without another pull request. The owner reviews and merges.
- **Not done, with the reason:**
  - **Report D** (38/5): the report is not available to the repository. The owner must supply it; intake would come
    first.
  - **HOP and PDE work packages** of the packet: not started as batches (the three batches above took the session).
    Scoping, the lead's checks of the packet's constants and the plan (HOP-1, PDE-1, PDE-2):
    `docs/design/2026-11-28-HOP-PDE-scoping.md`.
  - **Owner items:** lessons.md entry 54 says "13 planted cases" (stale; rule files change only by owner decision);
    whether to install `tools/pre-push-hook.sh` on the owner's machine (the lead's view: worth it for a person's
    pushes; in an agent session it would repeat the `make push-gate RUN=1` that rule 18 already requires, so it was
    not installed here). The missing TRI and K2 entries of CHANGELOG "Unreleased" were added in session 17.
- **Order, said plainly.** Each batch's statements were frozen, stamped and blind-reviewed before any proof. Proof
  agents drafted parts in scratch while route referees read; for A5U, three of the six agents finished after that
  review ended, and no part changed in response to it. The answer files give the times.
- Session record: `docs/progress/2026-11-28-session17-log.md`.

## Resume here (session 16, 2026-11-28, branch `claude/friendly-ramanujan-4aivas`, draft pull request 26; historical)

- **Batch K2** (owner's decision 2026-11-27; integration requested 2026-11-28): sharp fixed-coupling decay of the
  anisotropic triangular lattice kernel, `t^{−2/3}` at α ∈ {0, ±1/(2√2)}, `t^{−3/4}` otherwise: upper bound at every
  site for real `t ≥ 1`, lower bound at some site for real `t ≥ T_α` (sup over sites). Six statements in `OscInt/Statements/TriangularDecay.lean`:
  - K2-L, the local bound of order m;
  - K2-MA and K2-ML, the monomial asymptotics and the monomial lower bound;
  - K2-F, the Fourier localisation;
  - K2-U and K2-D, the global upper and lower bounds.

  Sanity layer `OscInt/Front/TriangularDecaySanity.lean` (101 theorems); plants `docs/replay/plants/2026-11-28-K2/`
  (15 plants); challenge `Challenge/TriangularDecay.lean`; `comparator-K2.json`. Registered test K2: OVERALL PASS
  (`docs/prereg/LEDGER.md`). **Frozen 2026-11-28:** stamp `stamps/20261128T013824Z-c5c04f495284` on c5c04f4 (three
  RFC 3161 tokens, 01:38:31Z), pinned; registry 100 statements, all 100 machine-checked as stated since the replay of 637972c.
- **Evidence before the freeze:** the external packet and its route referee J, answered in
  `review/2026-11-28-K2-packet-answers.md` (sections 6 and 7 hold the findings and the decision record).
- **Route as proved** (`docs/proof-K2.md`, sections 8 and 9):
  - Upper bound: order-m clone of `OscInt.Cusp.cuspBoundGen_of` (`TriangularDecayLocal`), with the operator
    `Gop` of `TriangularDecayNormalized` (route section 8, item 1, option (a)). The global patching uses the
    repository's partition of unity (`TriangularDecayPatch`), and the case split is in `TriangularDecayUpper`.
  - Lower bound: monomial bounds (`TriangularDecayMonomial`), the product normal forms (`TriangularDecayNormalForm`,
    with the 1D triangular substitution and no separate plateau), the Fourier decay and the torus expansion
    (`TriangularDecayFourier`, `TriangularDecayTorus`), and the witnesses in `TriangularDecayLower`.
  - Blueprint `Blueprint/TriangularDecay.lean`: 13 propositions, plus P4, the reused proved
    `OscInt.Cusp.transverseNonStat`.
- **State at 07:45 on 2026-11-28: batch K2 complete.**
  - Blind pre-proof review answered and stamped: `stamps/20261128T023440Z-e368c37563ab`;
    `review/2026-11-28-K2-preproof-answers.md`.
  - Route `docs/proof-K2.md` (section 8 after the route referee, `review/2026-11-28-K2-route-referee-answers.md`).
  - Blueprint `Blueprint/TriangularDecay.lean`: 13 parts, all proved by agents and verified by the lead.
  - All six K2 statements proved in Lean (`OscInt/Front/TriangularDecayFinal.lean`).
  - Post-proof reviews answered (`review/2026-11-28-K2-post-proof-answers.md`), answers stamped
    `stamps/20261128T043554Z-ae22fc831445`; owed plants A1 and A2 detected.
  - **Full isolated replay of 637972c: RESULT PASS** (`docs/replay/2026-11-28-K2-verify-all.txt`: 2833 of 2833
    theorems clean, six kernels, comparator-K2 accepted against the freeze stamp, watcher 177 of 177 clean). The six
    STATUS rows say "machine-checked as stated (replay of 637972c)".
- **Open.** Plant F-a (K2-F without its support condition): refuted on paper (external follow-up, checked by the
  lead, numeric check `numerics/results-k2-fa-check-2026-11-28.txt`); no compiled witness, so the ledger outcome stays
  NOT DETECTED. A Lean witness is a separate task (not started). Push-gate enforcement by a pre-push hook: recommended
  by the external review, not done (own pull request, owner decision). Answers:
  `review/2026-11-28-K2-pr26-external-review-answers.md`.
- **Exact next step.** Pull request 26 is marked ready for review so that the clean-runner jobs of `verify.yml`
  run on its final head; the owner merges (merge commit) once they pass, then checks CI on `main`. The next batch is the owner's choice from the
  list in the session-15 block below (SPL-N, Report D, the parameter-uniform A5 crossover); none is started.
- **CI on pull request 26.** Green from ac65d22 on (the pre-freeze `static` and `consumer` failures were the
  designed state of an unstamped statement file).
- **Out of scope** (owner): RH/GRH, parameter-uniform crossover, SPL-N, Report D.
- Session record: `docs/progress/2026-11-28-session16-log.md`.

## Resume here (session 15, 2026-11-26/27, branch `claude/jolly-euler-r4c7d1`; read before the session-13 block below)

- **Batch TRI** (owner's decision 2026-11-27: the classification K1 and the coefficients K3 of the phase
  `cos x + cos y + α cos(x + y)`): four statements in `OscInt/Statements/TriangularAniso.lean`, sanity layer
  `OscInt/Front/TriangularAnisoSanity.lean`, plants `docs/replay/plants/2026-11-27-TRI/`, challenge
  `Challenge/TriangularAniso.lean`, `comparator-TRI.json`. Registered tests TRI (FAIL, resolution), TRI-2 (FAIL,
  deduplication at the A5 points, explained by `numerics/review/tri_diag_a5_dedup.py`), TRI-3 (PASS): rows in
  `docs/prereg/LEDGER.md`. The lead read a T1 (ii) FAIL by the first registration's "until it is explained"; the
  owner may overrule (session log, 03:35). **Frozen 2026-11-27:** stamp `stamps/20261127T060115Z-bb3a05c4b143` on
  bb3a05c (three RFC 3161 tokens, 06:01:23Z), pinned; registry 94 statements, 4 not proved at the freeze (all 94 proved now).
- **Batch TRI machine-checked as stated (2026-11-27).** Blind pre-proof review: four FAITHFUL, no counterexample
  (`review/2026-11-27-TRI-preproof-answers.md`, stamped `stamps/20261127T070956Z-e692d7e55078`). Route `docs/proof-TRI.md`,
  route referee answered (`review/2026-11-27-TRI-route-referee-answers.md`). Final theorems in
  `OscInt/Front/TriangularAnisoFinal.lean` (`OscInt.API.triClassification`, `triA5Locus`, `triA5Witness`, `triQuartic`,
  and the bite `triQuarter_halfPi_not_isA5`). Post-proof reviews: four FAITHFUL, SOUND, claims supported, no BLOCKER or
  MAJOR (`review/2026-11-27-TRI-post-proof-answers.md`, stamped `stamps/20261127T104856Z-9d710be13bd9`). Full replay of
  2152425: RESULT PASS (`docs/replay/2026-11-27-TRI-verify-all.txt`). Plants TRI-W-a and TRI-X-a/b closed
  (`docs/replay/2026-11-27-TRI-plants-closed.txt`); definition mutations M1, M2 tested
  (`docs/replay/2026-11-27-TRI-definition-mutations.txt`). Optional follow-up: a Lean "no A4 point" needs the bridge lemma to
  order 5 (clarification TRI-c of `docs/statements.md`). **Exact next step,** in the owner's order: K2 as its own batch (generic order-m local lemma
  uniform in the velocity, monomial asymptotics, Fourier localisation, the two global statements, the bridge lemma
  of `review/2026-11-27-K2-proof-answers.md`), SPL-N, Report D (38/5), the parameter-uniform A5 crossover.
  Before freezing K2, read section 5 (erratum) of that file: the A3 bridge without the factor 24 (proved,
  `OscInt.API.ReducedBridge.bridge`), TRI-W's fixed basis v = (1, 1), w = (1, −1), and the α = 0 lower bound at all
  real times, which T6L (integer times) does not give.
- **Owner items open:** the Popov 2008 PDF (paywalled, unread); the human-only Scholar/MathSciNet queries in
  `review/2026-11-26-A5-handoff-answers.md`, section 5.
- Session record: `docs/progress/2026-11-26-session15-log.md`.

## Resume here (session 13, 2026-11-16; kept current at every checkpoint)

- **START HERE (state at the end of session 13, 2026-11-20; everything is pushed; nothing is running).**
  1. **Release.** v0.7.0 is published (annotated tag at 5d85acb), and its pins pull request is merged: `main` is at
     d1c05fd. Still the owner's: the Zenodo version DOI into `CITATION.cff` and the README when it is minted.
  2. **This branch**, `claude/batch-sp-leading-term` (no pull request yet), holds batch SPL (four statements,
     machine-checked as stated, not released) and the opening of batch TSD. **First action of the next session:**
     merge `main` into it. Never rebase and never squash: three stamps name its commits (5491b10, 3e07630,
     3c69b82). A trial merge on 2026-11-20 conflicts in exactly two files: `README.md` (restructured on `main`,
     pins moved to v0.7.0; re-apply this branch's SPL lines to the new layout: 90 statements, the four of SPL on
     the development branch only) and the end of `docs/progress/2026-11-16-session13-log.md` (keep both sides'
     rows, in time order). `CHANGELOG.md` merges by itself. Gate with `make quick`, then ask the owner for a pull
     request into `main` (merge commit; owner decision `docs/decisions/2026-11-20-batch-two-saddle.md`). v0.8.0
     comes later.
  3. **External reports are waiting with the owner** (sessions of another model family run from six prompts of
     2026-11-20; the session log's row of about 13:45 has the prompts' hashes and aims: A explicit zeta bound with
     the sharp constants; B stationary-phase constants; C lattice decay; D sharp third-derivative constant; E
     Hankel bound; F audit of the two-saddle lemma in use). For each report: copy to an isolated directory, hash,
     list an archive before extracting, read scripts before running them, have a fresh agent check it against a
     brief with a logged hash, answer under `review/`, and only then use anything. A report's "verdict" is a
     claim until checked. The owner's aim (in conversation, 2026-11-20): a result that is new, not only a
     formalisation; candidates in the lead's order of promise: A, D, B, then C. Any claim of novelty goes through
     the prior-art gate and is worded "not found in the literature searched".
  4. **Batch TSD** (Lemma E.1 of hexagon:2611.00174v1, the two-saddle steepest-descent lemma): no statement is
     drafted. Three readings agree that the lemma is true as printed, and the statement to freeze is written out
     in section 4 of `review/2026-11-20-TSD-step-referee-answers.md`. **Next step:** the prose in
     `docs/statements.md` (a core statement on two analytic functions, whole-line symmetric form; the printed
     lemma as a corollary with the Hankel function as a parameter and the printed constants), then a registered
     numeric test, the Lean statements with a sanity layer and plants, freeze, blind review, and only then proofs
     (blueprint: the estimate part and the deformation part of section 1 there; Mathlib has Cauchy on rectangles
     and primitives on convex sets). Reports E and F bear on this batch.
  5. **Smaller open items.** `tools/publish_release.sh` needs GNU `find` and `sha256sum` (it stopped on the
     owner's macOS; make it portable and name its requirements in the notes' publishing section). The SPL sources
     are not in `docs/references.bib`. A "replayed" field in the registry is the owner's call. Anchors to run, a
     day or more after each stamp: 9ae784e8, 1aa26b0f, 5491b10b, 3e07630d, 3c69b821. Certificates for a later
     SPL-N: `numerics/results-spl-n-certificates-from-checker-2026-11-20.txt`.
  6. **Working rules learned in session 13** (lessons 62 and 68): push after every unit and record a launch before
     making it, because a usage limit stops everything at once; while agents write in the tree, run the gate on a
     clean checkout; every Lean run of every agent, referees included, goes through one lock; text for an agent is
     never passed through an unquoted shell here-document. The lead's scratch does not survive the container:
     briefs, referees' scripts and extracted bundles of session 13 are gone unless the owner kept the bundles.
- **Two branches (owner decision 2026-11-19, `docs/decisions/2026-11-19-next-batch-spl.md`).** The release
  candidate v0.7.0 is the branch `claude/dreamy-ptolemy-7hs5wb` at 66a88bc (pull request 19) and is not to be
  changed. This branch, `claude/batch-sp-leading-term`, starts from 66a88bc and carries the next batch, **SPL: the
  one-variable stationary-phase leading term with an explicit remainder**; no pull request; after v0.7.0 is published, merge `main` into it
  (never rebase: stamps name its commits; the first bullet above). State of the batch: the session log's last rows. Order of work: prior-art gate,
  registered numerics, proof plan with a plan referee, statements and freeze, blind review, proofs
  (`CONTRIBUTING.md`); no Lean proof text before the answers to the blind review are stamped.
- **Batch SPL, state on 2026-11-19 (nothing is running):** done: opening note
  (`docs/design/batch-SPL-opening.md`), prior-art gate (identity classical in substance, Erdélyi; constant not
  found; Olver 1974 unread), registered numeric test PASS 12 of 12 (`docs/prereg/LEDGER.md`), proof on paper in
  its second version (`docs/proof-SPL.md`), plan referee answered
  (`review/2026-11-19-SPL-plan-referee-answers.md`). **Exact next step:** write "Batch SPL" in
  `docs/statements.md` and a new statement file StationaryLeading.lean under OscInt/Statements/ (statements SPL-I, SPL-S, SPL-K with 7/8,
  SPL-A; class: C³ with `g, g′, g″, g‴` integrable; SPL-N is not in this freeze) with a sanity layer and recorded
  plants, challenge file and comparator; `make quick`; freeze, `make stamp`, pins; then two blind referees.
  **Done by 2026-11-20 00:10Z:** statement file `OscInt/Statements/StationaryLeading.lean` (draft text unchanged
  since a7fa3dc), sanity layer (96 theorems), 42 planted controls re-run by the lead, challenge file and
  `comparator-SPL.json`, prose in `docs/statements.md`. **Frozen 2026-11-20:** stamp `stamps/20261120T002727Z-5491b10bc8ae` on 5491b10
  (three RFC 3161 tokens, 00:27:34Z), pinned; registry has 90 statements. **Blind review done 2026-11-20:** four verdicts
  FAITHFUL, no counterexample, no BLOCKER, no MAJOR (`review/2026-11-20-SPL-preproof-answers.md`); the answers are
  stamped (`stamps/20261120T011816Z-3e07630da3a5`, 01:18:24Z). **Proved in Lean 2026-11-20:** blueprint of seven
  propositions (`Blueprint/StationaryLeading.lean`), assembly and seven parts in ten files under `OscInt/Front/`
  (`StationaryLeadingFinal.lean` has the four theorems under the challenge names); route referee: no FATAL, no
  MAJOR (`review/2026-11-20-SPL-route-referee-answers.md`); integration checks
  `docs/replay/2026-11-20-SPL-integration-checks.txt`; registry: 90 statements, all with a proving theorem; STATUS
  rows say "proved in Lean". **Post-proof reviews done 2026-11-20:** FAITHFUL, SOUND, no failing regime; one BLOCKER and other
  findings against records, none against a statement, all answered
  (`review/2026-11-20-SPL-post-proof-answers.md`); the conditional and relative plants are closed
  (`docs/replay/2026-11-20-SPL-plants-closed.txt`). The answers are stamped (`stamps/20261120T041355Z-3c69b821f0da`, 04:14:03Z).
  **Replayed 2026-11-20:** `make verify-all` on ff66a2e, RESULT PASS, 04:24:55Z to 07:54:08Z
  (`docs/replay/2026-11-20-SPL-verify-all.txt`); the four STATUS rows say "machine-checked as stated"; all 90
  statements are. **Batch SPL, first freeze, is done.** Exact next steps, in this order of value: (1) owner items
  for release v0.7.0 below, then merge `main` into this branch (never rebase) and `make anchors` for the stamps of
  2026-11-19/20 (five of them now: 9ae784e8, 1aa26b0f, 5491b10b, 3e07630d, 3c69b821), a day or more after each;
  (2) the second freeze of the batch, statements first: SPL-N (the constant 73/100 or 3/4 through the certificates
  kept in the lead's scratch, to be committed when the statement is prepared), a front end for compactly supported
  C³ amplitudes, the negative phase, sharpness for every λ; (3) open items from the reviews: the SPL sources are
  not in the bibliography file; a "replayed" field in the registry is the owner's call; a refactoring that frees
  SPL-I of VC2. While provers write files in the tree, run the gate on a clean
  checkout (a git worktree with the staged change, sharing the Lake build directory and the tools' cargo target directory by symbolic links), or the axiom audit fails
  its count on files not yet imported. Nine external reports and their checks are answered in
  `review/2026-11-19-SPL-external-sessions-answers.md`; section 11 there lists the candidates for later freezes. Release v0.7.0: pull request 19
  was merged by the owner on 2026-11-20 00:06Z (merge commit 06f8e47 on `main`); the owner dispatches
  `release-candidate` and publishes; after that, merge `main` into this branch (never rebase: a stamp names
  5491b10) and run `make anchors` for the three stamps of 2026-11-19/20. The owner may bring reports of external sessions of another model family
  (blind derivation, literature, general phase); answer them under `review/` like the earlier external reviews.
- **Work item (2026-11-19): release candidate v0.7.0.** All 86 pinned statements are proved; the 21 of session 13
  (batches PA, KL, FR, VC2, HW) were machine-checked as stated by the isolated replay of fafd5b8
  (`docs/replay/2026-11-19-session13-verify-all.txt`). Since then, on the owner's instruction, the tree was made
  ready for a release: answers to five external reviews and their corrections, a corrected replay driver, the
  author's name and licence inside every file that can carry them (attribution blocks on the 41 frozen Lean files
  and on 199 records), a validated bibliography (`docs/references.bib`), refreshed guides and metadata, community
  files, and the release content of v0.7.0 (versions, `CHANGELOG.md` section, `docs/release-notes/v0.7.0.md`).
- **Last verified state:** 2113b54: `make verify-all` RESULT PASS (2026-11-19, 18:14:41Z to 21:10:51Z, isolated, the
  corrected driver, raw output kept; `docs/replay/2026-11-19-v0.7.0-verify-all.txt`); the same commit passed on a
  clean GitHub runner (`verify.yml` run 44585759180). It is the replay of record for all 86 statements and for
  v0.7.0. Commits after 2113b54 change documents, metadata notes and records only. The release candidate with
  its replay record is stamped: `stamps/20261119T213636Z-1aa26b0f21a7` on 1aa26b0 (three RFC 3161 tokens verified,
  21:36:44Z; OpenTimestamps pending). Nothing is running. A replay launched earlier on 580e34d was stopped unfinished on the
  owner's instruction and proves nothing.
- **Exact next command:** on 2026-11-20 or later, `make anchors OTS_PYTHON=<pinned environment>/bin/python` (two
  stamps are pending: `20261119T124850Z-9ae784e80e32` and `20261119T213636Z-1aa26b0f21a7`), then commit
  `anchors/ots/`. `tools/release_preflight.sh 0.7.0` must print
  "ready" (the date in `CITATION.cff`, `codemeta.json` and the CHANGELOG heading is 2026-11-20; the owner may
  change it). Publishing is the owner's: merge the pull request, dispatch `release-candidate` on `main`, then
  `tools/publish_release.sh` (`CONTRIBUTING.md`); the post-release pull request moves the install pins to v0.7.0.
- **External review (2026-11-19; an AI system of another model family, one batch per conversation, pinned to
  9ae784e; it cannot run Lean): all five reports answered**
  (`review/2026-11-19-{VC2,PA,FR,KL,HW}-external-review-answers.md`). All 21 statements faithful, true, route sound;
  every finding was against records, tools or process. Lessons 64 to 67.
- **Owner decisions of 2026-11-19 (all recorded under `docs/decisions/`):** a one-time waiver of step 5 for six
  batches, marked on 23 rows; the wording "before any Lean proof of it exists"; attribution blocks in frozen files
  and records; release preparation. **For the owner, outside the repository** (the lead gave the exact text in
  the session): GitHub private vulnerability reporting on; a Software Heritage "save code now" request; optional
  listings (Reservoir needs two stars; Mathlib's downstream list; zbMATH Open). Decided by the owner on 2026-11-19:
  no funding and no competing interests (stated in the README and the Zenodo notes); the author's name stays
  "Falk III, Thomas" in the citation metadata.
- **Attribution rule from now on:** a new statement file and a new record are written with their copyright and
  licence lines; the fixed block is only for the files that existed on 2026-11-19 (`CONTRIBUTING.md`, lessons 67).
- **Replay driver:** fixed and tested (`tools/src/bin/replay.rs`); raw output of every step under
  `build/replay/raw/`; the fail-closed rerun of the replay step on 237c5b2 passed
  (`docs/replay/2026-11-19-lean-replay-fail-closed.txt`).
- **Hardware run on IBM Quantum (pre-registration `docs/prereg/2026-11-16-CTQW-chain.md` with Addenda 1 and 2):
  built and reviewed three times, nothing submitted, nothing may be submitted without the owner's word for that
  one instruction.** Files under `experiments/ctqw-chain/hardware/`; the workflow `.github/workflows/ctqw-hardware.yml`
  runs on a push that changes `SUBMIT-TRIGGER` and refuses unless the GitHub environment `ibm-hardware` exists with a
  required reviewer and no administrator bypass, and unless no credential is visible outside that environment.
  Waiting on the owner: create that environment, move the two secrets into it, delete the repository-level
  secrets. Owed by the lead before the first submission: `make stamp` of the commit with the final script and
  Addendum 2. The session's container holds the same credentials in its environment; they are not to be used from
  here.
- **Batch FR (finite ring, open chain; seven statements FR-K, FR-U, FR-S, FR-P, FC-K, FC-U, FC-P):** in the tree
  for its freeze: `OscInt/Statements/FiniteRing.lean`, sanity layer `OscInt/Front/FiniteRingSanity.lean` with planted
  controls (`docs/replay/2026-11-16-FR-sanity-plants.txt`), `Challenge/FiniteRing.lean`, `comparator-FR.json`, prose in
  `docs/statements.md`. **Frozen**: stamp `stamps/20261116T205833Z-0748dde3c341` on the statements commit 0748dde, pinned.
  Blind pre-proof reviews A and B: all seven FAITHFUL, no counterexample, no BLOCKER; three MAJOR against the
  sanity layer, answered by `OscInt/Front/FiniteRingSanity2.lean` and a second plant run
  (`review/2026-11-16-FR-pre-proof-answers.md`, `docs/replay/2026-11-16-FR-sanity-plants-second.txt`). The answers are stamped
  (`stamps/20261116T225756Z-5792039264f0`). **Proved in Lean** (2026-11-16/17): `OscInt.API.ringKernelSolves`, `ringUnique`,
  `ringCosetSum`, `ringFiniteSize`, `chainKernelSolves`, `chainUnique`, `chainFiniteSize`
  (`OscInt/Front/FiniteRingFinal.lean`; route, referee, parts: `docs/proof-FR.md`). Post-proof reviews A, B, C answered
  (`review/2026-11-17-FR-post-proof-answers.md`) and stamped (`stamps/20261117T010311Z-a93c4e1e44f7`). Left: the
  isolated replay (with PA and KL).
- **Batch VC2 (sharp second-derivative van der Corput bound; four statements VC2-S, VC2-A, VC2-N, VC2-K):** in the
  tree for its freeze (`OscInt/Statements/SecondDerivSharp.lean`, sanity layer, plants, challenge,
  `comparator-VC2.json`, prose). **Frozen**: stamp `stamps/20261116T222541Z-5b72549117b1`, pinned. Blind pre-proof reviews A and B are in
  (session log, 2026-11-16 23:14 row): FAITHFUL, no counterexample, three MAJOR against the sanity layer; a second
  sanity layer exists in the lead's scratch (if lost: redo from the findings in the log). Answers `review/2026-11-17-VC2-pre-proof-answers.md`,
  stamped `stamps/20261117T010311Z-a93c4e1e44f7`. Route `docs/proof-VC2.md`, blueprint `Blueprint/SecondDerivSharp.lean` (the definition `Vdc2Side` and five
  propositions) and the lead's assembly `OscInt/Front/SecondDerivSharpAssembly.lean` (VC2-S from the turning point
  and the one-sided bound; VC2-K from VC2-S, VC2-N and the amplitude transfer of S1) are in the tree and compile;
  interface checks `numerics/review/vc2_interface_checks.py`. Route referee: sound
  (`review/2026-11-17-VC2-route-answers.md`). **All four statements are proved in Lean**: six parts
  (`OscInt/Front/SecondDerivSharp{Turn,Head,Tail,Side,Profile,Attained}.lean`), final theorems
  `OscInt/Front/SecondDerivSharpFinal.lean`, consumer example `examples/consumer/ConsumerSecondDerivSharp.lean`,
  integration checks `docs/replay/2026-11-17-VC2-integration-checks.txt`. Post-proof reviews answered
  (`review/2026-11-19-VC2-post-proof-answers.md`: FAITHFUL ×4, SOUND ×4, no failing regime; no BLOCKER, no MAJOR;
  findings against the wording of the records, corrected; stamped `stamps/20261119T124850Z-9ae784e80e32`).
  Machine-checked as stated since the replay of fafd5b8. The constant is classical; the theorem is classical
  for f″ ≥ λ by citation only (originals unread); nothing is claimed as new.
- **Batch HW (the Hadamard walk on the line, explicit t^{−1/3} bound; four statements HW-R, HW-K, HW-D, HW-L):** in
  the tree for its freeze (`OscInt/Statements/HadamardWalk.lean`, sanity layer, plants, challenge,
  `comparator-HW.json`, prose with the route). **Frozen**: stamp `stamps/20261116T225756Z-5792039264f0`, pinned; the same stamp is the stamp of the FR
  review answers. Blind reviews A and B are in (FAITHFUL, no counterexample; two MAJOR against the sanity layer; a
  second sanity layer, in the tree). Answers `review/2026-11-17-HW-pre-proof-answers.md`, stamped
  `stamps/20261117T010311Z-a93c4e1e44f7`. Route `docs/proof-HW.md` (route referee: sound; `review/2026-11-17-HW-route-answers.md`), blueprint
  `Blueprint/HadamardWalk.lean`, the lead's assembly and the four parts (`OscInt/Front/HadamardWalk{Assembly,KernelRec,Phase,KernelBound,Linear,Final}.lean`)
  are in the tree: **all four statements are proved in Lean** (integration checks `docs/replay/2026-11-17-HW-integration-checks.txt`;
  consumer example `examples/consumer/ConsumerHadamardWalk.lean`). Post-proof reviews answered
  (`review/2026-11-17-HW-post-proof-answers.md`: FAITHFUL ×4, SOUND ×4, no failing regime; no BLOCKER, no MAJOR;
  findings against the records, corrected; stamped `stamps/20261119T124850Z-9ae784e80e32`). Machine-checked as stated since
  the replay of fafd5b8. A gap the reviews found and nobody closed: no machine-read list says which lemmas a
  proved statement depends on, so a change to a sanity lemma does not mark the rows that use it. For the next
  batch (post-proof review of VC2): planted mutations must also change every definition a statement uses, not only
  the statement texts. Known mathematics with explicit constants, not sharp; a route on paper is in the prose.
- **Also done in session 13, each complete on its own:** `docs/design/unlock-map.md` (the map and the plan);
  the quantum-walk protocol `docs/prereg/2026-11-16-CTQW-chain.md` with `experiments/ctqw-chain/` (registered, not run;
  a hardware run needs the owner's approval); the second checker `rust/oscint-cert/` and the differential test;
  `docs/funding/` (the application package for the EuroHPC cut-off of 1 December 2026, 10:00 CET; the owner must
  settle eligibility and copy the portal's form fields); `docs/contract/certificate-v0.md` with the reference checker
  `python/oscint_cert/` (version 0.2.1, 32 tests pass; revision 3 of the contract; third differential run 0 of 1463); the prior-art disclosure of 2026-11-16 in `docs/prior_art.md`.
- **Disk:** before a full replay `tools/replay_preflight.py check` must pass (it replaced the fixed 15 GB floor).
- **Session log:** `docs/progress/2026-11-16-session13-log.md`.

## Session 12 (2026-11-15; historical, superseded by "Resume here")

**State.** 65 pinned statements; all 65 machine-checked as stated. The last two, batch D4U (S4.2U, S4.2O: the D4
limit uniformly over C²-totally bounded amplitude families and over bounded linear offsets), since the isolated
`make verify-all` of 720363d (RESULT PASS, 2026-11-15 15:00:14–18:04:12Z, comparator-D4U accepted by six kernels;
`docs/replay/2026-11-15-session12-D4U-verify-all.txt`; two cut-off attempts in
`docs/replay/2026-11-15-session12-D4U-partial.txt`). Why: a downstream project (two-dimensional
split-step quantum walks) needs the D4 limit along lattice sites whose offset from the moving D4 point stays bounded.

**Batch D4U, in order** (each step with its record):
1. Statements (`docs/statements.md` batch D4U; `OscInt/Statements/D4Uniform.lean`), sanity layer and plants, frozen at
   33c56db, stamp `stamps/20261115T122915Z-33c56db38f65`.
2. Blind pre-proof reviews (A FAITHFUL, B TRUE; one MAJOR against the sanity layer, answered by a family that is not
   finite-dimensional and a second plant run): `review/2026-11-15-D4U-pre-proof-answers.md`; review stamp
   `stamps/20261115T133952Z-9e9c6245f582`.
3. Route `docs/proof-D4U.md` with the compiled assembly before any part (route referee SOUND), parts P-radius and
   P-linear (lead) and P-mod (proof agent), integrated at 07ff140 (audit 1352 of 1352;
   `docs/replay/2026-11-15-D4U-integration-checks.txt`).
4. Post-proof reviews (A FAITHFUL, B SOUND, adversarial C: two MAJOR against the process records, answered):
   `review/2026-11-15-D4U-post-proof-answers.md`; the packet record `review/2026-11-15-D4U-packet-answers.md`.

**Disclosed limits.** A hand proof and Lean drafts of the same shape came from an external packet (OpenAI model,
version not stated) that the lead read and elaborated in scratch before writing the statements; the claim is "no Lean
proof in the repository before the reviews were answered and stamped", not independence of the proof. One planted
control (C⁰ in place of C² in the net) is NOT DETECTED; dropping uniformity is a true weakening that no sanity layer can
detect.

**Next, in order:**
1. Done: v0.6.0 is published (GitHub release 2026-11-15T22:06:53Z, tag on 12093c3, published with
   `tools/publish_release.sh`; batch D4U is part of it, owner decision 2026-11-15). Its Zenodo version DOI is
   `10.5281/zenodo.24263138` (read from the Zenodo API on 2026-11-15: version 0.6.0, concept DOI
   `10.5281/zenodo.24021328`), recorded in `CITATION.cff` and the README. Its post-release pins pull request
   [thomas-falk-research/lean-oscillatory#17](https://github.com/thomas-falk-research/lean-oscillatory/pull/17) is merged
   (2026-11-16T00:07:32Z, 1a71395).
2. OpenTimestamps for both D4U stamps: done since (upgraded copies in `anchors/ots/`).
3. The machine's disk allowance ran out during the replay (lessons 50-style cut-off): check `df` before a replay and
   keep at least 15 GB free. (Since replaced: `tools/replay_preflight.py check` must pass, lessons rule 7.)

## Session 11 (2026-11-14; historical, superseded by "Resume here")

**State.** 63 pinned statements; all 63 are machine-checked as stated (`docs/STATUS.md`). The last four, batch LS (the
free lattice Schrödinger group on ℓ²(ℤ^d)), were **proved in Lean** on 2026-11-14, **post-proof reviewed** (A FAITHFUL,
B SOUND, adversarial three MAJOR answered, `review/2026-11-14-LS-post-proof-answers.md`) and **replayed** after the
post-review Lean changes (isolated `make verify-all` on 35dc5c0, RESULT PASS, comparator-LS accepted by six kernels,
`docs/replay/2026-11-14-session11-LS-final-verify-all.txt`; the earlier replay of 1bc377b is kept). The proofs
were drafted by an external reviewer with an AI tool (R4 packet) and made to elaborate by the lead's proof agents with
32 mechanical changes (`review/2026-11-14-external-R4-answers.md`).

**Release v0.5.0 is published** (GitHub release 2026-11-13T19:02:37Z, tag on 2cf118d). Its pins pull request
[thomas-falk-research/lean-oscillatory#14](https://github.com/thomas-falk-research/lean-oscillatory/pull/14) is merged
(cb2f648). Its Zenodo version DOI is `10.5281/zenodo.24205167` (read from the Zenodo API on 2026-11-14, recorded
in `CITATION.cff` and the README in the v0.6.0 preparation).

**Release v0.6.0** (published by the owner on 2026-11-15; at the time of this section it was prepared:
`docs/release-notes/v0.6.0.md`; owner decision 2026-11-14: one pull
request with the release content and the pipeline fixes of the session-11 release audit). The owner publishes, with
the steps in those notes; publishing now goes through `tools/publish_release.sh`.

**Next, in order:**
1. **Finish batch LS:**
   1. Done: the isolated `make verify-all` on 1bc377b passed (`docs/replay/2026-11-14-session11-LS-verify-all.txt`).
      Two earlier attempts were cut off by container reclaims and are recorded as partial (lessons 50).
   2. Done: post-proof reviews A, B and adversarial, answered (`review/2026-11-14-LS-post-proof-answers.md`).
   3. Done: the isolated `make verify-all` on 35dc5c0, which contains the post-review Lean changes, passed
      (`docs/replay/2026-11-14-session11-LS-final-verify-all.txt`).
   4. Done: the records (STATUS rows "machine-checked as stated (replay of 35dc5c0)", CHANGELOG, README and the
      pages that track status).
   5. Prepared: the minor release v0.6.0 that sets `proved_by` (owner publishes; steps in
      `docs/release-notes/v0.6.0.md`, "Publishing").
2. CENSUS held-out pool (ROADMAP I1), then its implementations.
3. LeanCert experiment (I2).
4. I3: global assembly with A3 points; then I3a and I3b.
5. Optional, a separate change: the six style warnings of `OscInt/Cusp/Implicit4.lean` (lines 131, 227, 229). A proof
   change, so it needs a build, an axiom audit and a replay record.

**Owner item (new, batch LS post-proof review, `review/2026-11-14-LS-post-proof-answers.md` item 7):** the ten LS
proof files, drafted by the external reviewer, carry the project's copyright and licence header (as the A3 files do);
no licence grant from the external reviewer is recorded.

**Candidates waiting for the owner (ROADMAP "Candidates"):**
- the discrete Klein–Gordon kernel bound (R2);
- the two-port memory consumer and the imaging block consumer (the application-chains dossier);
- QWZ at the critical mass.

**Process, learned the hard way this session:**
- **Lessons 49.** No Lean, `lake`, `make` or Lean-running referee while `make verify-all` runs. Launch referees
  before it starts or after it ends.
- **Run the replay detached and keep the session busy (lessons 50).** A full replay takes about 3 h. Start it with
  `setsid nohup` and a process watcher (as in the A3 record's header). A harness background task is killed after
  2 hours, but an idle cloud session's container is reclaimed within minutes, killing detached processes too: keep a
  background task waiting on the replay log and re-arm it at the two-hour limit.
- **Count from the session record, not from memory.** The "six probes" error (lessons 49) came from counting from
  memory.

## Session 11, continued (2026-11-14): external R4 packet; batch LS proved in Lean and replayed
- **R4 packet** (answers `review/2026-11-14-external-R4-answers.md`): W1 proof drafts for batch LS, and W2 explicit
  constants.
- **W1.**
  - **As shipped, none of the ten Lean files compiled.**
  - **Repair:** two proof agents made them elaborate with 32 mechanical changes. There was no change of route,
    statement or lemma.
  - **The lead verified it in a fresh build:**
    - the frozen types are exact;
    - the axioms are within the allowlist;
    - per-module `leanchecker` passes on all ten modules, with negative controls.
  - **Integrated:**
    - `OscInt/Front/LatticeGroup*.lean`;
    - `OscInt.API.latticeSchrodinger{Exists,Kernel,Dispersive,Decay}`;
    - `proved_by` set;
    - STATUS rows first at "machine-checked by build, axiom audit and per-module leanchecker"; now as in the state
      above.
- **W2.** TRUE as hand mathematics; two referees found no BLOCKER or MAJOR. The useful pieces are:
  - the sharp quadratic bound (Q);
  - the sharper local L6 and L1.

  They are recorded as a ROADMAP candidate. The general one-phase constant (G) is correct but useless at realistic
  parameters.
- **Repository fixes.**
  - `docs/constants.md`: the `λ` binder in the §4.2 Lean sketch did not parse, and the packet copied it; the core
    constant's line citation was wrong.
  - `main` merged into this branch; it was at cb2f648, with PR #14 merged.
- **Checks:**
  - `numerics/results-r4-packet-checks-2026-11-14.txt`, 8/8;
  - the packet's programs, run sandboxed, reproduce their expected outputs.
- **W2 sanity follow-up:** the reviewer's analytic Lean sanity layer for the W2 candidates compiles after 24 mechanical
  repairs. It has eight one-premise sanity theorems, and the lead checked it (answers file, addendum). It stays outside
  the tree, because W2 is not frozen.
- **Compile harness for scratch builds of new modules.** Mirror `.lake/build/lib/lean/OscInt` into a scratch library
  placed FIRST on `LEAN_PATH`, and pass `--root=<scratch src>` (Lean 4.35 requires both).

## Session 11 (2026-11-13): external R3 packet answered; nothing frozen, nothing proved
- **R3 packet** (three archives and a decision brief, same external reviewer). It triages six targets and selects T5,
  an evidence profile, and T8, a Fourier error package. Answers: `review/2026-11-13-external-R3-answers.md`.
  - **Mathematics:** TRUE as hand mathematics and classical. No novelty; the packet claims none.
  - **Already here:** T8's signed −π-grid alias identity and its parity trap were recorded on 2026-11-10 (dossier C6).
  - **T5:** no new guarantee for OscInt, and three MAJOR design defects.
  - **The draft Lean:** does not parse as shipped; it elaborates after three repairs.
  - **Lead's checks:** 26/26 (`numerics/results-r3-packet-checks-2026-11-13.txt`).
  - **Referees:** four fresh-context referees found no BLOCKER.
- **Fixed in this repository:** `docs/calibration.md` rounded Clopper–Pearson bounds in the unsafe direction (table
  corrected, dated note); the `review/README.md` index was brought up to date. ROADMAP I7 gains a pointer; its gates are
  unchanged.
- **Disclosed deviation (lessons 16):** the lead's check script was untracked in the tree for about two minutes while
  referees ran. All four referees said they did not see it, with the evidence in the answers file.
- **Container:** the pinned toolchain was installed from `toolchain.sha256` and the Mathlib cache fetched in about
  four minutes.
- **Remote state at session start differs from "Start here" (lessons 31).** v0.5.0 is published: GitHub release
  2026-11-13T19:02:37Z, tag on 2cf118d, `release-candidate` and `post-release` green. The pins pull request
  ([thomas-falk-research/lean-oscillatory#14](https://github.com/thomas-falk-research/lean-oscillatory/pull/14),
  branch `release/v0.5.0-pins`) has red `ci`, for two reasons. Both workflows are fixed on this branch at 43a13fb
  (owner request); PR #14 itself still needs `docs/downstream.md:12` moved to v0.5.0 on its own branch.
  - `quick` fails `docs-check pins`: `docs/downstream.md:12` still pins v0.4.0. The pins step of
    `.github/workflows/post-release.yml` (lines 115–116) runs `sed` over three named files. `tools/check_docs.py` checks
    every `rev = "vX.Y.Z"` in `README.md` and `docs/*.md`, so every release's pins pull request will fail until the
    two lists agree.
  - `consumer` is cancelled at its 60-minute limit (`.github/workflows/ci.yml:75`) on slow runners, also on `main` run
    158. Every finished step passed. The green PR #13 run took 48 minutes (checker 19, controls 24); the failing runs
    spent 26–28 minutes in the checker alone.
- **Also in this session:** the reviewer's reply to the R3 answers (an addendum in the answers file). It withdraws its
  T5-first and freeze-T8 recommendations. Its application survey (gravitational-wave lensing and others) is assessed
  there; there is no ROADMAP change.
- **Next steps:** unchanged ("Start here" above). Before or with merging this branch, fix PR #14 as above.

## Session 10, continued (2026-11-12/13): batch A3 machine-checked as stated; batch LS stated, reviewed and routed; external packets

**State at this commit.**
- **Batch A3 (S1.k, S5.1, S5.1′) is proved in Lean.**
  - It came from an external packet drafted with an OpenAI model and was integrated at 93a8a8d with five elaboration
    fixes (`review/2026-11-12-A3-packet-answers.md`).
  - Post-proof reviews: FAITHFUL ×3, parts SOUND. The adversarial review's three MAJORs are answered
    (`review/2026-11-12-A3-post-proof-answers.md`).
  - **Machine-checked as stated:** the isolated replay of 1f7d041
    (`docs/replay/2026-11-13-session10-A3-verify-all.txt`) accepted comparator-A3 with six kernels; verify-all is
    INCOMPLETE only because comparator-LS has no solution yet.
  - The replay takes about 2 h 50 min. Run it detached (`setsid nohup`): a first attempt, run as a harness background
    task, was killed by the two-hour limit on background tasks.
- **Batch LS (the free lattice Schrödinger group on ℤ^d: LS-E, LS-K, LS-D, LS-D′).**
  - Frozen (stamp `20261112T215742Z-d18e0780abdb`) and blind-reviewed (answers
    `review/2026-11-12-LS-pre-proof-answers.md`).
  - Route `docs/proof-LS.md`: nine parts in `Blueprint/LatticeGroup.lean`, compiled assembly
    `OscInt/Front/LatticeGroupAssembly.lean`, refereed with no BLOCKER.
  - Read the section "Revision after the route referee" before proving: P-conv must use the exponential series over ℂ.
  - Next: prove the nine parts (drafts and probes are not in the tree), then the final file (LatticeGroupFinal, named in the route), a
    replay and the post-proof reviews.
- **External packets answered, all in the lead's words (lessons 46):**
  - R2 Klein–Gordon kernel (`review/2026-11-12-R2-KG-answers.md`);
  - lattice NLS (`review/2026-11-12-DNLS-packet-answers.md`);
  - the A3 Lean packet (above);
  - the application-chains dossier (`review/2026-11-13-application-chains-answers.md`). It is TRUE as hand mathematics
    and classical or known in part, with two consumer candidates in the ROADMAP. It found four errors in
    `docs/applications.md` (fixed) and the lessons-28 problem below.
- **Replay isolation.** The replay of e814510 was not isolated: the LS route referee ran Lean during it (lessons 49).
  A container restart then cut it off. It is kept, labelled, at `docs/replay/2026-11-12-session10-e814510-partial.txt`;
  it is not an acceptance record.
- **Consumer** `examples/consumer/ConsumerWhistler.lean` (S1.3 at the whistler inflection; upper bound only).
- **Lessons:** 49.

## Session 10, continued (2026-11-12): batch HC proved end to end; plasma consumers; DNLS scoped
- **Owner request 2026-11-12:** bets 1 and 3, then scope bet 2.
- **Batch HC (bet 1): TdF and TdE′, machine-checked as stated.**
  - TdF: the d-dimensional hypercubic kernel K_d(t, x) = ∫_{[−π,π]^d} e^{i(t Σ cos k_j + x·k)} dk factorises into 1D
    kernels. TdE′: |K_d(t, x)| ≤ (8(1 + √7)/3)^d t^{−d/3} for every d, t > 0 and x ∈ ℤ^d.
  - Records:
    - statements: `OscInt/Statements/Hypercubic.lean`, stamp `20261112T120616Z-c56beb57ff8c`;
    - pre-proof reviews: FAITHFUL and TRUE ×2, review stamp `20261112T123958Z-8e4f8c5cbcaf`;
    - route: `docs/proof-HC.md`, refereed (no BLOCKER or MAJOR);
    - part and assembly: `OscInt/Front/Hypercubic{Fubini,Assembly,Final}.lean` (Mathlib's finite-product Fubini);
    - replay: `docs/replay/2026-11-12-session10-HC-verify-all.txt` on 5a5f714. Every step passes; the comparator is INCOMPLETE only because comparator-A3 has no
      solution yet;
    - post-proof reviews: FAITHFUL ×2. The adversarial review's two MAJORs (the DNLS scoping condition; evidence for the
      referee windows) are answered in `review/2026-11-12-HC-post-proof-answers.md`.
  - Prior art: the rate and the factorisation are anticipated (Stefanov–Kevrekidis 2005); the constant is new only
    through T0E′ (`docs/prior_art.md`).
- **Plasma consumers (bet 3):** `examples/consumer/ConsumerColdPlasma.lean` (cold-plasma transverse waves, τ^{−1} via
  GD-N) and `examples/consumer/ConsumerPhaseMixing.lean` (phase mixing of free streaming, via FE-S2.1). Linear,
  idealised models; the physics reductions are paper steps.
- **DNLS scoping (bet 2):** `docs/design/dnls-scoping.md`, corrected after the adversarial review: decay of small
  solutions whenever (d/3)(2p − 1) > 1, in every dimension. Next step is a route document for ℓ² well-posedness and the
  kernel-to-group identification, with every Mathlib name checked (the go/no-go).
- **External R2 packet (discrete Klein–Gordon kernel):** TRUE by the lead's checks and a fresh-context referee, not
  machine-checked; a ROADMAP candidate awaiting the owner (`review/2026-11-12-R2-KG-answers.md`). If promoted, the LE2
  scalar layer generalises mechanically; the new Lean work is the KG level-set geometry, the pieces and m → 0.
- **Lessons:** 48 (provenance facts are captured when they happen).
- **No CI ran:** the branch has no pull request; the local replays are the evidence.

## Session 10 (2026-11-10/11): batch LE2 proved end to end; external follow-up answered
- **External follow-up (2026-11-10), four packets from the same reviewer**, answered in
  `review/2026-11-10-external-followup-answers.md`, the lead's words only (lessons 46).
  - Packets: a cube-root cosine bound (Result 1); QWZ at the critical mass m = 2 (Result 2 and an audit with a further
    t^{−4/3} theorem); a photonic application study; a plasma application study.
  - All four are correct.
  - The QWZ results and the plasma study were checked by fresh-context checkers with their own code. The QWZ results
    stay candidate evidence (owner decision); see ROADMAP "Candidates".
  - Lead's checks: `numerics/review/followup_checks.py` (43/43 exact).
- **Batch LE2 (owner decision 2026-11-10): T0E′ and T6E′, machine-checked as stated.**
  - Statements: `|I(t, ξ)| ≤ 8(1 + √7)/3 · t^{−1/3}` for t > 0 and real ξ, and the 2D form with the constant squared.
    They are useful from t ≈ 3.70, against 518 and 1321 for T0E and T6E.
  - Records:
    - statements: `OscInt/Statements/LatticeCubeRoot.lean`, stamp `20261110T234417Z-0532b1cf8880`;
    - pre-proof reviews: FAITHFUL and TRUE ×2, review stamp `20261111T005634Z-bf8af89bc235`;
    - route: `docs/proof-LE2.md`. The route referee's one MAJOR (an unjustified monotonicity step) is fixed by a split
      at v = 1/8;
    - parts: `OscInt/Front/LatticeCubeRoot*.lean`, by proof agents after the route review;
    - replay: `docs/replay/2026-11-11-session10-LE2-verify-all.txt` on 68aec60. Every step passes; the comparator is
      INCOMPLETE only because comparator-A3 has no solution yet;
    - post-proof reviews: FAITHFUL ×2. The adversarial review's three MAJORs were documentation, answered in
      `review/2026-11-11-LE2-post-proof-answers.md`.
  - The constant is within a factor 1.9706 of the best: rigorous by hand. The Lean bite proves the best constant
    exceeds C*/2.
  - AI-use disclosure: `docs/prior_art.md`.
- **Consumer** `examples/consumer/ConsumerPhotonLattice.lean`: single-photon probabilities on a cosine-band lattice,
  nontrivial from 2κt ≥ 519 with T0E and from 2κt ≥ 4 with T0E′.
- **Lessons:** 47 (sanity data in the non-trivial regime of an explicit bound). The adversarial review also found two
  commits made while referees read the tree (lessons 16): disclosed, not repeated.
- **No CI ran:** the branch has no pull request. The local replay is the evidence. The owner opens a pull request when
  wanted.
- **Owner items open (new):** whether the packet SHA-256 prefixes in the follow-up answers stay (they identify unpublished
  packets). Earlier owner items are unchanged.
- **Next, in order:**
  1. As before: `docs/proof-A3.md` parts and replay (A3 route reviewed at b719ba4).
  2. CENSUS held-out pool.
  3. LeanCert (I2).
  4. I3a, I3b.
  5. Optional: a cold-plasma GD-N consumer (`review/2026-11-10-external-followup-answers.md`; mind the max-norm hazard).

## Session 9 (2026-11-10): external reviews checked; a hand proof of S5.1′; nothing proved in Lean, nothing frozen
- **Privacy rule (owner, 2026-11-10; lessons 46).** No chat transcripts, prompts (the owner's, reviewers' or
  referees'), or verbatim AI-conversation text in the repository or its history. External reviews are recorded only as
  the lead's answers, in the lead's own words, with independent checks.
- **External reviews (2026-11-10), several rounds from one external reviewer.** Answers: `review/2026-11-10-external-dossier-answers.md`,
  `…-external-audit-answers.md`, `…-external-results-answers.md`. Checks, all passing: `numerics/review/dossier_checks.py`
  (27/27), `audit_checks.py` (4/4), `cusp_proof_checks.py` (7/7).
- **A complete hand proof of frozen S5.1′ (hence S5.1)**, with C² amplitudes, uniform in the linear term. It was
  checked by the lead and by a fresh-context referee (no FATAL or MAJOR finding), and is re-derived in the lead's words
  in `review/2026-11-10-external-results-answers.md`.
  - Route: the exact dephased transverse integral (already proved, L6 core, j = 2, 3) plus a fourth-order van der
    Corput estimate derived from S1.3. **I3a is not needed for S5.1′.**
  - Next for A3: `docs/proof-A3.md` along that route, with parts P-V4, P-core4, P-jet4 (a C⁴ implicit curve on a
    neighbourhood), P-far and assembly; then the route referee. Nothing is proved until replayed.
- **Owner decisions (2026-11-10):**
  - ROADMAP I3a and I3b: the dimension-generic track. I3b states its hypothesis intrinsically (corank 2, nondegenerate
    cubic on the Hessian's kernel), with a counterexample phase as a bite datum. I3a must fix its input derivative
    budget, with a C²-only counterexample as a bite datum.
  - CENSUS (draft): control K-QWZm (the QWZ family at four masses), and a sealed held-out set H selected by the lead
    with three mitigations (sealed pool, drand-seeded draw, owner custody).
- **CENSUS spec-fidelity referee (2026-11-10):** one BLOCKER (B's NS-ADJACENT label), nine MAJOR, all repaired before
  freezing; answers `review/2026-11-10-CENSUS-spec-answers.md`, changes in spec §8. Main changes: the normalised cusp
  invariant `ĝ4 = g4/|v|⁴`; a new type X (zero cubic); one-dimensional components with special points; the
  machine-readable corpus `numerics/census/corpus.json`; B's label order and budget-exhaustion rule; the held-out
  inclusion rule and draw encoding. Exact checks 39/39 (`numerics/results-census-spec-2026-11-10.txt`). A new exact
  fact: QWZ m = 1 (M07) has lines of A≥4 points, so it is not GD-covered (check M07-LINES). A second fresh referee
  checked the repairs (no BLOCKER; four MAJOR on the wiring around them, repaired: special points cross-checked, B's
  undecidable fields `null`, components counted under F-NI alone, a mechanical held-out inclusion rule). The spec is
  **FROZEN** (commit in `docs/prereg/LEDGER.md`); the registration is still DRAFT.
  - ROADMAP I7: the Fourier-grid certificate, outside the core, with a stop rule.
  - ROADMAP "Candidates (not commitments)": four promotion gates.
  - ROADMAP "Standing: repository hygiene": first pass done.
- **Disclosure fixes:** `docs/prior_art.md` marks S1.k ANTICIPATED (Roos–Praveen `…_order_ge_two`, Mathlib PR #39406,
  open); ROADMAP I3's Ikromov–Müller wording is weakened.
- **Owner decisions later the same day:**
  - A3 formalisation comes before I3a (ROADMAP I3).
  - The S5.1′ route carries an AI-use disclosure naming the tool (OpenAI ChatGPT 6), in `docs/prior_art.md`. This
    follows publishing practice (COPE, ICMJE): disclosure, not authorship or credit.
  - The lead selects the CENSUS held-out set, with mitigations (spec §3): a sealed pool of at least 12, a draw seeded
    by drand, and owner custody of the salt, pool and H. To do before any implementation is commissioned.
- **Owner items open:**
  - the earlier records of prompts and AI reviews on `main` (`review/prompts/`, verbatim referee reports, query logs),
    which the privacy rule now covers. Removing them from `main`'s history would invalidate every stamp. Owner to decide.
- `main` CI on 58a86d0: `ci` and `verify` both success.
- Next, in order:
  1. `docs/proof-A3.md` along the S5.1′ route, the route referee, then the parts and the replay.
  2. CENSUS: `numerics/census/validate_pool.py`, then the held-out pool (spec §3 rule) sealed with the owner, then
     implementations A and B and their development runs, then the pre-registration referee and registration.
  3. The LeanCert experiment (I2).
  4. I3a, then I3b.

## Session 8 (2026-11-09): what changed, and where to start
- **v0.4.0 reconciled** (ROADMAP I0): pins PR #9 and DOI PR #10 merged; Zenodo 10.5281/zenodo.24088811 in
  `CITATION.cff`, README, CHANGELOG. #10's last `verify` run had all 17 jobs green but no `verdict` job (GitHub-side;
  re-run refused); the owner merged on the 17 jobs (recorded in ROADMAP I0).
- **Industry programme** (owner direction: a library for the whole industry, not one consumer): ROADMAP section
  "Industry programme" (I0–I6); input class decided (`docs/decisions/2026-11-09-input-language.md`).
- **CENSUS** (ROADMAP I1): specification `docs/prereg/2026-11-09-CENSUS-spec.md` and registration
  `docs/prereg/2026-11-09-CENSUS-prereg.md`, both DRAFT (spec-fidelity referee not yet run; no implementation exists;
  nothing run). Exact spec checks `numerics/census/spec_checks.py`, 35/35 (`numerics/results-census-spec-2026-11-09.txt`).
  Prior art (logged sweep `review/2026-11-09-CENSUS-prior-art-sweep.md`; its brief is not recorded, owner decision):
  per-model classifications exist for discrete Klein–Gordon, lattice wave, triangular lattice, King's graph, graphene
  (`docs/prior_art.md`, "Singularities of lattice dispersion relations"); they all point to the A3 bound.
- **Batch A3, statement-first phase complete; nothing proved.** S1.k (k-th derivative van der Corput, constant
  5·2^{k−1} − 2), S5.1 (stable cusp, t^{−3/4} uniform in the linear term), S5.1′ (any A3 point): `OscInt/Statements/Cusp.lean`,
  stamp `stamps/20261109T201548Z-fcb46d9a6239` (pinned; `make commit` 55/55), sanity `OscInt/Front/CuspSanity.lean`,
  plants `docs/replay/2026-11-09-A3-sanity-plants.txt` (run after the stamp: deviation recorded), pre-proof reviews
  FAITHFUL and TRUE ×2 (`review/2026-11-09-A3-pre-proof-{A,B}.md`, answers, reviews stamped
  `stamps/20261109T214121Z-47c1360ccd6f`). STATUS rows: "stated and reviewed, not proved".
- **Corrections made public:** Landau's constant 0.7857 (not 0.7858; `docs/prior_art.md`); the arccos family's
  quantum-walk/photonic attribution was unverified (`docs/applications.md`).
- **Next, in order:** (1) `docs/proof-A3.md` route document + route referee before any proof: S1.k by induction from the
  existing S1 parts (both referees outline it); S5.1 by anisotropic rescaling + S3 on annuli + S2.1 (mirrors S4.1′), or
  the cheaper route both referees name (1D stationary phase in the transverse variable with parameters, then S1.k at
  k = 4), which also proves S5.1′; the missing tool is that parametrised 1D stationary-phase lemma. (2) CENSUS
  spec-fidelity referee (prompt drafted in the session scratchpad, not committed), then implementations A and B.
  (3) LeanCert experiment (ROADMAP I2), its own pre-registration first. (4) Global assembly with A3 points: a pointwise
  classification plus compactness, not a finite set (non-stable A3 points form curves; both A3 referees).
- **Owner items open:** whether referee prompts are recorded (CONTRIBUTING step 5 says yes; the owner chose not to record
  the CENSUS sweep brief); human or other-family statement review (all reviews so far are same-family AI).
- **Container notes:** the session container had no Lean: install from `toolchain.sha256` as
  `.github/actions/setup-lean/action.yml` does (it needs `zstd`; `apt-get install zstd bubblewrap`), then
  `lake exe cache get`. `make quick` takes ~13 min warm; `make stamp` ~13 min; all five timestamp endpoints were
  reachable through the proxy.

## What existed at the end of session 7 (2026-11-08/09; historical)
Since then batch A3 added three pinned statements (S1.k, S5.1, S5.1′), stated and reviewed and at that time not
proved (they were proved on 2026-11-13; today all 86 pinned statements are proved, `docs/STATUS.md`). Branch names, commits and counts below are as of session 7.
- Lean v4.35.0, Mathlib `56a0058`. **52 pinned statements, all proved**, each with a row in `docs/STATUS.md`: S1–S4,
  front-end batches 1–3, batch GD (eight; session 6) and, new this session, **batch VT** (four: GD-C-V, GD-V, GD-F-V,
  GD-N-V, the global decay estimates for amplitudes in any complex Banach space `E : Type`, one constant for every E;
  replay `docs/replay/2026-11-09-session7-VT-verify-all.txt`, d261c19, PASS 9/9) and **batch LE** (three):
  - T0E `latticeKernel1Explicit`: |∫_{−π}^{π} e^{i(t cos k + ξk)} dk| ≤ 24·2^{1/4} t^{−1/2} + 36·2^{1/6} t^{−1/3} (t > 0, ξ real);
  - T6F `latticeKernelFactor`: the 2D kernel of T6 is the product of two 1D kernels;
  - T6E `latticeLaplacianExplicit`: |K(t, x)| ≤ (A+B)² t^{−2/3} ≈ 4754 t^{−2/3} for t ≥ 1.
  These constants are explicit but weak: they beat the trivial bounds only for t > 518 (1D) and t > 1321 (2D).
- Replay record: `docs/replay/2026-11-08-session7-LE-verify-all.txt` (a1d2a64, PASS 9/9, 127 min, alone on the machine).
  Reviews: pre-proof FAITHFUL and TRUE ×2, route referee, post-proof FAITHFUL ×2, adversarial no BLOCKER/MAJOR
  (`review/2026-11-08-LE-*`).
- Disclosure: T6 and T6L are classical (the kernel factorises into 1D Bessel kernels), `docs/prior_art.md`.
- Entry point `import OscInt.API` (104 names). Consumer examples compiled by `make quick` now include
  `examples/consumer/ConsumerLatticeExplicit.lean`.
- Tools: `stamp verify-every` verifies every stamp directory and rejects symlinks, stray entries, defective manifests
  (header, full commit that is an ancestor of HEAD, hashed set = `git ls-tree` of the commit) and truncated `.ots`
  files; it writes nothing into `stamps/`. CI pip installs are hash-locked (`tools/requirements-ci*.txt`).
- GD-N has a sanity datum smooth only on U (`OscInt/Front/GlobalNondegLocalSanity.lean`, follow-up b2).
- Branch `claude/stoic-allen-lxasbf`, pushed; no pull request (the owner opens one when wanted). `main` = 96f55a2 with
  CI green (`ci` and `verify` both success).

## Owner decisions (stop and ask)
1. **CONTRIBUTING step 5: decided 2026-11-09, option (iii).** One-time waivers for API3's test-layer MAJOR and LE's
   documentation-only MAJOR (recorded in the 13 STATUS rows and the answers files); step 2 amended (conditional sanity
   theorems with planted copies before the stamp); step 5 gains a clause for documentation-only MAJORs.
2. **Releases.** v0.4.0, v0.5.0 and v0.6.0 are published; the next release is the owner's decision. (As written
   at the time: v0.5.0 is prepared in this branch (versions, CHANGELOG section, notes with
   pins; `tools/release_preflight.sh 0.5.0` passes). After the merge: Actions → `release-candidate` on `main`, then the
   commands it prints (`docs/release-notes/v0.5.0.md`, "Publishing").)
3. AI-authorship wording (adversarial finding f1 of session 6), branch protection, P5 tactic policy, discoverability.
4. Human expert review: deferred by the owner under `docs/policy.md` (wording rule, calibration plan, triggers).

## Session-7 order (owner, `docs/ROADMAP.md`) and where it stands
0. Session-6 follow-ups a1, f4, f5, b2: **done**.
1. Batch LE: **done** (above).
2. **Batch VV**: the vector-valued transfer is **done** (batch VT). The owner's acceptance test (a non-separable two-band
   model compiled end to end) is **not met**: the candidate QWZ m = 3 failed its pre-registered decay check (t^{−2/3}
   observed) and has four exact cusp points, which the grid classifier missed (erratum `docs/design/vector-amplitudes.md`
   §6, lessons 43). QWZ m = 1, 0.5 and the triangular lattice also have cusps. Next: a model search with symmetry-line
   checks and a sub-grid cusp control (option A), a model whose classification can be done in closed form (option B), or
   Strichartz first (option C): plans and recommendation in `docs/design/vector-amplitudes.md` §7; owner's choice.
3. Strichartz (non-endpoint), then 4. the family D4 bound: not started.

## Process notes for the next lead
- `make quick` before every push (lessons 35, 37). The final `make verify-all` takes about 2 h 50 min on a 4-core machine
  (2026-11-13), longer than the session tool's 2-hour background limit: start it detached (`nohup setsid …`) and wait on its log;
  log `date -u` at start and end (adversarial n9).
- Do not write proofs while a referee reads the tree (lessons 16, 42).
- Follow-ups recorded, not done: pin paths not validated in `stamp` (n5); actionlint and shellcheck not hash-pinned
  (n7); `latticeKernel1` is not covered by planted controls (n3).
