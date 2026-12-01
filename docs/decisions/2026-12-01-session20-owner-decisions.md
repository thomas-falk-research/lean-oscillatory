<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Owner decisions of 2026-12-01 (session 20): complete v0.8.0, then REP-C

Recorded by the lead, in the lead's words (rule 19, lessons 46), from two owner directives received on 2026-12-01
while the isolated replay of c4e4576 was running (launched 11:07:04Z): the first at about 11:16Z (decisions 1 to 12),
the second, with clarifications, at about 11:29Z (decisions 13 to 16). Where this record and the directives differ,
the directives govern; the lead corrects this record. Earlier decisions of this session are in
`docs/decisions/2026-11-30-session20-owner-decisions.md` and in the session log.

## What is decided

1. **Release v0.8.0, option A.** The running isolated full replay of c4e4576 finishes; it is not interrupted, not
   replaced by partial verification, and the tree is not changed while it runs. No new implementation scope and no
   weakening of the release standard; the extra elapsed time is accepted. CONE's unfrozen Lean files stay out of the
   release tree; their history, registered test, sanity layer, planted controls and continuation records stay at
   01d8042, and the intended development files return after the release through the normal intake and freeze.
2. **The failed replay of 4495da7 stays recorded as RESULT FAIL.** Its passing stages, its export digest and the
   independent CI are diagnostic evidence; they do not make it an acceptance replay.
3. **Completion requires actual success:** exit code, exact result, unchanged HEAD and working tree, complete
   inventory, isolation evidence, the acceptance records; disclosed deviations stay visible and dispositioned. The
   records keep apart: the commit the local acceptance replay ran on; later evidence-only or release-documentation
   commits; the final pull-request head; the commit or merge-test tree PR CI actually checked out; the merged `main`
   commit; the commit release-candidate verifies and the owner tags. A later commit is never described as replayed
   because its Lean sources or export bytes are unchanged; differences and input equivalence are stated exactly. No
   chain of evidence commits that each claim CI on an earlier head: the existing release-record architecture binds
   workflow evidence to its subject (release-candidate on the release commit; its run named in the release body).
   Mergeability, an earlier green run, a skipped workflow or an estimate is never release acceptance. Every
   comparator obligation must be shown to have run and been accepted, with no silent skip. If publication moves to
   another calendar day, the release metadata and policy are reconciled before publication, never backdated, and
   nothing is changed during the active replay. Merge, tag and publication are the owner's.
4. **REP-C (Scalable Verification and Evidence Equivalence)** is authorised for implementation and verification
   after v0.8.0 and its post-release checks, coordinated with REP-A, REP-B and ACCEPT-C. Goal: measurable reductions
   in wall time, computation, resources and repeated work without weakening any mathematical, provenance, isolation or
   acceptance guarantee. The existing design decisions (among them `docs/decisions/2026-11-08-ci-release-review.md`)
   are read first and their trust decisions kept unless the owner changes them.
5. **Proposal 1 approved: one consumer verification instead of two.** The duplicated expensive full check is removed
   only after exact preservation of the positive-control coverage is shown; the positive control is not deleted or
   skipped. One coordinated execution checks statement identities and types, both commitments, the module and
   dependency inventory, the kernel verification, the exit code and the exact PASS verdict, gives the positive control
   its evidence, then runs every negative control. The coverage relation of old and new invocations is verified
   (selected statements, dependency closures, extra imports, generated control modules, flags, working directories,
   build environment). A standalone mode keeps its own full positive control. A receipt consumed from an earlier step
   is bound to the exact checkout, build inputs, invocation and results; a stale, fabricated, incomplete or substituted
   receipt fails. Mutations: missing positive result, PARTIAL, wrong statement, missing commitment, missing kernel
   result, nonzero exit. Every existing negative control keeps its behaviour. The saving is measured on representative
   CI runs (the 54 min duplicate is a target, not a promise).
6. **Proposal 2 approved: sharded CI replay, on the next branch, the release workflow unchanged until qualified.**
   Balanced per-module shards, the six export kernels as separate jobs, export generation and inventory as an
   identified prerequisite, the pinned nanoda-from-source check as a dependent job. Every job consumes the immutable
   subject, verified build artifacts and exact export bytes; the complete expected inventory is defined before
   execution; the aggregate verdict proves every obligation ran and passed and rejects missing, duplicated,
   substituted, skipped, cancelled or incomplete obligations, wrong modules, digests, tool pins or subject commits,
   without relying on a matrix's aggregate status. Raw output and machine-readable receipts are kept; every kernel's
   success predicate and the axiom checks are kept. The sequential route stays as reference and fallback until
   equivalence is shown. Every new CI command runs locally before it is enabled. Artifact transfer, queue time,
   runner variance, runner-minutes, peak memory, disk and critical-path wall time are measured and reported
   separately, including any increase in total resources.
7. **Proposal 3 approved: early stale-build inventory and the new lesson.** `docs/lessons.md` is changed after the
   release through the rule-file procedure. Removing, renaming or moving a module reconciles its build products in the
   same operation. A light read-only preflight reuses or extracts the inventory semantics of
   `tools/src/bin/replay.rs` and distinguishes: before a build (missing outputs allowed), a declared prebuilt
   acceptance environment (complete inventory required), after the build (orphaned and missing outputs both fail). A
   clean, unbuilt checkout is not rejected. The strict post-build check stays. Root-module rules and generated outputs
   are checked; enumeration gaps, filesystem errors and unsafe paths fail closed. No automatic deletion or broad
   cleanup: exact paths are reported, cleanup is narrow and keeps failure evidence. The CONE failure is reproduced in
   scratch; controls cover clean checkouts, incremental builds, removed and renamed modules, orphaned outputs, missing
   outputs, inaccessible paths and symlinks; the overhead is measured and the original failure is shown to be caught
   before expensive work.
8. **Proposal 4 approved for qualification: a bounded, opt-in comparator scheduler**, coordinated with REP-B. The
   default worker count does not change until qualification passes and the owner approves a default. Before any
   concurrent Lean-family job, compliance with the exclusive Lean lock, isolation and review windows is established;
   every worker is a controlled descendant of the coordinated run with its own writable outputs and full resource
   accounting. Worker counts 1, 2, 3 first. Required: identical inventory and inputs, equivalent verdicts, no output
   collisions, no missing or duplicated jobs, reproducible order of recorded results, correct handling of failures,
   crashes, cancellation and timeouts, memory and disk margins, measured wall time and total computation, fault
   injection. The sequential default stays.
9. **Proposal 5 is research only.** The local full acceptance replay is not replaced by CI evidence, for this release
   or later ones, without a separate owner decision; historical comparator results are not reused as an acceptance
   shortcut. Investigation of content-addressed reuse is authorised after the release: a dependency and evidence model
   of every input of each obligation (sources and transitive dependencies; statement, challenge and comparator bytes;
   definitions and build configuration; Lean and Mathlib pins; compiled artifacts and export identities; verifier
   executables and configurations; permitted axioms and policy; environment and resource constraints; historical
   receipts; review and acceptance provenance), prototyped in scratch with invalidation and adversarial mutations,
   keeping build caching, result caching, historical evidence and current acceptance apart, and presented as options
   for a later owner decision.
10. **CI aggregation (verify.yml, comparator exit 3).** A green workflow must not stand for full acceptance when a
    required obligation was skipped. PASS, FAIL, INCOMPLETE and any development-only outcome are distinguished; in
    release mode every expected comparator, module check, kernel and other mandatory obligation must actually succeed,
    compatible with branch development, the release workflow, the acceptance producer and verified receipts.
11. **The research programme continues** alongside: CONE, ACCEPT-C, the fresh review of ACCEPT-R14, conditional HOP-E
    activation, the remaining session-20 stages, ADOPT-M1 and the computational optimisation work; R14's implementation
    and evidence are preserved by permitted scratch or archival means (it stays unaccepted until its fresh review and
    gates pass); the Lattices, Asymptotic Spectra and Certified Propagation bridges enter the dependency graph through
    the normal research-packet intake. Verification work must not consume the whole campaign.
12. **Reporting:** per-commit receipts, timings, benchmark conditions, resource measurements, coverage-equivalence
    matrices, adversarial findings, unresolved risks and continuation instructions; measured costs are kept apart from
    projections; failed qualification experiments are reported. The aim is less duplicated work, never less
    independent evidence, and real scalability rather than faster-looking runs; the assurance standard is kept, and
    raised where a gap turns up. Ordinary implementation decisions covered above need no new approval.
13. **Publication date: 2026-12-02 (UTC), not earlier.** The three release dates (`CITATION.cff` `date-released`,
    `codemeta.json` `datePublished`, the CHANGELOG heading) change together in the evidence commit after the replay;
    a later slip follows the existing date procedure of the release notes. A same-day release is not anticipated.
14. **Release evidence:** the record architecture of the lead's proposal is approved: the notes cite the actual
    replay subject and the exact changes after it, keep the pull-request head apart from GitHub's merge-test commit,
    and rely on release-candidate for the commit finally tagged; c4e4576 is not called the tagged commit unless it
    becomes it. No stamp for ceremony; every mandatory stamp and anchor obligation stays.
15. **Comparator gate:** run 46461649501 (green, two comparators skipped) is kept as a regression case for REP-C. The
    lead's read-only comparator check runs on the final pull-request verification and on the release-candidate
    verification before publication, reconciling identities, configurations and the tested tree (not counts), and
    confirming acceptance output, step and job results, no emitted skip warning, complete logs and the right run
    attempt; anything missing, ambiguous or incomplete is not a pass. The release workflow itself is not changed for
    this release; the check is a supplementary gate and must pass.
16. **Rule 19 and lessons 46 bind the archive of R14 as well.** The original archive (with the brief and the agent's
    verbatim report) stays out of the repository and its history, kept private and durable (an export to the owner).
    After the release a separate repository-safe technical archive is prepared (implementation, patches, tests,
    reproducible outputs, technical provenance, the lead's own paraphrased findings), every file inspected for
    conversational material, prompts, personal data, credentials and private paths, with its own checksums and
    manifest; the two are never substituted for each other or claimed identical. R14 stays unaccepted until its fresh
    review and the other gates pass. The same applies to the supplementary research packets and their master prompts
    at their intake. No new scope enters this release.

## How the lead applies it

- **Release evidence.** The notes' evidence section names the acceptance replay of c4e4576 (RESULT PASS,
  `docs/replay/2026-12-01-session20-c4e4576-verify-all.txt`) and states exactly what changed after it (the commit
  that adds its record, the notes' evidence lines, the release dates and this record: records, documents and dates
  only). The
  CI line no longer promises a record of the pull request's final-head checks inside the tree (that would need a
  further commit, whose own checks would again be unrecorded): CI on the release commit itself is the release-candidate
  run, which runs `verify.yml` and `ci.yml` on that exact commit and which the release body's first line names
  (`tools/publish_release.sh`, `body()`). The pull request's checks, the commit or merge-test tree each run checked out,
  the merged `main` commit and the release-candidate run are recorded in the session log and hand-off after they
  happen, never as a claim inside the commit they test.
- **Comparator obligations.** Because `verify.yml` turns a comparator's exit 3 into a green job with a warning, the
  lead checks every comparator job's log (one job per `comparator*.json` of the tested tree, its checkout, one "Your
  solution is okay!", one "accepted against" line, no emitted SKIPPED warning) with a read-only script, for the final
  pull-request run and for the release-candidate run. On run 46592820593 (4495da7, merge-test commit 5a3a459 of
  4495da7 into ffb623e) it finds 34 of 34 accepted; on the green run 46461649501 (6c74346) it finds the two comparators
  CHEB and SPLIT skipped, which is decision 10's case.
- **R14:** the original archive (88 files with SHA-256 sums: patch, owner script, its test, scripts, outputs, the brief
  and the agent's report) was exported to the owner on 2026-12-01 and is not committed; a repository-safe derivative
  is prepared after the release as decision 16 says.
- **Comparator gate:** the check reconciles each run against the `challenge:` pins and `comparator*.json` files of the
  tree the jobs checked out (read through the GitHub API) and the job logs. It passes run 46592820593 and fails five
  real cases: the green run 46461649501 (CHEB and SPLIT skipped), the failed run 46552605211 (its comparator matrix
  never ran), run 46592820593 checked against a wrong subject and against a wrong workflow file, and the `ci.yml` run
  46592820546 (no comparator job). It also fails 15 single-cause mutations of recorded API responses. The responses
  of run 46461649501 are recorded for REP-C.
- **Order after the release:** post-release checks; then REP-C item 7 (preflight, small, closes the gap that cost the
  4495da7 run) and item 5 (consumer), then items 6, 10, 8, 9, interleaved with CONE's return and freeze and the fresh
  review of R14, under the exclusive Lean lock.
