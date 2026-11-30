<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Owner decisions of 2026-11-30 (session 20, second directive)

Recorded by the lead, in the lead's words (lessons 46), from the owner's directive "Session 20 — Owner Decisions and
Continued Implementation Campaign", received at about 11:10Z on 2026-11-30, after the SPLX milestone (branch
`claude/nice-johnson-1vq2nh` at 9562671). The directive keeps the packet's `MASTER-PROMPT.md`, `IMPLEMENTATION.md`,
work packages and adversarial register and every repository rule in force, subject to the decisions below. Where
this record and the directive differ, the directive governs; the lead corrects this record.

## What is decided

1. **Pull request.** A pull request from the session-20 branch to `main` may be opened and kept open. Not authorised:
   merging, publishing, tagging, releasing. CI is to run in full (ordinary CI and the full verification build; a
   draft pull request runs only the first), at stable checkpoints so that repeated pushes do not cancel it, with the
   tested commits, merge-test commits, run identifiers, verdicts and skipped jobs recorded. Green runs on `main` say
   nothing about the branch.
2. **Acceptance provenance: option B** of `docs/design/2026-11-29-acceptance-provenance.md`, with the session-20
   refinements: a separate manifest `docs/acceptance/manifest.json`, not under `stamps/`; the stamp layout, frozen
   statements and the stamp scanner unchanged. A **scoped partial manifest** is approved if its scope is explicit,
   every included entry meets the whole adopted evidence policy, a missing entry is never represented as accepted,
   unproved, rejected or waived, nothing historical is fabricated, backdated or rewritten, the registry and manifest
   bytes are pinned independently, and the accepted subject is an exact immutable Git commit. Historical acceptance,
   verification of the current build, consumer pinning and owner activation stay four separate concepts. First
   entries: FRG and PRP (HOP-E above all); then SPLX and others as their evidence mappings meet the policy; backfill
   progressively. The PRP candidate manifest of 2026-11-30 (115-statement registry) is not copied forward or repinned.
   Whether the replay of 9668d7d can be the common replay baseline of FRG, PRP and SPLX is to be evaluated, with
   every input independently validated; manifests are generated against a pre-manifest audited subject, with no
   circular subject hash.
3. **Assurance of the acceptance producer** (`tools/acceptance.py`) before any acceptance-based positive verdict: a
   fresh adversarial review, and the requirements listed in the directive (watcher evidence itself, exact
   inventories, the replay's recorded exit, the replay-input allowlist audited against real dependencies, the
   `readmeFile` caveat, narrow handling of post-replay anchors, identity and provenance of the stamp verifier,
   review dispositions independent of the existence of a file, route-referee answers where policy requires them,
   historical subject versus later candidate enforced in release and activation checks), each with positive
   controls and mutations failing for their intended reason; the existing 124 self-test controls and 22 unit tests
   reproduced and extended; the unstamped answers `review/2026-11-29-hop-entry-repb-review-answers.md` dispositioned
   openly; the disclosed process deviations reviewed for their effect before affected evidence carries new trust;
   the check integrated into local, CI and release-preflight gates after being run locally.
4. **Strict certificate contract 0.3**: the packet's normative supplement `contracts/acceptance-0.3-decision.md` is
   approved, subject to reconciliation with the source and an explicit resolution of version negotiation. The strict
   format is opt-in; 0.1 and 0.2 keep their behaviour, including the `hop-entry` gate; no upgrade, downgrade,
   reinterpretation or fallback may turn an unresolved or invalid certificate into CERTIFIED. A theorem-bearing 0.3
   certificate needs the pinned registry and its accepted statement tuple in an independently pinned valid manifest
   for CERTIFIED. One interpretation and one expected-status fixture matrix are frozen before implementation; Python
   and Rust are implemented independently (neither delegates to the other). Development version 0.5.0 of both
   checkers is authorised; publishing or releasing either is not.
5. **Conditional HOP-E activation** under contract 0.3, only after every condition of the directive has actually
   succeeded (policy implemented and reviewed; HOP-E in a valid scoped manifest; replay, freeze, challenge, review and
   timestamp evidence verified; activation-build equivalence and provenance; both implementations; fixtures,
   adversarial and differential tests; legacy behaviour and gate unchanged; a real end-to-end positive example with
   independently pinned registry and acceptance bytes; negative controls for removed, corrupted or substituted pins
   and tuple; CI and local gates at the identified build). Otherwise the path stays gated with the exact blocker
   recorded.
6. **SPLIT, MOM, RES unblocked** for formalisation: the machine-checked FRG and PRP theorems may be used as Lean
   premises; the acceptance manifest gates new certificate semantics, not Lean work. Identical-result optimisations
   are kept apart from new error bounds and new certificate semantics; the half-depth recurrence is shown equal (not
   close) to independent exact references over the controls the directive lists; new bounds are formally accepted
   before any positive verdict uses them.
7. **CHEB-P/R is the next major proof batch**; the intake record is amended to say so. Gauge-removed values are never
   used as physical amplitudes without restoring the phase; benchmarks against Taylor at equal rigorous error, not
   equal degree. The kind `hop-cheb-modulus` comes after its mathematical acceptance and ACCEPT-C, independently in
   both checkers.
8. **Adoption** continues alongside (ADOPT-M0/M1, applicable WP-ADOPTION parts); the transport wording is corrected in
   the contract itself; worker deadlines and memory limits live outside the core checker; the 22 inputs that 0.4.1
   left UNRESOLVED are studied for sound recovery; the conformance envelope is kept.
9. **The remaining mathematical programme** follows the dependency graph (CONE, LOC-S/TRANS/A5L, finite devices,
   QUOTIENT/REGION, PROFILE2, D4, PDE); the stronger profile rates are research targets, not results.
10. **REP-B** keeps its sequential default until a real-workload memory qualification at several bounded worker counts
    gives an evidence-based recommendation.
11. Momentum with rigour: work already authorised is not put to the owner again; blocked items are recorded with the
    exact blocker and the next independent item proceeds; a ledger covers every remaining stage.
12. **Not authorised:** merge, release, tag, package publication, a stable-v1 declaration, the deferred
    arithmetic/RH work, a new external core dependency, any claim from the absent Report D, any priority or human
    peer-review claim without specialist evidence.

## How the lead applies it

The sequence, dependencies and state of each item are in `docs/progress/2026-11-30-session20-ledger.tsv`; the
amendment of the intake record is section 6 of `review/2026-11-30-session20-packet-answers.md`.
