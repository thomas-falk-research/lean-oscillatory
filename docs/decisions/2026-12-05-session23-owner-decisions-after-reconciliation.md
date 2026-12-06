<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Owner decisions of 2026-12-05 (session 23), after the reconciliation report

Recorded by the lead, in the lead's words (rule 19, lesson 46), from the owner's message received after the lead's
report of the four reconciliation work packages. The first clock reading after it arrived was 2026-12-05T15:57:53Z
(`date -u`). Where this record and the owner's message differ, the message governs; the lead corrects this record by an
appended note. Decisions in force before it: `docs/decisions/2026-12-05-session23-owner-instruction.md` and
`docs/decisions/2026-12-05-session23-reconciliation-authorisation.md`.

## Acknowledged

- The four reconciliation work packages are satisfactory as reported, within their stated evidence and limits.
- POSTMERGE-22 is closed as a process obligation only. PR34-NOOP stays open and undiagnosed. No acceptance,
  activation or release follows from either.

## Decided

1. **USER-SIM is authorised**, in full: development, statement preparation, freeze, review, proof and qualification of
   one new concrete theorem, under every existing repository rule. It is a demonstration commissioned by the owner,
   not a request from an outside researcher.
   - **The problem.**
     - The state space is `ℓ²(ℤ; ℂ)` on the infinite integer lattice, in dimensionless units with `ℏ = 1`.
     - The evolution is `i ψ′(t) = H_phys ψ(t)`, where
       `(H_phys ψ)_n = (1/3) ψ_n + (−1 + i/2) ψ_{n−1} + (−1 − i/2) ψ_{n+1}` and every other coefficient is zero.
     - The datum is `δ_{−2}`, the detector site is `−1`, and the signed time is `+1/5`.
     - No finite volume, periodic boundary or other substitute model is allowed.
   - **The conclusions.** The theorem must give:
     - existence and uniqueness of the solution;
     - explicit rational enclosures of `Re ψ(1/5, −1)`, of `Im ψ(1/5, −1)` and of `|ψ(1/5, −1)|²`, each of full
       width at most `1/1 000 000`;
     - all of this for every solution.
   - **The convention.** The repository's `u′ = i H u` with `H = −H_phys`, and no additional time reversal. The
     coefficient orientation is checked against the pinned operator definition.
   - **The route.**
     - Degree 8 is the initial proposal, not an assumption.
     - Every exact witness, radius and outward rational endpoint is derived and checked independently.
     - The HOP-E and FRG-E route is preferred, with SIM-ENTRY-2 and SIM-ENTRY-8 as the reviewed pattern. RES-M may be
       used for tighter bounds without a new general-purpose evaluator.
   - **The controls.** Discriminating controls for the physical sign, complex conjugation, the diagonal term, source
     and detector, signed time, coefficient orientation, boundary semantics and enclosure rounding.
   - **The process.** The full existing statement and proof process, with no premature Lean proof, unauthorised
     refreeze, relaxed tolerance or change to the trust chain.
   - **Replay pre-registration.** The next replay's pre-registration records the three replay-obligation checks and
     their planted controls, with the actual configuration, manifest and subject binding.
   - **Priority.** It is the immediate scientific priority.
2. **Original R5 intake.**
   - The compact intake suffices for USER-SIM.
   - The exact original recovery stays a separate archival obligation. The two recovery volumes are supplied
     separately; together they rebuild the original R5 archive (SHA-256 18115eb9…f18149), including the nested
     continuity revisions 2 and 3.
   - To do: verify each volume, rebuild the original safely outside the checkout and check its digest, following both
     transport receipts. Inspect the nested continuity archives and their manifests independently.
   - Success of the rebuild alone is not a successful intake.
   - If the volumes are absent, the obligation stays open without delaying USER-SIM.
   - No research archive is modified, and no private material is committed.
3. **ADOPT-T-RUST.** The obligation is kept; `libc` is not authorised yet.
   - The lead prepares a bounded comparison of worker-isolation mechanisms, `libc` included where appropriate. It
     covers platform support, process-tree termination, memory-limit semantics, failure classification, unsafe
     boundaries, dependency and licence implications, and positive and negative controls.
   - Worker management stays separate from the exact checker and its verdict semantics.
   - This is secondary to USER-SIM. Authorising the dependency and implementing it are separate decisions.
4. **Overlapping research obligations** (planning only; no proof batch authorised).
   - FIN-CUT may be the umbrella for finite open-device research, DEVICE included, but only through explicit
     sub-obligations that keep WP-HOP2, exact boundary crossing, open compression, flux and the two-leg comparison.
   - PROP-B's path exclusion stays a separate, traceable obligation until its exact scope and destination are known.
   - The periodic-box part of PROP-B goes to QUOTIENT-REGION, keeping folding, image sums, aliasing and the
     observable enclosure.
   - Open finite domains, infinite domains and periodic quotient models stay distinct.
   - RES-G is not imposed as a prerequisite on a sub-obligation that is otherwise independent merely because it shares
     an umbrella row.
   - Every consolidation records its provenance, dependencies and disposition. Consolidation is not completion.
5. **DOI-080.**
   - The concept DOI is 10.5281/zenodo.24021328, and it must not stand in for the version DOI.
   - DOI-080 stays open until the v0.8.0 version DOI is verified from the authoritative Zenodo record or supplied by
     the owner.
   - The existing release-record rules apply. No release or publication is authorised.
6. **Ledger continuity verifier: option (iii) approved, with staged qualification.**
   - The first version is deterministic, read-only and standard-library only, with standalone self-tests and an
     advisory check of the real chain.
   - It accounts for every adjacent ledger transition, not only the eventual reappearance of an obligation.
   - Historical ledgers stay unchanged. Historical exceptions need explicit dispositions bound to evidence.
   - It detects:
     - duplicate, malformed and ambiguous identifiers;
     - partial-terminal statuses, silent omissions, invalid consolidations and orphaned dependencies;
     - unintended cycles and unsupported terminal transitions.
   - It checks the required acceptance-chain dependencies and their order, not only that the gate rows exist.
   - It distinguishes an evidence reference from what that evidence establishes.
   - It binds each check to its actual subject and does not silently accept unrelated evidence.
   - Every mutation must fail for its intended semantic reason.
   - The historical baseline is append-only; no blanket suppression may hide a new omission.
   - A fresh review and an advisory qualification over a full session come before any proposal of mandatory
     integration. Mandatory enforcement needs a separate decision.
   - This work changes no existing proof or acceptance gate. USER-SIM stays first.
7. **Remaining session-22 obligations.**
   - **PR34-NOOP:** stays open. No diagnosis is claimed from later passing runs, and the enhanced diagnostics stay.
   - **REP-C:**
     - The sequential default stays until qualification shows otherwise.
     - The authorised order REPC-5, REPC-6, REPC-10, REPC-8, REPC-9 and its safeguards are kept.
     - O1 stays authorised for its scoped qualification, not as the new default.
     - O2 is qualified through REPB-Q in a suitable exclusive window. O3 to O5 stay proposals.
     - No replay obligation, kernel run, comparator configuration, subject-binding check or release qualification is
       removed to save time.
   - **PCW:**
     - The first mathematical targets are L1a and L3-real, with an explicit examination of their L0 and L4(b)
       foundations.
     - The three missing tests are completed before they are used as evidence.
     - The dependency and statement plan follows USER-SIM. No statement with missing prerequisites is frozen.
   - **Packaging:** the missing sdist tests, the missing licence files, the version issue and the long-description
     licence issue stay explicit obligations. A coherent remediation proposal is prepared; nothing is published, and
     no new version is chosen early.
   - **R14 and acceptance:**
     - R14-DERIV and ACCEPT-R14 stay not started until the authentic archive is available.
     - ACCEPT-R2's remaining work, ACCEPT-M, ACCEPT-C and HOPE-ACT keep their full dependency chain.
     - No acceptance manifest is approved and nothing is activated.
8. **Order and authority.**
   - First the record of the gate and push of 47603fc; then USER-SIM as the primary scientific slice.
   - Archival recovery and bounded engineering preparation may proceed separately where they do not interfere with
     the exclusive Lean window or replay isolation. Not every open ledger row becomes active work at once.
   - **Pull request.** One session-23 qualification pull request may be opened once the repository's prerequisites
     hold, for hosted CI and verification only. The lead does not merge it; the local push gates, the privacy rules
     and the owner's review apply.
   - One authoritative ledger. The actual chronology, the proof-review order, rule compliance and evidence limits are
     kept.
   - No release, tag, publication, merge by the lead, certificate activation, new trusted dependency or weakening of
     the trust chain is authorised.
