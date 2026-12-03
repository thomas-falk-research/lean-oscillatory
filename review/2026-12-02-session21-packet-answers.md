<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# The revised session-21 research packet of 2026-12-01: intake, re-run, reconciliation (session 21)

Written by the lead, in the lead's words (rule 19, lessons 46; owner decision 16 of 2026-12-01 applies to this packet).
This record exists before any statement of this session is drafted or frozen (rule 2). It says what the packet
contained, what was run, when, which of its files may enter the repository, and how each of its items relates to the
decisions in force and to work already done. Nothing of the packet is committed: no file, no nested archive, no
brief, no quotation. Labels: VALIDATED means run in this session with the stated command; REDERIVED means the lead
checked the derivation on paper and nothing machine-checked it; NOT CHECKED means read only.

## 1. Provenance

- Delivered by the owner into the session on 2026-12-02 with a supplement that makes it the active external research
  and implementation programme: one archive of 6 065 365 bytes holding a directory `oscint-session21-revised-2026-12-01/`.
- SHA-256 of the archive: `9dc1af8abd89207fe750e9cfea27ae5c6e0e330c3200ebcea5884cdfd7e323b0`, equal to the value the
  owner states (computed 2026-12-02T15:34Z with `sha256sum`). Extracted into the session scratch directory, outside
  the repository. Its manifest `SHA256SUMS` lists 51 files; all 51 verify (`sha256sum -c`, 0 failures). Integrity
  only: it says nothing about authorship or truth.
- The packet states that it was written on 2026-12-01 against `main` at ba6df4c (the merge of pull request 29), before
  v0.8.0 was published, and that it made no remote write. It replaces an earlier session-21 packet, which it keeps
  byte for byte as a nested archive.
- Nested material, all extracted in scratch by an inventory agent that executed nothing (27 directories at all
  nesting levels, 1 760 nested files, 310 distinct contents): the earlier session-21 packet; the session-20 packet
  (the one whose intake is `review/2026-11-30-session20-packet-answers.md`, same digest 84f50f81…90db) with the
  session-19 and session-18 packets inside it; three supplementary research archives (asymptotic spectra, certified
  propagation, external formalization corpora); a third-party survey paper as a PDF; one earlier screening script
  with its receipt. Every nested manifest verifies; the four companion digest files match their archives (they name
  the files without the upload suffix, so only the name differs).
- Remote state at intake (rule 17; `git fetch` and the GitHub API, 2026-12-02T15:34Z to 15:40Z): `main` is b7d1db1;
  the session-20 records branch `claude/nice-johnson-1vq2nh` is at 5d0a33a and is not merged into `main`, so this
  session starts from 5d0a33a (fast-forward of the working branch `claude/magical-mendel-lxb8rz`). Latest release
  v0.8.0 (release 465848230, published 2026-12-02T05:16:49Z). Open pull requests: 30, 20 and 7, all from the
  dependency bot. The clone was shallow (526 commits) and was unshallowed (643 commits) before any stamp or evidence
  check (rule 7).
- Post-merge CI of b7d1db1 at intake: `ci` run 46911257834 in progress (`quick` and `tools` succeeded, `consumer`
  running); `verify` run 46911258579 in progress (20 of 38 jobs succeeded at 15:39Z, none failed). Not a success yet.
  Until both end, only read-only intake, environment set-up, scratch reproduction and these records are done; the
  session log records the final result before any implementation row.

## 2. Classification: what may enter the repository

Decided per file from the inventory agent's table (scratch `packet-inventory.tsv`, 1 812 rows with size, SHA-256,
class and reason) and the lead's own reading of the top-level texts. The packet itself asks not to be copied into
the repository. The rule applied: nothing is copied; technical content enters only as the lead's own statements,
derivations, tests and code, written for this repository and reviewed under its rules.

- **Private, never in the tree or its history:** the entry brief; the intake-integrity note; every nested archive
  and its companion digest file (they hold six distinct master prompts, nine distinct entry briefs, one verbatim
  session transcript, and three files with sandbox paths); the third-party paper (copyright of its authors: cited by
  DOI 10.1090/bull/1880, never redistributed); the packet's manifest (it names the private files).
- **Mixed (technical content usable in the lead's words; framing, session status, review narrative and tool-access
  notes private):** the master programme (sections 2 to 9 and 10.1 to 10.3 are mathematics and source assessment;
  the opening, section 1, 10.4, 11 and 12 are session framing and schedule); the execution ledger; the assurance
  addendum; the analytic addendum; the reproduction notes; the source map; the claims table; the two repository
  observations; the hygiene plan.
- **Technical:** the adoption, mathematical-extension and pilot addenda; the proposed README and its read-only audit
  script; the three prototype scripts and the earlier screening script with their receipts; the table of 34
  comparator pins and the transcription of 34 release-candidate comparator rows.
- Searches over the top level found no e-mail address, no home or sandbox path, no credential pattern and no
  second-person agent instruction; the nested archives hold the items listed above.

## 3. What was run, and the results

In scratch, Python 3.13.18, each script read before it was run, with `python3 -I -B` and again with `-O`, standard
output and error captured separately, exit status read (2026-12-02, about 15:38Z):

| Script | Exit | Output against the packet's receipt | Content |
|---|---|---|---|
| the earlier Rudin–Shapiro screen | 0, 0 | byte for byte, both modes (SHA-256 fd9cbc0a…ad2e) | exact coefficient and Chebyshev-degree checks |
| `finite_frontier` | 0, 0 | byte for byte (760ea5eb…710f) | exact rational screens (Bernstein, CRT, LP witnesses, Laurent identities) |
| `assurance_model` | 0, 0 | byte for byte (4b68910b…13f8) | 34 pin rows matched against a transcription; 15 synthetic receipt-set checks |
| `math_extensions` | 0, 0 | byte for byte (9feb7657…f39f) | 761 exact identities: 252 Bernstein, 252 dual, 168 Green, 84 insertion, 5 labelled adversarial |

VALIDATED: the four scripts reproduce their receipts; standard error empty in all eight runs. Limits the lead found
on reading them, stated because they bound what the counts mean:
- the five checks `math_extensions` labels adversarial compare constants (for example that `0 + 1 − 3 ≠ 0`); they
  falsify nothing and are not counted as controls here;
- its dual identity is tested with the exact solution `u = 0` and a real 2×2 rotation generator only, so the
  conjugate-linear slot, complex coefficients and a nonzero solution are untested there;
- `assurance_model` checks a transcription against a transcription; it authenticates no log.
The supplementary archives' four scripts and the session-20 suite were not re-run in this intake (the packet did not
re-run them either); they are inherited receipts.

REDERIVED by the lead on paper, before any use (mathematical-extension addendum, parts B to D), with `A* = −A`,
`r = v′ − Av`, `e = u − v`, `ρ = w′ − Aw`, `E = ∫₀¹‖r‖²`, `D = ∫₀¹‖ρ‖²`:
- `‖e(s)‖ ≤ ‖e(0)‖ + ∫₀ˢ‖r‖ ≤ ‖e(0)‖ + √(sE)` (Duhamel for the unitary group, then Cauchy–Schwarz);
- `d/ds ⟨w, e⟩ = ⟨ρ, e⟩ − ⟨w, r⟩`, hence `⟨g, u(1)⟩ = ⟨g, v(1)⟩ + ⟨w(0), e(0)⟩ − ∫⟨w, r⟩ + ∫⟨ρ, e⟩` for `w(1) = g`,
  and the corrected value's error is at most `√D (‖e(0)‖ + √(E/2))`;
- piecewise: with local residual energies `E_j`, knot jumps `J_j` and start bound `B_0`, `B_{j+1} = B_j + R_j + J_{j+1}`
  for `R_j ≥ √E_j`, and the dual bound `Σ_j √D_j (B_j + √(E_j/2))`;
- Bernstein form: `E ≤ (Σ_i ‖b_i‖²)/(n + 1)` by convexity and `∫B_{i,n} = 1/(n + 1)`;
- chord interpolation of a `C²` curve with `‖F″‖ ≤ K`: error at most `K (x − a)(b − x)/2`; for `U(t) f` in time
  `K = M²‖f‖`, in a linear parameter `K = t²‖V‖²‖f‖`;
- sensitivity residual bound `‖z(1) − w(1)‖ ≤ ‖w(0)‖ + R_w + (2/3)|t| M_V R_v` (from `∫₀¹√s ds = 2/3`);
- model perturbation `‖U_H(t) f − U_K(t) g‖ ≤ ‖f − g‖ + |t| ‖H − K‖ ‖g‖`, which PROP-U already states for one datum.
The lead found no error in these. They are paper derivations; none is a claim of the repository.

## 4. Reconciliation with the decisions in force and with finished work

The owner's supplement of 2026-12-02 settles the general question the hand-off told the lead to ask: the latest
owner decisions, the repository rules and the session-20 continuation records govern; the packet's schedule is
reconciled to them and its mathematical, computational, engineering and adoption objectives are kept. Item by item:

| Packet item | State in the repository | Disposition |
|---|---|---|
| Release stop gate (v0.8.0 unpublished, `main` ba6df4c) | v0.8.0 published and checked byte for byte; pull request 31 corrected and merged (`main` b7d1db1); ledger rows REL-080, PINS-080 | Done; not redone. What remains of the gate is the post-merge CI of b7d1db1 (section 1). |
| Comparator log audit of the final pull-request and release-candidate runs | `tools/check_comparator_jobs.py` passed on runs 46680599806 (attempt 2) and 46721147907 (session-20 log) | Done; cited, not repeated. |
| A new comparator-receipt checker (REP-C1) | the same script exists, read-only, not wired into CI | Reused as the reference behaviour for REP-C item 10; no second implementation. |
| Packet order: inventory, then expected-set and receipts, then acceptance producer | owner order: REP-C items 7, 5, then 6, 10, 8, 9 | The owner's order governs; the packet's findings V1 (equal counts instead of a bijection) and V2 (exit 3 shown green) are the content of item 10. |
| Replace the README with the proposed landing page | README holds a managed pin line of `tools/release_pins.py`; docs-check reads its proved row and counts | Not applied as a replacement. Reconciled with the managed templates first (ledger row HYG-README). |
| Stale hand-off header and guide versions (hygiene findings) | hand-off rewritten on 2026-12-02; the guide still opens with older versions | Hand-off item done; the guide is part of ADOPT-P0. |
| Reconstruct the acceptance producer R14 if its archive is absent | owner decision 16: the derivative is made from the owner's private archive | Not reconstructed from memory. Blocked on the archive, which was not attached to this session. |
| Activate nothing; keep contract 0.3, checkers 0.5.0, the `hop-entry` gate | as stated | Unchanged. |
| Restore CONE from 01d8042 unchanged, then freeze | four files at 01d8042; registered test passed; 94 sanity theorems, 30 plants | Agrees with decision 1; ledger row CONE. |
| Transactional `record-release` | not in the packet (it predates the finding) | Ledger row PINS-TXN, separate pull request, with the owner's four semantics: transaction, interruption, rollback, index preservation. |
| Independent Python and Rust checkers; no wrapper of one by the other | as built | Kept for every new evaluator (ledger rows RES-E, ADOPT-M2). |
| Global residual, dual, sweep, sensitivity, robust and lattice-component statements | none stated; PROP-U and RES-M exist | New work, statement first (ledger rows RES-G, SWEEP, ROBUST, LCOMP). |
| Spectral, quotient, Krylov, rational, nonnormal, LP and analytic lanes | none stated | Kept in the ledger with their prerequisites; not started at intake. |
| Arithmetic work, the absent report, priority claims | not authorised (decision 12 of 2026-11-30) | Unchanged. |

No item of the packet required replacing a decision. Three inputs remain the owner's: the disposition of FRG
finding C-1, HOP-E activation, and the two private archives (R14 original; the release evidence archive) that were
not attached to this session.

## 5. Disposition of the packet's own claims at intake

- Its observations of the repository at ba6df4c are superseded by the state read in section 1; none is relied on.
- Its statement that 34 release-candidate comparator rows match the pins is a transcription; the repository's
  evidence is the session-20 run of the comparator check on the job logs.
- Its finite checks are finite checks. No count in section 3 is a theorem, a certificate kind, a benchmark or a
  release record, and the packet says the same.
- It claims no novelty and no measured performance; neither does this record.
- All agents of this session and the lead are instances of one model family; a review by them is fresh-context, not
  an independent human or specialist review.
