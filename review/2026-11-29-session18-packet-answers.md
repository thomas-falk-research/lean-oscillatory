<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# The session-18 research packet of 2026-11-29: intake, re-run, and what follows (session 18)

Written by the lead, in the lead's words (lessons 46). This record exists before any statement of batch FRG is
frozen, as rule 2 of `docs/lessons.md` requires: it says what the packet contained, what was run or compiled, when,
and how the batch relates to it.

## 1. Provenance

- Delivered by the owner into the session on 2026-11-29 (upload directory time 00:36Z): an archive
  `oscint-frontier-session18-revised-2026-11-29.zip` of 543 575 bytes and a companion checksum file.
- SHA-256 of the archive: `fa70ab104f57dbb3700bd0f839854cda2b8a761436b4f1b51b9cd47eddc34d48`, equal to the companion
  file's digest. Extracted into the session scratch directory, outside the repository. The internal manifest
  `SHA256SUMS` lists 87 files; all 87 verify, and the archive holds no other file except the manifest itself.
  Integrity only: it says nothing about authorship or truth.
- The packet says of itself that it is external research written against `main` at
  `c75dc305702dc5e3d94eb924860206e4ef6e396b` (the merge of pull request 27). `main` was still at that commit when this
  session read the remote state (git fetch, 2026-11-29T00:37Z), so there was nothing to reconcile. Latest release:
  v0.7.0 (published 2026-11-20). CI on `main` at intake: `ci` run 46201049557 completed, success; `verify` run
  46201049635 still in progress (not rechecked to completion at this point).
- It contains no Lean proof text. It contains prose work packages (interfaces, replay, hygiene, lower bounds near the
  exceptional couplings, D4, the finite-range group and propagation, PDE and a nonlinear endpoint, arithmetic, an
  assurance memo), an authoritative schedule `IMPLEMENTATION.md`, a claims register, two adversarial reviews, a
  documentation overlay, Python prototypes (an exact Gaussian-integer Taylor oracle, a parser reproducer, a scheduler
  prototype, finite path checks) and the original upload of the same day, kept byte for byte.

## 2. What was run, and the results

Every script was read as text before it ran; each ran from a fresh scratch copy outside the packet and the
repository, Python 3.13.18, `PYTHONDONTWRITEBYTECODE=1`.

- `prototypes/reproduce_parser.py` against this checkout and the release build of `rust/oscint-cert` (2026-11-29T00:39:53Z,
  before any edit): exit 1, 5 mismatches. Python `oscint_cert` 0.2.1 answered UNRESOLVED where contract revision 3
  (sections 2 and 5, rule 1) requires REJECTED for a malformed numeral of 101 characters, a zero denominator in a
  102-character numeral, a 301-digit integer (both signs) and a malformed claim combined with an unsupported input;
  the Rust checker answered REJECTED in all five. A lone surrogate escape in `producer` is CERTIFIED by Python and
  REJECTED by Rust; the contract does not say which is right (an owner decision, section 4).
- `prototypes/test_propagation.py`, `code/finite_paths.py`, `code/test_replay_pool.py`, each normal and `-O`
  (00:59:27Z to 00:59:29Z): exit 0, with the packet's counts 3334, 1842 and 29 checks. Finite exact checks of a
  prototype; they prove nothing about the infinite lattice.
- Not re-run: the packet's SymPy and floating-point suites (`math_checks`, `audit_extra`, `check_refinements`,
  chirp and lattice diagnostics); the packet's own receipts stand for them, as its evidence and not as ours.

## 3. How the work relates to the packet

- **Batch FRG** (`OscInt/Statements/FiniteRange.lean`) states the packet's H1a contract (the scalar finite-range group:
  existence and uniqueness, norm conservation), its H2 single-site Taylor bound (the entry bound PROP-T on which a
  `hop-entry` certificate would rest) and its H1b kernel formula, in the solution form of batch LS. The statements
  were written by the lead from the packet's prose; the packet has no Lean text. The order claim for FRG will be:
  no Lean proof in the repository before the reviews were answered and stamped.
- Corrections to the packet recorded before the freeze: the packet's sign convention `U(t) = exp(itH)` is kept, so
  that batch LS is the instance `H = Δ`; physical Hamiltonians enter as `H = −H_phys` (statement docstring). FRG-E is
  stated without the Hermitian hypothesis, which existence and uniqueness do not need.
- The documentation overlay was reconciled, not applied wholesale (commit a2d879f): its README would have removed
  the trust caveats.
- Engineering lanes INT-A and REP-A act on the packet's source-level findings; their commits record what was
  reproduced live.
- Not started this session, with the reason recorded in the session log: LOC-S, TRANS, A5L, D4-P and the D4 windows,
  PDE1, the quintic and quartic routes, the new certificate kinds (their composite statements do not exist yet),
  ANT (no owner scope approval) and Report D (no source).
