<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Session 24. SPARSE scope and controls

The starting point is main at `ff842cdbc75cddd82d08de9d20bceeb584955299`, with the sparse-series
experiment of PR 41. The latest release seen was v0.8.0. The two main runs 52870747532 and
52870747622 succeeded. The experiment remains outside the certificate formats. Work here is
confined to OSCINT.

The earlier research and implementation supplied the mathematical proposal and experimental
code. They predate the three new statements. No external Lean proof of these statements was used.
The existing USER-SIM-1 data facts and the already proved HOP-E provide a way to check individual
answers. The latter does not establish a sparse factorization. The distinction matters when
Taylor evaluation is too expensive for a particular request.

The specifications in `docs/statements.md` were written first. The conditional sanity results,
including the three-offset detector test, preceded the freeze. The controls in
`docs/replay/plants/2026-12-31-SPARSE/` detected three false changes by exact counterexamples.
The guard counted 4,121 declarations in 367 files. Per-module leanchecker exited successfully
for the statement and sanity modules. Their printed dependencies were confined to the three
permitted axioms. None of these results constitutes a proof of the new statements.

## AI use

Codex assisted with drafting, implementation and running checks. The mechanical evidence and
its limits are recorded separately from review judgments.
