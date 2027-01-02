<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->


# Session 25. ORD before the first freeze

The fetched branch for draft PR 42 matched local `9d1e46db112a9e2d6ec0a3b398ffb0d89457cb81`.
The latest CI at that revision (53058871883) passed. Run 53058871934 passed
the static job and skipped the five other jobs. The main tip was
`ff842cdbc75cddd82d08de9d20bceeb584955299`, with successful runs
52870747532 and 52870747622. The latest release remained v0.8.0.
There was no change of baseline from the session 24 hand-off.

The sparse-series experiment, paper derivation, earlier research packet,
individual Lean detector examples and an arithmetic comparison of rings of
size five and six predate ORD. The session 24 packet and its companion files
passed their checksum check. No external Lean proof of ORD was used.
Existing propagation sanity results supply the symmetric walk instance.
The scope is OSCINT only. No change to the certificate formats is proposed.

The mathematics in `docs/statements.md` preceded the statements. A first
draft used a sorted finite set. Literal equality of computed order lists
did not reduce with `decide`. Before freezing, the draft switched to a
signed scan of a list of naturals. The current tests check the lists directly.
An early trial export from the first draft was replaced. The new comparator
export digest is `6dcf8adcd38662f430cda08bffce22c0136e5f3bb55c23dbf94629deb33c0618`.

The [controls](../replay/plants/2027-01-01-ORD/README.md) caught five
changes with independent exact witnesses. Lean 4.35.0 compiled the statement,
sanity layer and Mathlib names. The guard counted 4,192 declarations in 378
files. The 30 new pins and sanity results printed only the three permitted
axioms. Both new modules passed leanchecker. No general proof of any of
the four statements has been written.

## AI use

Codex assisted with drafting the specification, test design, implementation
and execution. The tests and prior work are distinct from the forthcoming
blind reviews.
