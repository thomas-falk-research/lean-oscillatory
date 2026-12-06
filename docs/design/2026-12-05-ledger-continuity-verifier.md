<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Design proposal: a deterministic ledger continuity verifier (session 23, 2026-12-05)

Status: **proposal only**. Owner decision `docs/decisions/2026-12-05-session23-reconciliation-authorisation.md`,
point 1.6: implementing this verifier, and making it a mandatory gate, need a separate decision. Nothing here is wired
into `make`, CI or the push gate.

## Problem

Each session copies the previous ledger (`docs/progress/<date>-session<N>-ledger.tsv`) into a new one, and the new one
supersedes it. Nothing checks that copy. Two copies dropped obligations that were not finished:
- when the session-20 ledger was created from the session-18 ledger, D4-P, PROP-B, ANT-P/ANT-C/RH and REPORT-D;
- when the session-21 ledger was created, ACCEPT-M, ACCEPT-R2, DEVICE, OPT, QUOTIENT-REGION and the Rust part of
  ADOPT-T.

Their names survived only as dependencies of other rows, or not at all. ADOPT-M1 was also absent from later ledgers,
but its work had been completed (commits 04c323c and 66c15b4), so it was not restored. Session 23 found all of this by
hand. The reconciliation is in the session-23 log and ledger.

## Proposed tool

A new script, tools/check_ledger.py (proposed name; it does not exist): standard library only, read-only, deterministic, no network. It follows the conventions of
`tools/check_docs.py`: a `--self-test` with planted controls, `PASS`/`FAIL` lines, and an exit status that is the
verdict (rule 28).

### Inputs

- **The ledger chain.** Every `docs/progress/*-ledger.tsv`, ordered by session number, not by date or file time. The
  newest is the current ledger. A gap in session numbers is allowed (there is no session-19 ledger); the order must be
  total and unambiguous.
- **The registry of proved statements.** `stamps/statements.json` and the STATUS labels. A dependency may name a
  statement label instead of a ledger row.
- **The owner decision files.** `docs/decisions/*.md`, by path.

### Rules (each one a FAIL with the row named)

1. **Shape.** Each ledger has the 15-column header, every row has 15 fields, and ids are unique within a ledger. Ids
   are compared after Unicode NFC and exact bytes. Case variants (`REP-C5` against `REPC-5`) count as different ids,
   and rule 2 then reports the drop.
2. **No silent drop.** Every id of ledger `k` whose status is not terminal must appear in ledger `k+1`, or in a later
   ledger, under one of three dispositions:
   - (a) the same id;
   - (b) an id that declares it in a `carries:` clause of its `depends_on` or `proposed_statement` field, naming the old
     id exactly;
   - (c) a row `<old id>` whose status is `SUPERSEDED (<decision path>)`, `WITHDRAWN (<decision path>)` or
     `CONSOLIDATED (<new id>)`.

   Terminal statuses form a closed vocabulary: `DONE`, `MERGED`, `PUBLISHED`, `MACHINE-CHECKED AS STATED`, `ACCEPTED`,
   `RECORDED`, `SUPERSEDED`, `WITHDRAWN`, `CONSOLIDATED`. A status outside the vocabulary counts as not terminal. A
   status with a terminal prefix and an open clause is flagged for a human: one that contains "not done", "pending",
   "running", "open", "blocked" or "owed" after the terminal word ("DONE (Python); Rust counterpart not done" is the
   real case). Such a row has to be split into a terminal row and an open row.
3. **No orphaned dependency.** Every dependency token of a non-terminal row of the current ledger must resolve to one of:
   - a row of the current ledger;
   - a statement label in `stamps/statements.json`;
   - a terminal row of an earlier ledger (cited as `<id> (session N)`);
   - an existing decision path.

   Free prose in `depends_on` is allowed only after a `;` and a lowercase word, so that a token is never ambiguous.
   The rows restored in session 23 do not follow this yet: their `depends_on` fields are prose such as "ACCEPT-R2
   (session 20), whose review continues as …". Rule 3 would flag them until they are rewritten in token form or listed
   in the baseline file (below).
4. **No unsupported closure.** A row that changes from not terminal to terminal between two ledgers must cite evidence
   in `result_receipt` or `status`: a path that exists at the checked commit (rule 14), a full or abbreviated commit
   reachable from that commit (rule 29), a workflow run id, or a decision path. A closure whose evidence is only
   another ledger row is refused.
5. **No resurrection without cause.** A terminal id that reappears as not terminal must cite a decision or a finding
   path in `next_action`.
6. **Gated chains stay explicit.** A configured list of gate ids (initially ACCEPT-R14, ACCEPT-M, ACCEPT-C, HOPE-ACT)
   must each have a row in the current ledger, whatever their status. This turns the owner's point 1.5 into a check.

### Semantic negative controls (`--self-test`)

Each control builds a small ledger chain in memory, or under a temporary directory, from the real current ledger. It
applies one planted defect and requires a FAIL that names the planted row. A control that passes is a test failure.

- **Dropped obligation:** delete a not-terminal row from the newest ledger.
- **Renamed without carry:** rename `REPC-5` to `REP-C5`.
- **Consolidated without naming:** move a row's content into another row's prose, but leave out the `carries:` token.
- **Orphaned dependency:** delete the row that another row's `depends_on` names. The real case is ACCEPT-M, named by
  ACCEPT-C and HOPE-ACT.
- **Unsupported closure:**
  - change a status to `DONE` with no evidence;
  - change it to `DONE` with only a ledger id as evidence;
  - change it to `DONE` with a path that does not exist at the commit.
- **Partial terminal:** `DONE (Python); Rust counterpart not done`.
- **Gate removed:** delete the ACCEPT-M row.
- **Shape:**
  - a row with 14 fields;
  - a duplicate id;
  - a lookalike of an id (NFC-different, or with a trailing space).
- **Positive controls:** the real chain from session 18 to the current ledger passes once the session-23 reconciliation
  is in, the consolidated rows (ANALYTIC, PROP-B) carry explicit `carries:` tokens, and the baseline file (below) lists
  the historical drops and ADOPT-M1's completion. The session-23 ledger has none of these tokens yet, so today the real
  chain would fail. It passes again after each of the following, applied to a chain that already passes: a legitimate
  `CONSOLIDATED` row; a `carries:` clause; a closure that cites a run id.

### Run on the real chain

As a dry run, the lead's script (scratch, not in the tree) reproduced the session-23 finding:
- 23 not-terminal ids absent from the current ledger before the reconciliation;
- one partial terminal (ADOPT-T);
- orphaned dependency names, among them ACCEPT-M and ADOPT-M1.

That script is not this design and proves nothing about it. It shows that the rules above would have caught the drops
at sessions 20 and 21.

## What it does not do

- It does not judge whether a status is true. It checks that the status is present, continuous and cited.
- It does not read logs or CI.
- It does not decide what is terminal beyond the closed vocabulary.
- It does not replace the owner's decisions.
- It does not rewrite ledgers or records (rule 24); it only reports.

## Integration options (for the owner's separate decision)

- **(i) Self-test only.** Run `--self-test` in `make docs-check` and the check of the real chain by hand. No risk to
  existing gates.
- **(ii) Full docs check.** Also run the real-chain check inside `make docs-check`, which makes it a push-gate and CI
  requirement for records.
- **(iii) Stage first.** As (ii), but advisory for one session, then mandatory.

The lead recommends (iii). The first run on the real chain will surface wording that is legitimate but does not match
the closed vocabulary, and that should be reconciled before the check can block a push.

## Migration needed before (ii)

- A superseded ledger is history and is kept as written. Only the current ledger changes during its session, and a
  repository-wide rewrite never touches records (rule 24). The verifier therefore needs a baseline
  file. A file docs/progress/ledger-continuity-baseline.tsv (proposed name) would list the historical drops, each with the session-23
  disposition that answers it, so that the check of the old chain passes without rewriting old ledgers.
- That file is itself a record: it is written once, and changes only by appended rows.
