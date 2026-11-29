<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Hop-entry checkers 0.4.0 and the REP-B replay pool: answers to the independent engineering review (2026-11-29, session 18)

Written by the lead, in the lead's words (lessons 46). One reviewer from a fresh context, of the lead's model family
(brief SHA-256 1530e68a…14d8, task text f25a3fb1…95f3, both kept outside the tree with the session's other briefs),
read the read-only snapshots of base 95b472d (`git archive`, manifest of 4083 files) and candidate 97eaf99 (4128
files), checked four files against the manifests, and ran copies in its own scratch directory, 14:08:13Z–14:44:15Z.
It used no git and no Lean, lake or leanchecker (the isolated replay of c9a7bda ran from 14:32:49Z on the same
machine; the watcher saw no foreign Lean process), and edited no repository file. Commit c9a7bda, the one replayed, adds to
97eaf99 only three session-log rows and the stamp directory `stamps/20261129T142232Z-97eaf991f6a7`; the answers below were written after that replay ended, because the
tree was frozen during it.

**Outcome: no HIGH. No hop-entry input CERTIFIED by either checker with any statement list (the shipped one, five
malformed `proved_by` values, HOP-E missing); every accepted claim of 700 fuzzed inputs contains the value of an
independent exact oracle; 0 disagreements inside the conformance envelope; no false PASS, skipped, repeated or
out-of-order module in the REP-B pool, and JOBS = 1 is the earlier sequential loop. One MEDIUM and one LOW against the
documentation, corrected in this commit; two LOW and three NIT recorded open; one NIT corrected.**

| ID | Severity | Finding (lead's words) | Answer |
|---|---|---|---|
| M1 | MEDIUM | Both READMEs, the Python package and module docstrings and the Rust module docs still say that HOP-E's `proved_by` is null in the shipped statement list and that rule 5 answers first there. Since the proofs commit the shipped list names `OscInt.API.hopEntry`, so with that list the gate alone keeps a correct certificate from CERTIFIED (both checkers: exit 2, the gate's reason). The documents described two layers where one stands. | Accepted and corrected: `python/README.md`, `python/oscint_cert/__init__.py`, the `hop.py` docstring and its empty-enclosure reason, `rust/oscint-cert/README.md` and the `hop.rs` module docs now say that HOP-E is proved in Lean, that its acceptance (replay, review, and the owner's acceptance-provenance decision) is what the gate waits for, that rule 5 decides first only for a list in which HOP-E has no proof, and that with the shipped list the gate is the only layer. No code path changes: the gate constant and its two (Python) and one (Rust) applications are as reviewed. A claim that outlived its evidence (lessons 48), found by review, not by the README check, which counts statements and statuses but does not read the checkers' pages. |
| L1 | LOW | Outside the conformance envelope the two checkers disagree in status, exit code and `make` outcome, in both directions: (a) 16 entries in d = 4 with 14 zero coefficients, N = 32, a wrong claim: Python REJECTED (it counts only the live support), Rust UNRESOLVED by its site budget (it counts R_N over all offsets); (b) 64 entries in d = 1, N = 64: Rust REJECTED, Python UNRESOLVED by its work budget. The differential's "0 disagreements" is about its in-envelope corpus. | Accepted as stated; recorded open. Section 8 allows each checker its own budget outside the envelope (UNRESOLVED there is never wrong), and neither direction is a false CERTIFIED or a false REJECTED. Whether the two budgets should be made one rule is a question for a later revision of the contract; section 9 of the contract now says that the differential's hop-entry cases are inside the envelope or beyond a limit of the input table (degree 257, d = 5), that none reaches a budget, and that beyond the envelope the two checkers' statuses may differ. |
| L2 | LOW | `rust/oscint-cert/tests/hop_entry.rs` calls `tests/data/statements-hop.json` "the shipped list", copied from `stamps/statements.json`, and asserts that HOP-E is unproved "in the shipped list"; the copy differs from the shipped list in exactly the five PRP `proved_by` values, which are null in it. The Rust hop-entry suite never runs against the shipped list. | Accepted; the module text and the assertion message are corrected to say what the file is: the shipped list as it was before the proofs commit (the five PRP entries without `proved_by`), so that rule 5 is reached; the gate test sets HOP-E's `proved_by` on that copy. The shipped-list case (gate only) is covered by `python/tests/differential.py`, whose gated cross checks run both checkers with HOP-E proved, and by the reviewer's run. No assertion changes. |
| L3 | LOW | The Makefile's `lean-replay` reads `$(JOBS)`, and make imports environment variables, so an environment variable named `JOBS` sets `OSCINT_REPLAY_JOBS`, beyond the two documented sources. It cannot make a failing module PASS. | Accepted; recorded open. Not changed after the replay of c9a7bda: a Makefile change would leave the tested commit. Owed: `ifeq ($(origin JOBS),command line)` (or a documented environment source) with a control in `tools/test_makefile_failclosed.py`. |
| N1 | NIT | With JOBS > 1 standard output has one extra line and prints the step-1 lines together after the pool; `summary.txt` and the raw logs are identical, and the test compares only those. | Noted; standard output is not a record (the summary and raw logs are). Recorded open. |
| N2 | NIT | `JOBS=` (empty) is ignored and an inherited value used; a value containing `'` leaves the recipe's quoting. Operator input. | Noted; recorded open with L3 (the same Makefile line). |
| N3 | NIT | A worker panic drops the results of the modules that worker had already checked: they are reported "no result from the worker pool", without raw logs. Fails closed. | Noted; recorded open. |
| N4 | NIT | The doc of `SITE_WORK_BUDGET` in `hop.rs` still describes the withdrawn envelope (10⁴ sites, N ≤ 64, 64 hops). | Accepted and corrected (doc only; the constant is unchanged, and envelope 4′ is inside it: 2000 · 16 · 32 ≤ 10⁴ · 64 · 64). |

The corrections in this commit touch documentation, comments, the module texts of the two hop-entry test files and
one assertion message, and the
text of one reason on a path that cannot be reached while HOP-E holds (`hop.py`, an empty enclosure). They change no
verdict, status, exit code or test outcome; the Python and Rust suites and the differential were rerun after them
(results in the session log).
