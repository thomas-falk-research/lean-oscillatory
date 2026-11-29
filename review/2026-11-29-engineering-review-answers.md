<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Session 18 engineering commits: answers to the independent code review (2026-11-29)

Written by the lead, in the lead's words (lessons 46). One fresh-context reviewer of the lead's model family read
commits bc05e5a (REP-A), 794cfa8 (Python checker 0.2.2), adfdd69 (Rust checker 0.2.1) and bd99a18 (differential),
base c75dc30, against `docs/contract/certificate-v0.md` and the verifier docstrings, and ran copies in its own scratch
directory (launched 01:31:40Z at bd99a18, ended 01:39:59Z; it edited no repository file). It found no false
CERTIFIED or PASS and no change that makes a checker accept what it rejected before.

| ID | Severity | Finding (lead's words) | Answer |
|---|---|---|---|
| E-1 | MEDIUM | A new status disagreement: `a > b` or `lo > hi` between two integer or decimal numerals over 4000 characters is REJECTED by Python 0.2.2 and UNRESOLVED by Rust 0.2.1 (Python 0.2.1 agreed with Rust); the open-questions memo and the contract's evidence paragraph said only the surrogate case disagrees. Reproduced by the reviewer on four inputs. | Accepted. Both documents corrected in this commit; the case is an owner decision (memo item 3: recommendation that Rust adopt the lexical comparison in revision 4). Not added to the differential corpus until decided, so CI does not encode either answer. |
| E-2 | MEDIUM | `tools/test_oscint_check_failclosed.py` copied the live `OscInt/Statements` into its fixture, so the unstamped FRG draft made two positive controls fail: the new CI step would be red at the current head. | Accepted and fixed: the fixture copies only the files listed in `stamps/statements.json`. With the draft present: 0 failures (normal and `-O`); against the checker before bc05e5a still 5 failures. |
| E-3 | LOW | The control "OscInt library not a directory" runs with `--no-lean`, so it re-tests the statement listing, not the kernel-path listing; that branch is covered in-process only; two of the five baseline-failing controls differ from the old checker by message, not exit code. | Accepted as a coverage note; recorded, no change now. |
| E-4 | LOW | The differential checks agreement and verdict shape, not the expected status of the session-18 cases. | Accepted as stated; the unit suites of both engines pin those statuses. |
| E-5 | LOW | No negative control in `replay`'s `go()` for an inventory error ending in FAIL, for a failed `raw/` removal, or in the guard for an unreadable config or source. | Accepted; the wiring was read and is correct; controls owed. |
| E-6 | LOW | Python `PinnedRegistry` can be constructed directly with an altered private statement map and a genuine hash, giving a pinned CERTIFIED over a changed list (deliberate misuse of an underscore field). | Accepted; documented here; an owed change is a constructor guard. Not a checker path: the command line and `verify_bytes` from `from_bytes`/`from_file` hash the bytes they parse. |
| E-7 | LOW | An arithmetic error after validation is UNRESOLVED in 0.2.2, REJECTED in 0.2.1. | Already open question 5. |
| E-8 | NIT | A symlinked subdirectory under `OscInt/Statements` is not listed (os.walk does not follow links); a missing Blueprint directory still allows PASS (now with a note). | Noted; unchanged behaviour, recorded. |
