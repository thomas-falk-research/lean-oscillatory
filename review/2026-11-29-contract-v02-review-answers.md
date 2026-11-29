<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Contract 0.2, checkers 0.3.0 and the fail-closed tooling: answers to the independent engineering review (2026-11-29)

Written by the lead, in the lead's words (lessons 46). One fresh-context reviewer of the lead's model family (brief
SHA-256 8713e7d9ee199e5b0a1f0440890abd0f121a25131d471674a7e8692bd692c272, launched 10:23:04Z, ended about 10:46Z)
reviewed read-only snapshots made by `git archive` of the base e1114ab and the candidate 2826abc, each with a SHA-256
manifest of every file; it verified both manifests (3767 and 3782 files), compared the trees with `diff -r`, and built
and ran copies in its own scratch directory. It ran no git and no Lean and changed no repository file. Nothing in the
repository changed in the reviewed files while it ran.

**Outcome: no HIGH finding.** In everything it ran: no false CERTIFIED, no false PASS of a tool, no verdict for bytes
over a limit, no CERTIFIED/REJECTED disagreement between the two checkers. It reproduced the recorded counts (Python
108 tests normal and `-O`; Rust 130 on rustc 1.97.0 and 1.79.0; the 13 compile-fail snippets on both crates; the
differential, identical to `python/tests/differential-2026-11-29-contract-v02.txt` below its header, and its negative
control), and every transport limit from `/dev/zero`, `/dev/urandom`, an endless FIFO, `yes |`, files, pipes and
redirects (exit 3, empty standard output, at most 0.06 s and about 25 MB each). In the tools it found no path from an
I/O, enumeration, parse or child-process error to PASS, a missing check, a citable record or a skipped statement.

| ID | Severity | Finding (lead's words) | Answer |
|---|---|---|---|
| M-1 | MEDIUM | Finding E-6 is not closed: the public Python functions `oscint_cert.cert.check_bytes(raw, statements, sha, pinned=True)` and `cert.check(cert, statements, sha)` accept any statement mapping, hash and pin flag, so ordinary code obtains a pinned CERTIFIED with the genuine hash over a made-up list. The README's trust boundary does not disclose them. | Accepted. Sent to the Python implementer: no public function may take a statement mapping together with a caller-supplied hash or pin flag; the low-level entry points take the list's bytes (or a registry) and hash them. Fixed in a later commit, cited in the session log; E-6 stays open until then. |
| M-2 | MEDIUM | Python `CheckResult` can be constructed directly with any status and pin flag, and `dataclasses.replace` can change `statements_pinned` so that it disagrees with the verdict text. | Accepted; sent to the Python implementer (a result made only by `verify_bytes`/`verify_file`, immutable, its fields derived from the verdict it holds). Fixed in a later commit. |
| L-1 | LOW | Statement lists: Python accepts `"statements": ""` or `{}` and numbers outside the double-precision range; Rust refuses them (exit 3). The same certificate then gets CERTIFIED from one and no verdict from the other. | Accepted as a contract gap. Erratum in section 5 ("Statement lists"): `statements` must be an array of objects and every number an integer of at most 300 digits; both implementers informed; cases added to the differential with the fixes. |
| L-2 | LOW | The verdict's `kind` differs for a certificate with a lone surrogate (Python echoes the known kind, Rust gives null); the differential checks only "known or null". | Accepted. Erratum in section 3: a text that is not a JSON value under the contract gives `kind` null; Python changes. The differential will compare `kind` between the two and against expected values. |
| L-3 | LOW | A closed standard input: Python exit 3 (transport error), Rust a REJECTED verdict on 0 bytes (the Rust runtime reopens descriptor 0 on `/dev/null`). | Accepted as a known difference, recorded in section 5; neither answer is CERTIFIED. |
| L-4 | LOW | Pre-existing (`phase.py` unchanged): for order 16 and a phase whose hypothesis plainly fails at an end point, Python answers UNRESOLVED where Rust finds the failure (REJECTED); no corpus case covers it. | Accepted; sent to the Python implementer as optional if a sound cheap check exists; otherwise recorded as open. |
| L-5 | LOW | The Python docstring's pickle sentence is inaccurate (a pickle edited in both the bytes and the stored hash gives a pinned registry over the edited bytes; `object.__setattr__` pins an unpinned registry). | Accepted; the docstring and README are to state exactly what holds; in-process tampering is outside the boundary, as the README already says for the private cache. |
| L-6 | LOW | Contract section 9 miscounted the Python tests that fail on 0.2.2. | Accepted and corrected in section 9 (33 failures and 10 errors, i.e. 43 failing tests; 8 of the 48 new tests pass on 0.2.2). |
| L-7 | LOW | Rust turns a panic anywhere, also in rule 1, into UNRESOLVED; contract section 4 said a malformed input cannot be hidden that way. | Accepted as a contract wording fault: a panic is a checker defect, and UNRESOLVED is the safe answer. Erratum in section 4: an internal failure outside the computation gives UNRESOLVED naming an internal failure, never CERTIFIED or REJECTED; Python is to do the same. |
| L-8 | LOW | Section 5 said enclosures are printed with at most 80 digits; Rust prints exact rationals (a 3613-digit denominator observed). | Accepted; section 5 corrected (the 80 digits are the Python reference's; the size of `recomputed` is bounded by each implementation's budget). |
| L-9 | LOW | Differential case `v02-depth-32` is REJECTED by its extra key, so it cannot see an off-by-one in the depth limit. | Accepted; with the `kind` comparison (L-2) the depth-32 case echoes its kind and the depth-33 case gives null, which separates them. |
| N-1 | NIT | Rust README: snippet A3 fails with two E0603 and one E0616, not E0603 only. | Accepted; sent to the Rust implementer. |
| N-2 | NIT | Stale Python comments still describe step 3 of section 2 before the erratum. | Accepted; sent to the Python implementer. |
| N-3 | NIT | The page titled revision 1 contains the draft section 8; section A omitted it. | Accepted: section 8 is now marked "not in force", and section A says so. |
| N-4 | NIT | CHANGELOG has no entry for contract 0.2, the checkers 0.3.0 or the tools; the hand-off lists E-3, E-5 and E-6 as open. | Accepted; both are updated at the end of this tranche. |
| N-5 | NIT | The README control depends on wording: an uncounted "machine-checked" claim passes. | Accepted and fixed in this commit: any "machine-checked" in the Proved row needs a count (two more planted cases). |
| N-6 | NIT | `commit.rs` and `challenge.rs` ignore a malformed pin line (it reads as "not pinned", INCOMPLETE), while `statements.rs` and `stamp.rs` reject it. | Noted; never a PASS. Recorded as open. |

Coverage notes by the reviewer, recorded: in `test_oscint_check_failclosed.py` only the Blueprint control fails on the
base checker (the kernel-path controls guard an earlier fix, and catch three mutations of the checker);
`test_makefile_failclosed.py` shows that `stamp-verify` runs the check, with a fake `stamp`, not that it rejects;
three of the five tests of `failclosed_bins.rs` pass on the base tools (coverage controls, as E-5 asked).
