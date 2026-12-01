<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Certificate contract 0.3: answers to the independent review of the draft (2026-11-30, session 20)

Written by the lead, in the lead's words (lessons 46). One reviewer from a fresh context, of the lead's model family,
reviewed the draft `docs/contract/certificate-v0.3.md` and its fixture matrix at commit 185cffb (brief
c93cd77d…05cc, about 12:00Z to 12:16Z), read-only, against contract 0.2, the producer's manifest schema, the owner's
decision 4 and the checkers' public APIs, and with the packet's proposal as untrusted reference. During its run the
lead edited two contract files in the working tree for about two minutes (a process deviation of rule 4, recorded in
the session log); the reviewer saw the edits and reports that they change no finding. The harness refused the
reviewer's own report file; the lead's transcription is kept outside the repository.

**Outcome: 3 BLOCKER, 12 MAJOR, 9 MINOR, 2 NIT; no row of the draft matrix contradicted the draft page; the defects
were gaps and under-specification. All are answered by revision 1 of the page (rewritten before any implementation),
new committed SYNTHETIC fixtures (`docs/contract/fixtures-v0.3/`, written by a deterministic generator) and a matrix
regenerated from them (136 rows instead of 44).**

| # | Severity | Finding (lead's words) | Answer |
|---|---|---|---|
| 1 | BLOCKER | The API could pair an acceptance built against one pinned list with another list, or with an unpinned registry, and `accepted` was a lookup by label: CERTIFIED for a tuple the manifest never accepted. | Accepted. `PinnedAcceptance` records the SHA-256 of the registry it was checked against; every entry point refuses a different or unpinned registry (section 2, API); `accepted` compares the full tuple (section 4); three API-only cases in section 9. |
| 2 | BLOCKER | Editing `0.3` to `0.2` in `format` turned an UNRESOLVED 0.3 certificate into a legacy CERTIFIED with the same command line (theorem-bearing kinds other than `hop-entry`). | Accepted. Section 2, step 9: with an acceptance pair or `--require-format 0.3`, any certificate whose verdict would not be 0.3 is a transport error; section 6 tells consumers what to check otherwise; rows L11–L14, V22–V25. |
| 3 | BLOCKER | Activation of test builds was unspecified; build features, `cfg`, build scripts, import hooks were not excluded, and an activated build's verdict was indistinguishable. | Accepted. Section 8: no activated binary or package is ever built; the `act on` rows run only through a test-only internal path (Python private test module; Rust `pub(crate)` used only by `#[cfg(test)]`), whose verdicts carry `+activation-test`; tests that the shipped build answers UNRESOLVED on N18 and that the constant is false. |
| 4 | MAJOR | The imported 0.2 sentence "`hop-entry` must have format 0.2" contradicted the 0.3 `hop-entry` rows. | Accepted; section 1 amends it (0.2 or 0.3; 0.1 REJECTED); row L07. |
| 5 | MAJOR | Four existing tests use `oscint-certificate/0.3` as the unknown format; a new Rust argument would break `make` callers. | Accepted; section 9 names the four tests and authorises exactly that edit (`/0.4`); Rust gets `make_with_contract`, `make` unchanged. |
| 6 | MAJOR | `acceptance_sha256` was not in the matrix and its case unstated. | Accepted; column `asha`; lower-case (section 4); rows N04 and others. |
| 7 | MAJOR | Section 3 claimed the producer's schema but omitted its string, path and stamp rules. | Accepted; section 3 is now normative for checkers and states every rule (lengths in Unicode scalar values, path grammar, stamp paths); the producer's further character-category rule is producer-only and moot for checkers because step 8 requires equality with the list's strings; one fixture per rule. |
| 8 | MAJOR | The API mapping of the option-pair rows and the `PinnedAcceptance` contract were unspecified (`None` digests, constructors, entry points). | Accepted; section 2, API: factory-only immutable `PinnedAcceptance` with a required digest, the entry points named, error classes per step and language. |
| 9 | MAJOR | Owner cases missing: malformed registry, incorrect statement tuple, malformed-manifest variants, malformed digests. | Accepted; rows L17, T01–T55 (41 malformed-manifest fixtures, five digest variants, stale registry, wrong own and other commitment, name, `proved_by`, unknown label, unusable list with and without a pair, the 8 MiB boundary), O14. |
| 10 | MAJOR | No `lattice-population` or `vdc-hypothesis` rows; every listing manifest held both LS-D and HOP-E, so a wrong-label lookup would pass. | Accepted; rows L09, L10, N10–N15; manifests listing only HOP-E, only LS-D, only FRG-E. |
| 11 | MAJOR | The rule order (rules 1–4 before 6–8) was never exercised. | Accepted; rows O01–O13. |
| 12 | MAJOR | No legacy row showed a valid pair being checked and ignored. | Superseded by finding 2's answer: with a pair, a legacy certificate gives no verdict; rows L11–L13; legacy rows L01–L10 without pairs. |
| 13 | MAJOR | The synthetic manifests were under-specified, so the two implementations' fixture bytes would differ. | Accepted; committed fixtures with SHA-256 (`SHA256SUMS`), five large ones derived by exact rules (`DERIVED.txt`). |
| 14 | MAJOR | `make --contract` spellings and `check --contract` were only in a comment. | Accepted; section 1 lists the accepted spellings; section 9 lists the required cases. |
| 15 | MAJOR | Verdict-format selection rows were thin; "every other case" also covered over-limit input. | Accepted; section 1 defines "parse" exactly (numbers of any magnitude parse); rows V01–V25; "within the transport limit". |
| 16 | MINOR | `accepted: false` undefined. | Accepted; "not listed in the pinned manifest" (section 4). |
| 17 | MINOR | Internal failure unspecified. | Accepted; UNRESOLVED, `accepted` null, chosen format (section 4). |
| 18 | MINOR | CLI grammar open (repeats, `=`, abbreviations, empty values, `-`). | Accepted; section 7. |
| 19 | MINOR | `make` under 0.3 underspecified (self-check, promise, gate note). | Accepted; section 5, last paragraph. |
| 20 | MINOR | Section 9 (now 11) omitted differences from the packet. | Accepted; section 11 items 2, 4, 5. |
| 21 | MINOR | Which rows run on which build. | Accepted; sections 8 and 9 (`iface`). |
| 22 | MINOR | "Theorem-bearing" was a closed list. | Accepted; defined by the kind's table, later kinds theorem-bearing by default (section 5). |
| 23 | MINOR | Fixture construction unstated. | Accepted; the generator is the construction. |
| 24 | MINOR | Error classes open. | Accepted; section 2 names them per step and language. |
| 25 | NIT | Equality in step 8. | Accepted; code point by code point, no normalisation. |
| 26 | NIT | The matrix depended on the current list. | Accepted; the fixtures carry their own copy of the list (SHA-256 af90bcd3…3822). |

The revised page is frozen as revision 1 by the commit that adds this file; implementations start from that commit.
The reviewer is of the lead's model family, not a human or another model family.
