<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Certificate contract 0.1: questions left open by the session-18 conformance work (for the owner; 2026-11-29)

Written by the lead. Nothing here is decided; each item says what the two checkers do now, the lead's
recommendation, and what changes if it is adopted. Until a decision, both checkers keep their current behaviour and
`docs/contract/certificate-v0.md` (revision 3) is unchanged. Evidence: `python/tests/differential-2026-11-29-session18.txt`
and the session-18 paragraph of section 6 of the contract.

1. **Lone surrogate escapes** (`"producer": "\ud800"`). Python 0.2.2: CERTIFIED (the content of `producer` is
   ignored). Rust 0.2.1: REJECTED ("not valid JSON"). The contract does not say. One of two known status disagreements
   between the two (the other is item 3). *Recommendation:* revision 4 states that every JSON string must decode to Unicode
   scalar values (RFC 8259 section 8.2, I-JSON RFC 7493 section 2.1), so a lone surrogate is malformed: REJECTED.
   Python then changes; Rust does not.
2. **Raw size, nesting depth, verdict size.** Neither checker bounds the bytes it reads; Rust needs about 47 times
   the input size in memory on an array of small integers (2.3 GB for 50 MB), and a certificate with 1.3 million
   malformed phase terms yields a 65 MB verdict. *Recommendation (for version 0.2, not 0.1):* a read cap of 1 MiB per
   certificate and 8 MiB per statement list, enforced before parsing as an exit-3 transport error (no verdict), depth
   32, and at most 64 reasons per verdict. A new limit is a new contract version, since it turns some REJECTED
   verdicts into exit code 3.
3. **Comparisons of two over-long numerals** (`a > b`, `lo > hi`, both longer than 4000 characters). Corrected
   after the independent review of the session-18 commits (finding 1), which reproduced a second status
   disagreement: Python 0.2.2 decides the comparison of two integer or decimal numerals by magnitude, from their
   text (REJECTED when `a > b`), and leaves only fractions to the length limit; Rust 0.2.1, like Python 0.2.1, decides
   from the signs only and otherwise answers UNRESOLVED. Examples: `vdc-hypothesis` with `a = "2" + "0"·4500`,
   `b = "1"`; `bessel-j` with `lo = "2" + "0"·4500`, `hi = "1"`: Python REJECTED, Rust UNRESOLVED. Neither is a false
   CERTIFIED. Section 5's sentence "rule 1 decides" speaks of one numeral. *Recommendation:* revision 4 says that a
   two-numeral condition of the REJECTED column is decided whenever it can be decided from the text (signs; integer
   and decimal magnitudes) and is UNRESOLVED otherwise; Rust then adopts Python's lexical comparison. Until the
   decision the differential corpus does not contain these cases, and this item records the disagreement.
4. **Echo of an unknown kind.** Both echo any string as `kind`, of any length. *Recommendation:* echo only a kind of
   section 4, otherwise `null`.
5. **Well-formed certificates the checker cannot compute.** Python 0.2.2 now answers UNRESOLVED ("a limit of the
   checker") where 0.2.1 answered REJECTED "malformed" for an arithmetic error after validation (found: printing an
   exact value of more than 4300 digits). *Recommendation:* revision 4 states that such a case is rule 2 (budget).
