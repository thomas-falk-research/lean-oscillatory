<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# The certificate contract, version 0.2, revision 1 (experimental)

Version 0.2 is version 0.1 revision 3 (`docs/contract/certificate-v0.md`, "rev 3" below) with the amendments of this
page, adopted by the owner on 2026-11-29 (`docs/decisions/2026-11-29-certificate-open-questions.md`, all five
recommendations approved). Everything in rev 3 that this page does not amend holds unchanged: the trust boundary, the
numerals, the four kinds and their tables, the verdict keys, the rules and their order, the exit codes, the
conformance margin. Version 0.2 is experimental like 0.1: it is frozen as version 1 only after consumers from two
different domains have used it (`docs/ROADMAP.md`, item I5). Section A lists every behaviour that differs from rev 3.

Implementations: Python `oscint_cert` 0.3.0 and Rust `oscint-cert` 0.3.0 implement this page. Python 0.2.2 and Rust
0.2.1 implement rev 3 and stay in the history; nothing here is retroactive for them.

## 1. Strings: Unicode scalar values (amends rev 3 sections 2 and 5 rule 1)

Every JSON string, at every depth of a certificate or a statement list (also keys, and also `producer`, whose
content is otherwise ignored), must decode to a sequence of Unicode scalar values (RFC 8259 section 8.2; I-JSON,
RFC 7493 section 2.1). An escape `\uD800`–`\uDBFF` is valid only when immediately followed by an escape
`\uDC00`–`\uDFFF`, and the pair denotes one scalar value; any other escape in `\uD800`–`\uDFFF` (a lone high or low
surrogate, a reversed pair, a high surrogate followed by anything else) is malformed. In a certificate this is rule 1:
REJECTED. In a statement list it makes the list unusable: exit code 3. Raw (unescaped) bytes must be valid UTF-8, as
in rev 3; UTF-8 cannot encode a surrogate, so a raw surrogate is invalid UTF-8.

## 2. Conditions between two numerals (amends rev 3 sections 4 and 5)

Rev 3's sentence "where rule 1 and a length limit both apply to one numeral, rule 1 decides" is extended to the
conditions of the REJECTED column that compare two numerals: `a ≤ b` (`vdc-hypothesis`) and `lo ≤ hi` (every
enclosure of a claim). Such a condition belongs to rule 1 and is decided as follows, for two numerals that are each
well formed (rev 3 section 2):
1. If both are at most 4000 characters long, it is decided by exact rational comparison.
2. Otherwise it is decided from the text whenever the text suffices: first by the signs (the sign of a numeral is that
   of its numerator: `-` with at least one nonzero digit is negative, all digits zero is zero, whatever the sign
   character); then, when both numerals are integers or finite decimals (rev 3 forms `-?D+` and `-?D+.D+`), by exact
   comparison of their magnitudes from the digits (leading zeros of the integer part and trailing zeros of the
   fractional part do not count).
3. Otherwise (at least one of the two numerals is a fraction, at least one is longer than 4000 characters, and the
   signs are equal and nonzero) the condition is undecided, and the certificate goes on to rule 2, where the length
   limit gives UNRESOLVED. Erratum of 2026-11-29 (before any implementation was integrated): revision 1 first said
   "a fraction longer than 4000 characters is involved", which left out a long integer or decimal against a short
   fraction; the Python implementer reported the gap, and the case is undecided as stated here.

A condition found false by step 1 or 2 is REJECTED. A condition on one numeral (`mu > 0`, `t > 0`, `t ≠ 0`, the sign
or zero test of rev 3 section 4) is always decided from the text, whatever its length (rev 3, unchanged).

## 3. The echoed kind (amends rev 3 section 5, verdict key `kind`)

The verdict's `kind` is the certificate's `kind` if that is one of the kinds of rev 3 section 4 (or of a later
section of this contract that adds a kind); otherwise it is `null`. An unknown kind is REJECTED, as in rev 3.

## 4. Computation failure after structural validation (amends rev 3 section 5, rule 2)

A certificate that passed rule 1 and whose computation the checker cannot complete for any reason of its own (an
arithmetic or printing limit of the implementation, an exhausted budget, an internal size limit) is rule 2:
UNRESOLVED, with a reason that says so. It is never REJECTED and never CERTIFIED. A malformed certificate is decided
by rule 1 before any computation starts, so this rule cannot hide a malformed input.

## 5. Transport limits (new)

| Limit | Value | Applies to | Outcome when exceeded |
|---|---|---|---|
| bytes of a certificate | 1 MiB = 1048576 bytes | every certificate the checker reads, from a file, standard input, a pipe or memory | transport error |
| bytes of a statement list | 8 MiB = 8388608 bytes | every statement list | transport error |
| nesting depth | 32 | certificate and statement list | certificate: REJECTED (rule 1); statement list: unusable, exit code 3 |
| reasons in a verdict | 64 | every verdict | the list is cut (below) |
| characters per reason | 512 | every reason | the reason is cut (below) |

**Reading.** An implementation reads at most limit + 1 bytes from any source and stops reading as soon as it holds
limit + 1 bytes. Exactly limit bytes are within the limit. If the source yields limit + 1 bytes, that is a transport
error; no byte of the input is parsed, no hash is printed, and the input is not read further (a pipe or a device that
never ends is therefore safe). An input handed over in memory (the library interfaces) is measured before any
parsing; one longer than the limit is a transport error. A read that fails (a missing file, a permission error, a
directory, an I/O error) is a transport error as well, as in rev 3.

**Transport error.** On the command line: exit code 3, a message on standard error, nothing on standard output, for
both `check` and `make` (rev 3's exit code 3, with two new causes). In a library: an error value or exception
distinct from every verdict; a library never turns a transport error into REJECTED or UNRESOLVED, and never returns a
verdict for bytes it did not read completely. A transport error is not a verdict on the certificate: it says only
that the checker did not examine it.

**Depth.** The top-level value has depth 1; each array or object nested inside a value of depth k has depth k + 1;
scalars add nothing. A parser stops as soon as it meets an opening bracket at depth 33, before building any value
for it. Every valid certificate of the four kinds of rev 3 has depth at most 4 (certificate, `inputs`, `phase`, a phase term), so the limit rejects nothing valid.

**Reasons.** If a checker has more than 64 reasons, the verdict holds its first 63, in the checker's order, followed by
one reason that says how many further reasons were omitted. A reason longer than 512 characters is cut to its first
511 characters followed by `…` (one character). Lengths count Unicode scalar values. These two rules bound a verdict:
every other key of a verdict has bounded size already (enclosures are printed with at most 80 digits, the kind is
`null` or a known kind, hashes have 64 characters).

## 6. Formats

A checker of version 0.2 accepts certificates of format `"oscint-certificate/0.1"` and `"oscint-certificate/0.2"`;
for the four kinds of rev 3 the two formats have identical schemas and identical verdicts. `make` writes format
`"oscint-certificate/0.2"`. Verdicts have format `"oscint-verdict/0.2"` and exactly the keys of rev 3 section 5. A
kind added later by this contract may require format 0.2.

## 7. Controls required of an implementation

Each amendment comes with tests in each implementation and with cases in the differential corpus
(`python/tests/differential.py`) that carry an **expected status** written from this page. The differential fails if
either implementation disagrees with the expected status, whether or not the two implementations agree with each
other; agreement of the two is checked as well, but it is never the only check. The two cases that disagreed under rev
3 (a lone surrogate in `producer`; `a > b` and `lo > hi` between integer or decimal numerals longer than 4000
characters) are permanent cases of the corpus. Transport limits are tested at limit and at limit + 1 bytes, from a
file, from standard input and from memory, and with a source that never ends (a pipe fed for longer than the limit).

## A. Differences from version 0.1 revision 3

A certificate within the limits of section 5 whose content is not covered by the rows below gets, from a 0.2 checker,
the same status and exit code as rev 3 prescribes. The rows are the complete list of differences.

| Input | Rev 3 | Version 0.2 |
|---|---|---|
| a lone surrogate escape in any string | unspecified (Python 0.2.2: CERTIFIED when in `producer`; Rust 0.2.1: REJECTED) | REJECTED; in a statement list exit code 3 (section 1) |
| `a > b` or `lo > hi` between two numerals longer than 4000 characters | unspecified (Python 0.2.2: decided from the text for integers and decimals; Rust 0.2.1: by signs, else UNRESOLVED) | section 2: REJECTED when decided false from the text, else UNRESOLVED |
| unknown kind | REJECTED, `kind` echoes the string | REJECTED, `kind` is `null` |
| a computation the checker cannot complete after rule 1 | unspecified (Python 0.2.1: REJECTED "malformed"; Python 0.2.2: UNRESOLVED) | UNRESOLVED (section 4) |
| a certificate of more than 1 MiB | a verdict (or exhaustion of memory or time) | transport error, exit code 3, no verdict |
| a statement list of more than 8 MiB | read in full | transport error, exit code 3 |
| nesting deeper than 32 | REJECTED (or a crash in some versions) | REJECTED without building the deep value; statement list: exit code 3 |
| more than 64 reasons, or a reason longer than 512 characters | all printed | cut (section 5) |
| format strings | certificate 0.1 only; verdict `oscint-verdict/0.1` | certificate 0.1 or 0.2; verdict `oscint-verdict/0.2` |

A consumer that relied on rev 3 changes only where it reads the verdict's format string, an unknown kind's echo, or
exit code 3 for an oversized input.
