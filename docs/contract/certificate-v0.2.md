<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# The certificate contract, version 0.2, revision 2 (experimental)

Version 0.2 is version 0.1 revision 3 (`docs/contract/certificate-v0.md`, "rev 3" below) with the amendments of this
page, adopted by the owner on 2026-11-29 (`docs/decisions/2026-11-29-certificate-open-questions.md`, all five
recommendations approved). Everything in rev 3 that this page does not amend holds unchanged: the trust boundary, the
numerals, the four kinds and their tables, the verdict keys, the rules and their order, the exit codes, the
conformance margin. Version 0.2 is experimental like 0.1: it is frozen as version 1 only after consumers from two
different domains have used it (`docs/ROADMAP.md`, item I5). Section A lists every behaviour that differs from rev 3.

Implementations: Python `oscint_cert` 0.3.0 and Rust `oscint-cert` 0.3.0 implement revision 1 (sections 1 to 7);
version 0.4.0 of both also implements section 8 (revision 2, 2026-11-29: the kind `hop-entry`, gated). Python 0.2.2 and Rust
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
section of this contract that is in force and adds a kind); otherwise it is `null`. An unknown kind is REJECTED, as in
rev 3. Erratum of 2026-11-29 (engineering review, finding L-2): a text that is not a JSON value under this page
(invalid UTF-8, a lone surrogate anywhere, nesting deeper than 32, a duplicate key, a grammar error) is a certificate
whose kind could not be read: `kind` is `null`, whatever the text contains.

## 4. Computation failure after structural validation (amends rev 3 section 5, rule 2)

A certificate that passed rule 1 and whose computation the checker cannot complete for any reason of its own (an
arithmetic or printing limit of the implementation, an exhausted budget, an internal size limit) is rule 2:
UNRESOLVED, with a reason that says so. It is never REJECTED and never CERTIFIED. A malformed certificate is decided
by rule 1 before any computation starts, so this rule cannot hide a malformed input. Erratum of 2026-11-29
(engineering review, finding L-7): an internal failure of the checker outside the computation (a panic or an uncaught
exception during validation, which is a defect of the checker) must not give CERTIFIED or REJECTED either; it gives
UNRESOLVED with a reason that names an internal failure.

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
511 characters followed by `…` (one character). Lengths count Unicode scalar values. With these two rules, the kind
(`null` or a known kind) and the hashes (64 characters), the size of a verdict is bounded except for `recomputed` and
`detail`, whose size is bounded by each implementation's computation budget: the Python reference prints at most 80
digits, the Rust implementation prints exact rationals (a denominator of 3613 digits was observed for a 100-character
input; erratum of 2026-11-29, finding L-8: an earlier version of this sentence said "at most 80 digits" for every
implementation).

**Statement lists** (erratum of 2026-11-29, finding L-1). A statement list is unusable (exit 3) unless its
`statements` is an array of objects, and unless every JSON number anywhere in it is an integer of at most 300 digits
written without a fraction or an exponent. (Rev 3 did not say this, and the two implementations differed on
`"statements": ""` and on numbers outside the double-precision range.)

**Time** (wording correction of 2026-11-30, owner decision 8 of 2026-11-30). The limits above bound bytes and memory, not
time. "A pipe or a device that never ends is therefore safe" (paragraph "Reading") holds for a source that keeps
sending bytes: the reader stops after limit + 1 of them. A source that sends fewer than limit + 1 bytes and never
signals the end of input (a stalled pipe, a FIFO with no writer, a network stream that stops) blocks either checker
indefinitely; this was reproduced on both implementations in session 20. No behaviour changes: a deadline is the
caller's, outside the checker (a worker process with a time limit and a memory limit), and a worker that runs out
of time or memory is a failure of the worker, never a verdict: not REJECTED, not UNRESOLVED.

**Standard input** (known difference, finding L-3). A closed standard input is a read failure, so a transport error.
The Rust runtime reopens a closed descriptor 0 on `/dev/null` before the program starts, so the Rust checker reads 0
bytes there and answers REJECTED (an empty certificate). Neither answer is CERTIFIED; the difference is recorded, not
removed.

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

## 8. The kind `hop-entry` (revision 2; experimental and gated)

Drafted before the freeze of the statement it cites, so that the blind reviewers of batch PRP could check that HOP-E
covers what a checker of this kind computes (they found that it does: `review/2026-11-29-PRP-preproof-answers.md`);
in force from revision 2, after two independent implementations reported the points settled in "Revision 2" at the
end of this section. Certificates of this kind must have format `oscint-certificate/0.2`.
It cites statement HOP-E (`OscInt.Statements.HopEntryStatement`, `OscInt/Statements/FiniteRangePropagation.lean`,
`docs/statements.md` "Batch PRP"): for a Hermitian finite-range hopping with rational coefficients and a rational time
t, the amplitude `u(t, x)` of the solution of `u′ = iHu` on `ℓ²(ℤ^d)` started at the unit vector at the source y.

**Gate.** Until the owner decides `docs/design/2026-11-29-acceptance-provenance.md` and HOP-E has passed the whole
acceptance protocol (post-proof and claims reviews answered and stamped, an isolated replay record), a checker never
answers CERTIFIED for `hop-entry`: where rules 1 to 5 would give CERTIFIED, the verdict is UNRESOLVED with a reason
that names the gate. Every other outcome (REJECTED, UNRESOLVED for range or budget) is as specified below, so
producers and consumers can be built and tested against it now. Lifting the gate is a later revision of this page.

**Inputs** (exactly these keys):

| Key | Content | REJECTED | UNRESOLVED |
|---|---|---|---|
| `d` | JSON integer, the dimension | d < 0 | d > 4 (and see the conformance envelope, revision 2, item 4) |
| `hops` | array of objects with exactly the keys `z` (array of d JSON integers), `re`, `im` (rationals) | a `z` of the wrong length; two entries with one `z`; a hop list that is not Hermitian (below) | more than 64 entries; a coordinate of a `z` with modulus above 1000 |
| `t` | rational, the time | | (numeral limits of section 2 of rev 3) |
| `degree` | JSON integer N, the order of the Taylor polynomial | N < 0 | N > 256 |
| `source`, `target` | arrays of d JSON integers, the sites y and x | wrong length | a coordinate with modulus above 10⁶ |
| `domain` | the object `{"type": "infinite"}` | anything else (open and periodic boxes are not defined in this revision) | |
| `digits` | JSON integer, the decimal precision of the modulus enclosure | outside 1…100 | |

*Hermitian:* for every entry with offset z and coefficient `h = re + i·im` there is an entry with offset −z and
coefficient `conj h`; an entry with `z = 0` has `im = 0`. Entries with coefficient 0 are allowed (and needed when the
support is not symmetric). The order of entries is free. A checker also applies a budget of its own to the work of the
recurrence (the number of sites times hops times N); beyond it: UNRESOLVED (rule 2). Which inputs every conforming
checker must decide is the conformance envelope of revision 2, item 4.

**Claim:** an object with exactly the keys `re`, `im`, `amplitude`, `probability`, each an enclosure.

**The checker's enclosure** (exact rational arithmetic; the notation of HOP-E). D is the least common multiple of the
denominators of all `re` and `im` (1 for no hops), `c(z) = D·h(z)` (Gaussian integers), `t = a/b` in lowest terms with
`b > 0`; `A_N(x)` by the recurrence of PROP-R, `P = A_N(x)/((bD)^N N!)` exactly; `M' = Σ (|re| + |im|)` over the
entries; `r = (|t| M')^{N+1}/(N+1)!` exactly. Rational `L ≤ |P| ≤ U` with `U − L ≤ 2·10^(−digits)` by an integer
square root, rounded outward. The enclosures: `re ∈ [Re P − r, Re P + r]`, `im ∈ [Im P − r, Im P + r]`, amplitude
`∈ [max(0, L − r), min(1, U + r)]`, probability `∈ [max(0, L − r)², min(1, U + r)²]`. HOP-E says that the true values
lie in these intervals; using L and U in place of |P| only widens them (wording corrected in revision 2, finding F2
of the PRP pre-proof review).

**Rule 4 for this kind:** each of the four claimed enclosures is compared with the checker's. If one is disjoint from
the checker's: REJECTED (the true value lies in the checker's enclosure, so the claim is false). If every claimed
enclosure contains the checker's: go on. Otherwise the checker recomputes the modulus with `2·digits + 10` digits
(capped at 210) and compares again; still neither: UNRESOLVED. A claim of zero width is accepted only if the
checker's enclosure is that point.

**Assumptions** (in this order): `single-site-datum-zd` (the initial datum is the unit vector at `source` on the
infinite lattice ℤ^d; a device is finite; modelling assumption), `sign-convention` (the equation is `u′ = iHu` with
`(Hg)(x) = Σ h(z) g(x − z)`; a physical Hamiltonian `i ψ′ = H_phys ψ` corresponds to `h = −h_phys`, and time is in the
units of the coefficients; modelling assumption).

**What a CERTIFIED verdict will mean, once the gate is lifted, and no more:** HOP-E is machine-checked as stated and
accepted; the four claimed enclosures contain the checker's own enclosures of the four quantities, for the infinite
lattice and this sign convention. It says nothing about a finite device, a measured system, matrix-valued hopping, a
different datum, or the time at which the amplitude is largest. The correctness of the checker's code is tested, not
proved (rung L1/L2): ASSUMED(L4, a proof of the checkers' arithmetic is not planned, lead).

**Revision 2** (2026-11-29; both implementers reported items 4 and 5 independently):
1. The section is in force for checkers from 0.4.0; the kind is echoed (section 3); the gate stays.
2. The gate applies after rule 5. With a statement list where HOP-E has no proof, rule 5 already gives UNRESOLVED
   and its reason is reported; the gate's reason is reported where rules 1 to 5 would otherwise certify.
3. `re`, `im` and `t` are input numerals (rev 3: more than 100 characters is UNRESOLVED). The Hermitian condition
   between two numerals is decided as a section-2 condition (exactly when both have at most 4000 characters;
   otherwise from the text where it suffices; otherwise UNRESOLVED by the length limit).
4. Conformance envelope (corrected before implementation; the session log and the PRP post-proof answers record it): every conforming checker decides, by
   exact arithmetic, every input with at most 16 entries, N ≤ 32, at most 2000 sites in R_N(y), and with the least
   common denominator D of the reduced coefficients, the reduced time's numerator and denominator, and every reduced
   coefficient numerator at most 10⁶ in modulus; beyond, a checker may answer UNRESOLVED by its own budget. No
   approximate or fixed-point evaluation is part of this revision. (Revision 1 did not bound the coefficients. A
   first form of this item, 64 entries, N ≤ 64, 10⁴ sites and numerals of 20 characters, was withdrawn on 2026-11-29
   after the Python implementer measured up to about 10⁴ s of exact arithmetic inside it; the Rust implementer's
   measurement agreed.)
5. The producer writes the checker's enclosure rounded outward to `digits` decimal places (each lower end down and
   each upper end up to a multiple of 10^(−digits), written as a finite decimal, or as an integer when it is one), so
   a claim fits the numeral limit for every input in the envelope; a zero-width claim only when the enclosure is that
   point. (Revision 1's "exactly the checker's enclosure" can need numerals over 4000 characters.)
6. The `re` and `im` enclosures are exact and do not depend on `digits`; only the modulus and probability enclosures
   do. A claimed `re` or `im` enclosure that neither contains nor is disjoint from the checker's is UNRESOLVED.
7. `recomputed` for this kind: an object with the four enclosures; its printing is the implementation's.
8. D: HOP-E holds for every common denominator; implementations use the least common multiple of the reduced
   denominators (P and r do not depend on the choice).

## 9. Evidence (2026-11-29)

- **Python `oscint_cert` 0.3.0** (fresh-context agent, the contract pages and the Python source only): 108 tests
  (`python/tests/test_cert.py`, `test_api.py`, `test_contract_v02.py`), normal and `-O`, all 108 with python-flint 0.9.0;
  on 0.2.2 the combined suite gives 33 failures and 10 errors (43 failing tests; 8 of the 48 new tests pass there,
  corrected after the engineering review, finding L-6), among them an endless pipe that 0.2.2 reads until memory runs
  out. `PinnedRegistry` is made only from hashed bytes (finding E-6); the engineering review then found two public
  paths around it (findings M-1, M-2), answered in `review/2026-11-29-contract-v02-review-answers.md`.
- **Rust `oscint-cert` 0.3.0** (fresh-context agent, the contract pages and the Rust source only): 130 tests on rustc
  1.97.0 and 1.79.0; 10 of the 12 new command-line tests fail on 0.2.1 (it read 1 GiB from an endless pipe). Five ways for
  safe code in another crate to forge a verdict in 0.2.1 are closed (`rust/oscint-cert/tests/trust_boundary.md`).
- **Differential** (`python/tests/differential-2026-11-29-contract-v02.txt`): 1500 certificates, 0 disagreements, 993
  expected statuses all met, 28 command-line cases and 8 cross make/check pairs as specified. The same corpus on Python
  0.2.2 and Rust 0.2.1 fails (exit 1), also where the two old checkers agree (every verdict's format).
- **Second round** (after the engineering review, `review/2026-11-29-contract-v02-review-answers.md`): Python 131 tests,
  Rust 138 tests; differential 1504 certificates, 0 disagreements, 997 expected statuses, 34 command-line cases
  (`python/tests/differential-2026-11-29-contract-v02-round2.txt`).
- **The kind `hop-entry`, version 0.4.0** (section 8, revision 2; the same two implementers, from this page and the
  frozen statement text): Python 170 tests (first given here as 175, a counting error found on a rerun:
  `python -m unittest` runs 170 at 9cbe4e4 and after), Rust 156 tests (stable and 1.79), each with an independent
  oracle in its tests and mutants of its own code; the corners of the conformance envelope decided by exact arithmetic in under
  0.5 s each in both; differential 1562 certificates, 0 disagreements, 1055 expected statuses, 20 gated cross checks
  as specified (`python/tests/differential-2026-11-29-hop-entry.txt`). Its hop-entry cases are inside the
  conformance envelope or beyond a limit of the input table (degree 257, d = 5), and none reaches a budget. Beyond the
  envelope the two checkers' budgets differ, and so can their statuses, in both directions (UNRESOLVED from one,
  REJECTED from the other; finding L1 of `review/2026-11-29-hop-entry-repb-review-answers.md`), which item 4 of
  revision 2 permits.
- One erratum during implementation (section 2, step 3), reported by the Python implementer. Both implementations are
  by AI agents of one model family: independent in code, not in kind. Neither checker is proved correct.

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
exit code 3 for an oversized input. Section 8 (`hop-entry`, revision 2) adds a fifth kind, gated, and changes no verdict of the four kinds of rev 3; the
errata of sections 3, 4 and 5 (2026-11-29, after the engineering review) add the rows: a text that is not a JSON value
echoes `kind` null; an internal failure outside the computation is UNRESOLVED; a statement list whose `statements` is
not an array, or that holds a number other than an integer of at most 300 digits, is unusable (exit 3).
