<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->
# oscint_cert (experimental, version 0.5.0; not released, not published)

OscInt is a Lean 4 library of machine-checked estimates for oscillatory integrals; a *statement* is one of its frozen,
proved propositions. This package evaluates a few of those statements at given numbers and writes the result as a
*certificate*; its `check` command is the one program that may call a certificate CERTIFIED. The contract, with every
definition, is `docs/contract/certificate-v0.md` (version 0.1, revision 3) with the amendments of
`docs/contract/certificate-v0.2.md` (version 0.2, revision 1), which version 0.3.0 implemented; version 0.4.0
adds the gated kind `hop-entry` of that page's section 8, as decided for revision 2 (below); version 0.5.0 adds the
opt-in strict format `oscint-certificate/0.3` of `docs/contract/certificate-v0.3.md` (version 0.3, revision 1: a
pinned statement list and a pinned acceptance manifest; last section below). Standard library only. The metadata
declares Python 3.11 or later. On 2026-12-02 the package was found not to import under Python 3.11.18 (keyword
arguments to `reprlib.Repr` in `oscint_cert/rational.py`, which need 3.12); it was fixed the same day with a
regression test, and the CI test line then passed under 3.11.18 and 3.13.18 (531 tests each, and again with `-O`
under 3.13.18). A checkout older than that fix needs Python 3.12 or later.

```bash
cd python
python3 -m oscint_cert kinds
python3 -m oscint_cert make lattice-envelope --inputs '{"d": 1, "t": "2"}' --statements ../stamps/statements.json > cert.json
python3 -m oscint_cert check cert.json --statements ../stamps/statements.json \
  --expect-statements-sha256 "$(sha256sum ../stamps/statements.json | cut -d' ' -f1)"
python3 -m unittest -v tests.test_cert tests.test_api tests.test_contract_v02 tests.test_review_round2 \
  tests.test_hop_entry tests.test_contract_v03   # or isolated: python3 -I -m unittest (also -O)
# (the Arb tests in tests.test_cert need python-flint)
```

A verdict is only as good as the statement list given to `check`. The line above pins the list to the copy in this
checkout; someone who received a certificate and a verdict from elsewhere pins it to the hash in the release notes of
the release they trust. The verdict records the hash (`statements_sha256`), whether it was pinned
(`statements_pinned`) and the hash of the certificate it is about (`certificate_sha256`).

Numbers go in as strings holding exact rationals (`"7/2"`, `"0.25"`) and come out as enclosures `{"lo", "hi"}` whose
ends are fractions such as `"16849268938195967658308169841/500000000000000000000000000000"`; convert them with exact
rational arithmetic (Python: `fractions.Fraction(text)`). `--digits` (10 to 200, default 30) sets the working
precision of `make` and `check`; use the same value for both.

## Contract 0.2 (new in 0.3.0)

- **Formats.** `check` accepts certificates of format `oscint-certificate/0.1` and `oscint-certificate/0.2` (for the
  four kinds the two have the same schema and the same verdicts); `make` writes `oscint-certificate/0.2`; verdicts
  have format `oscint-verdict/0.2`, with the same keys as before.
- **Limits.** A certificate may have at most 1 MiB (1048576 bytes), a statement list at most 8 MiB (8388608 bytes).
  The checker reads at most one byte more than the limit from a file, a pipe, a device or standard input and then
  stops, so a source that keeps producing bytes (`/dev/zero`, an endless pipe) cannot exhaust its memory and ends at
  once. The limit bounds bytes, not time: a source that stalls (a pipe whose writer neither writes nor closes, a FIFO
  with no writer) blocks the read and the checker waits (observed 2026-11-30 for both checkers, each stopped by a
  5-second `timeout`). For untrusted input pass a finite regular file or bytes in memory, and impose a deadline from
  outside the checker (`timeout`, a supervised worker process). More is a *transport error*: exit code 3,
  a message on standard error, nothing on standard output (no verdict, no hash), for `check` and `make` alike. A
  file that cannot be read is a transport error too. Nesting deeper than 32 (the top-level value has depth 1) is
  refused on the text, before the JSON parser builds anything: a REJECTED verdict for a certificate, exit code 3 for
  a statement list. A verdict holds at most 64 reasons (beyond that, the first 63 and one that counts the rest) of at
  most 512 characters each (a longer one is cut to 511 and `…`).
- **Strings.** Every string and key, also `producer`, must be a sequence of Unicode scalar values: a lone surrogate
  escape such as `"\ud800"` (or a reversed pair) makes a certificate REJECTED and a statement list unusable (exit
  code 3). A proper pair such as `"\ud83d\ude00"` is fine.
- **Two numerals.** `a ≤ b` and `lo ≤ hi` are decided exactly when both numerals have at most 4000 characters;
  otherwise from the text (signs, then the digits of integers and decimals); when a fraction is involved and the
  signs are equal and nonzero, the condition is undecided and the length limit gives UNRESOLVED.
- **Unknown kind, or not a JSON value.** An unknown kind is REJECTED, and the verdict's `kind` is `null` (it was the
  string before); so is a text that is not a JSON value under contract 0.2 (invalid UTF-8, a lone surrogate
  anywhere, depth over 32, a duplicate key, a grammar error), whatever kind it names.
- **A computation the checker cannot complete** after the certificate passed rule 1 (a limit of the checker, an
  exhausted budget) is UNRESOLVED with a reason that says so; an internal failure of the checker anywhere else
  after parsing (a defect of the checker) is UNRESOLVED with a reason that names an internal failure. Neither is
  ever REJECTED or CERTIFIED.
- **Statement lists** are unusable (exit code 3) unless `statements` is an array of objects and every number in the
  list is an integer of at most 300 digits written without a fraction or an exponent.
- **The hypothesis of `vdc-hypothesis`.** When the bisection runs out of budget, the checker also evaluates the
  derivative at the end points and on a grid, and narrows a certified sign change to a point where the hypothesis is
  certified to fail; it can only turn UNRESOLVED into REJECTED with an exhibited point, never touch a PASS.

## From Python (experimental, 0.3.0)

`oscint_cert.api` (also exported from `oscint_cert`) is a typed veneer over the same checking function as `check`:
a `CheckResult` holds exactly the verdict the command line prints for the same bytes, list, pin and precision.

```python
import oscint_cert as oc
reg = oc.PinnedRegistry.from_file("../stamps/statements.json", expected_sha256="<hex from the release notes>")
raw = oc.make_certificate("lattice-envelope", {"d": 1, "t": "2"}, reg)   # an untrusted producer
res = oc.verify_bytes(raw, reg)
res.status, res.exit_code, res.statements_pinned   # ("CERTIFIED", 0, True); res.verdict is the full verdict
```

`if res:` raises TypeError on purpose: compare `res.status`. A statement list that is unusable or has the wrong
hash raises `RegistryError` (the command line's exit code 3); a certificate with bad content is a REJECTED result,
not an exception. `make_certificate` refuses Python floats (`FloatInputError`). Installed as a package, the command
line is also available as `oscint-cert`, with the same arguments and exit codes as `python3 -m oscint_cert`.

A transport error is an exception of its own type, `TransportError`, never a verdict: `verify_bytes` measures the
bytes (also a `bytearray` or `memoryview`) before anything is parsed or hashed and raises it above 1 MiB;
`verify_file` reads at most 1 MiB + 1 bytes and raises it for a longer or unreadable file (in 0.2.2 an unreadable
file raised `UsageError`). For a statement list it is a `RegistryTransportError`, which is both a `TransportError`
and a `RegistryError`. All of these are `OscIntError`s, the command line's exit code 3.

**What a `PinnedRegistry` guarantees, and what it does not.** A registry is made only by `PinnedRegistry.from_bytes`
or `.from_file`, which validate and hash the bytes they are given. It holds nothing but those bytes and the expected
hash; its entries and `sha256` are derived from the bytes it holds, which are hashed again, and checked against the
expected hash, every time it is used. Calling the class (`PinnedRegistry(sha256=..., _statements=...)`, the way
finding E-6 of the earlier review obtained a pinned CERTIFIED over an altered list in 0.2.2) raises TypeError, and so
do `dataclasses.replace`, `copy.replace` and subclassing; assigning or deleting an attribute raises
`dataclasses.FrozenInstanceError`; `copy.copy` and `copy.deepcopy` return the same immutable object; entries are
read-only at every depth. Unpickling re-parses and re-hashes the pickled bytes (`from_bytes` on the pickled bytes and
the pickled expected hash), and a pickle is data you must trust like any other input: a pickle edited in the bytes
only gives a `RegistryError` if it was pinned, or an unpinned registry with the hash of the edited bytes, but a pickle
edited in both the bytes and the stored expected hash gives a pinned registry over the edited bytes (just as
`from_bytes` would with those two values; unpickling untrusted data is unsafe in Python anyway).

That is a guard against accidental and ordinary misuse, not a security boundary. Python has no access control, and
code running in the same process is outside the boundary: `object.__setattr__(reg, "_expected", reg.sha256)` pins an
unpinned registry, replacing `_raw` changes the list (the hash reported is then that of the new bytes), and such code
can equally rebind the module's functions, edit its private cache of parsed lists or replace the checker altogether
(a test shows one such edit succeeding). A verdict is worth what the process that computed it is worth; for a verdict
others rely on, run the command line in a process you control, with `--expect-statements-sha256`.

`CheckResult` is guarded the same way (finding M-2): it is made only by `verify_bytes` / `verify_file`, holds only the
verdict's text and parses every field from it, and cannot be constructed, replaced, subclassed or pickled. The
lower-level `oscint_cert.cert.check_bytes(raw, statement_list, *, digits=30, expected_sha256=None)` returns the
verdict as a dict; it takes the statement list's bytes (or a `PinnedRegistry`) and hashes them itself (finding M-1:
in the first 0.3.0 draft it took a mapping, a hash and a pin flag from the caller, which let ordinary code obtain a
pinned CERTIFIED with the genuine hash over a made-up list). No public function takes a statement mapping together
with a hash or a pin flag; the functions that do are internal (`_check`, `_check_bytes`).

## A worked example: your own phase

Is `|ω″| ≥ 4/5` on `[−1/2, 1/2]` for `ω(k) = cos k`, and what does the machine-checked second-derivative bound give
for `|∫_{−1/2}^{1/2} e^{i(100·ω(k) + ξk)} dk|`, every real ξ?

```bash
python3 -m oscint_cert make vdc-hypothesis --statements ../stamps/statements.json \
  --inputs '{"phase": [{"amp": "1", "freq": 1, "fn": "cos"}], "order": 2, "a": "-1/2", "b": "1/2", "mu": "4/5", "t": "100"}' > cert.json
python3 -m oscint_cert check cert.json --statements ../stamps/statements.json
```

`check` answers CERTIFIED (exit code 0) with `"hypothesis": {"status": "PASS", …}` and a `recomputed` enclosure of
`8·80^{−1/2} = 0.8944…`. That is below the trivial bound `b − a = 1`, so here the statement says something.

With `"mu": "9/10"` the hypothesis is false (`|ω″(k)| = cos k` is 0.8776 at the ends). `make` then writes no
certificate: it exits with code 3 and names a point on standard error (`"point": "15/32"`). To see the checker refuse
a false certificate, change `"4/5"` to `"9/10"` by hand in `cert.json` and run `check` again: REJECTED, exit code 1,
with the same point under `hypothesis`.

## What the kinds mean

| Kind | Quantity | Read it as |
|---|---|---|
| `bessel-j` | `J_n(x)` | a certified Bessel value; no statement involved |
| `lattice-population` | `J_n(2t)²` | the probability at site n at time t, one excitation started at site 0 of an infinite chain, time in units of ħ/(hopping amplitude) |
| `lattice-envelope` | `min{1, (C*/2π)^d (2\|t\|)^{−d/3}}` | a bound for the **amplitude** at every site of ℤ^d for a datum of ℓ¹ norm 1; the probability is bounded by its square |
| `vdc-hypothesis` | `(5·2^{k−1} − 2)(t·mu)^{−1/k}` | a bound for `\|∫_a^b e^{i(tω(k) + ξk)} dk\|` once `\|ω^{(k)}\| ≥ mu` on [a, b] has been certified |
| `hop-entry` (gated, never CERTIFIED) | `u(t, x)` for `u′ = iHu` on ℤ^d, `u(0) = δ_y` | enclosures of the real part, imaginary part, amplitude and probability at the site x, for a Hermitian finite-range hopping with rational coefficients; see below |

## The gated kind `hop-entry` (new in 0.4.0)

Contract 0.2, section 8, in force from its revision 2 (decided 2026-11-29, `docs/contract/certificate-v0.2.md`), and
statement HOP-E (`OscInt.Statements.HopEntryStatement`). HOP-E is frozen, proved in Lean (`proved_by`
`OscInt.API.hopEntry` in the shipped statement list since the proofs commit of 2026-11-29) and machine-checked as
stated by the replay of c9a7bda (`docs/replay/2026-11-29-session18-PRP-verify-all.txt`). Lifting the gate is the
owner's decision, open together with the design of acceptance provenance; this version does not lift it. **The kind
is gated**: where
rules 1 to 5 would give CERTIFIED, `check`
answers UNRESOLVED (exit code 2) with the reason `hop-entry is gated (contract 0.2, section 8): the owner has not
lifted the gate`. The gate is a constant in the code (applied twice: in the check of the kind, and again wherever a
verdict is built), not an option; lifting it needs a later revision of the contract and a new version of this package.
The gate applies after rule 5: with a statement list in which HOP-E has no proof, rule 5 already gives UNRESOLVED and
its reason (no machine-checked proof) is the one reported; with the shipped statement list, where HOP-E has a proof,
rules 1 to 5 pass for a correct certificate and **the gate alone** keeps it from CERTIFIED. Every other outcome is as
specified: REJECTED for malformed inputs (also format `oscint-certificate/0.1`, a hop list that is not exactly
Hermitian, two entries with one offset, a domain other than `{"type": "infinite"}`, `digits` outside 1…100, a
statement that does not match the list) and for a claim disjoint from the checker's enclosure in any of its four keys;
UNRESOLVED for the UNRESOLVED column of section 8 and beyond the checker's budget.

```bash
python3 -m oscint_cert make hop-entry --statements ../stamps/statements.json --inputs '{"d": 1,
  "hops": [{"z": [1], "re": "1/2", "im": "1/3"}, {"z": [-1], "re": "1/2", "im": "-1/3"}],
  "t": "-3/4", "degree": 12, "source": [0], "target": [1], "domain": {"type": "infinite"}, "digits": 20}' > hop.json
python3 -m oscint_cert check hop.json --statements ../stamps/statements.json    # UNRESOLVED, exit code 2
```

`make` writes the certificate (exit code 0) and says on standard error that `check` will answer UNRESOLVED. Its
claim is the checker's own enclosure rounded outward to `digits` decimal places (each lower end down, each upper end
up, to a multiple of 10^−digits, written as the shortest finite decimal, or as an integer when it is one); it has
zero width only where the enclosure is that point. The enclosure: `re`, `im` within `r` of the real and imaginary
parts of `P = A_N(x)/((bD)^N N!)`, the Taylor polynomial of order N (statement PROP-R's Gaussian-integer recurrence),
exact and independent of `digits`; `amplitude` and `probability` from an outward integer-square-root enclosure of
`|P|` at `digits` decimal digits; `r = (|t| M′)^{N+1}/(N+1)!`, `M′ = Σ (|re| + |im|)`; D the least common multiple
of the reduced denominators. The `--digits` option does not apply to this kind: its precision is the certificate's
`digits` (the checker recomputes once at `2·digits + 10`, at most 210).

**Choosing degree and time.** Section 8 caps the degree at **256**. Above it,
`make` exits 3 without a certificate. A well-formed certificate with a larger
degree reaches a range refusal in `check` (UNRESOLVED, exit 2). Within the
cap, a budget refusal and the activation gate can also give exit 2. Inspect
the reasons. The smaller degree 32 in the conformance envelope below has a
different role.

For a requested absolute **full width** w in each of `re` and `im`, with
0 < w < 2, put β = |t| M′. Ignoring budgets and decimal rendering, some
degree in 0…256 meets the target exactly when **2 β²⁵⁷ ≤ w · 257!**.
Indeed, successive positive terms βᵐ/m! have decreasing ratios β/(m+1),
so the minimum for m = 1…257 is at an endpoint. If m = 1 works then β < 1
and m = 257 works too. At β = 0 the radius vanishes at every degree.

| w | Maximum β between | Maximum absolute time for M′ = 10/3 between |
|---|---|---|
| 10⁻⁶ | 90.649002 and 90.649003 | 27.194700 and 27.194701 |
| 10⁻¹² | 85.904660 and 85.904661 | 25.771398 and 25.771399 |
| 10⁻³⁰ | 73.110173 and 73.110174 | 21.933052 and 21.933053 |

Each lower endpoint works in the radius test and each upper endpoint fails.
For other positive M′ divide the β limits by M′. For M′ = 0 there is no
time limit from this test. These are limits of the specified enclosure.
Other methods, including the experimental [ring calculation](../experiments/ring-lab/README.md),
use different error bounds. Increasing `digits` only controls rounding.
With δ = `10^(-digits)` the component widths written by `make` lie in [2r, 2r + 2δ).
A tiny positive radius around zero still gives a printed width of 2δ.
Check the actual claims. The modulus and probability have their own bounds.

From `python/`, reproduce all six brackets with integers and try the degree
boundary on the [USER-SIM-1 generator](../docs/statements.md) at a different
time. Here the generator is the **negative** of the physical Hamiltonian in
the example's units. The site displacement is +1. The sign of time stays in
the evolution even though the radius uses its magnitude.

```bash
python3 -IBS - <<'PY'
from math import factorial
for q in (6, 12, 30):
    for a, b in ((1, 1), (10, 3)):
        lo, hi = 0, 100_000_000
        while hi - lo > 1:
            k = (lo + hi) // 2
            if 2 * 10**q * (a*k)**257 <= factorial(257) * (b*10**6)**257:
                lo = k
            else:
                hi = k
        print(q, a, b, lo, hi)  # limits in millionths
PY
hop_input() {
    printf '{"d":1,"hops":[{"z":[0],"re":"-1/3","im":"0"},{"z":[1],"re":"1","im":"-1/2"},{"z":[-1],"re":"1","im":"1/2"}],"t":"-20","source":[-2],"target":[-1],"domain":{"type":"infinite"},"degree":%s,"digits":45}\n' "$1"
}
python3 -B -m oscint_cert make hop-entry --statements ../stamps/statements.json --inputs "$(hop_input 256)"
python3 -B -m oscint_cert make hop-entry --statements ../stamps/statements.json --inputs "$(hop_input 257)"
```

Expect a certificate (exit 0, still gated) followed by a degree diagnostic
(exit 3). The example at degree 256 is outside the conformance envelope.

**The conformance envelope** (revision 2, item 4′): at most 16 entries, N ≤ 32, at most 2000 sites in `R_N(y)`, and D
(the least common multiple of the reduced coefficient denominators), the reduced time's numerator and denominator,
and every reduced coefficient numerator at most 10⁶ in modulus. `R_N(y)` is the reachable set of statement HOP-E
(`R_0 = {y}`, `R_{k+1} = R_k ∪ (R_k + S)`, S the offsets of every entry, also of those with coefficient 0); since
0.4.1 it is computed from the offsets before the recurrence (0.4.0 counted the live support of the recurrence, which
entries with coefficient 0 can keep far smaller). Every input in the envelope is decided, by exact arithmetic only
(there is no approximate evaluation path) and with no budget, and its claims stay far below the 4000-character
numeral limit (the radius has at most about 410 digits). Its corners take well under a second each on one machine
(4 virtual cores): 1D with 16 entries, N = 32 and 1921 sites, at D = 999983 or with coefficients and time 10⁶,
about 0.3 s for `make` and as much for `check`; 2D at N = 31 with 1985 sites 0.08 s; 3D at N = 10 and 4D at N = 6
below 0.03 s.
Beyond the envelope the checker uses the target-cone recurrence (the walks in full for the first `⌈N/2⌉` steps, then
only on the sites from which the target is reachable in the remaining steps; the same exact numbers) and may answer
UNRESOLVED by its budget: before the recurrence, when `ρ_⌊N/2⌋ · max(1, |S|) · max(1, N)` exceeds 2·10⁷, `ρ_j` the
number of sites within `j` live hops of the target (0.4.1 used `|R_N(y)|` here; the search that counts it makes at most
`(cap + 1)` times the number of live entries site additions, `cap` the budget divided by `|S| · N`); during it, more than 4·10⁶ site-hop products, each
weighted by the size of its two numbers in units of 2048 bits, or more than 4·10⁸ bits held.

**What a CERTIFIED verdict would mean once the gate is lifted, and no more:** that HOP-E is machine-checked as stated
and accepted, and that the four claimed enclosures contain the checker's own enclosures of `Re u(t, x)`, `Im u(t, x)`,
`|u(t, x)|` and `|u(t, x)|²` for the solution of `u′ = iHu`, `(Hg)(x) = Σ h(z) g(x − z)`, on the **infinite** lattice
ℤ^d started at the unit vector at `source` (assumptions `single-site-datum-zd` and `sign-convention`: a physical
Hamiltonian `i ψ′ = H_phys ψ` corresponds to `h = −h_phys`, and time is in the units of the coefficients). **What it
never means:** anything about a finite device, an open or periodic box, a measured system, matrix-valued
(multi-band) hopping, a different initial datum, or the time at which the amplitude is largest; and it is not a proof
of this code, which is tested (against an independent oracle written from the Lean definitions, hand-computed values
and mutants of the recurrence), not proved: ASSUMED(L4, a proof of the checkers' arithmetic is not planned, lead).

Exit codes: `check` 0 CERTIFIED, 1 REJECTED, 2 UNRESOLVED, each with a verdict on standard output; 3 for anything
that is not a verdict (command line, a transport error: an unreadable file, a certificate of more than 1 MiB or a
statement list of more than 8 MiB; an unusable or unexpected statement list), with a message on standard error and
nothing on standard output. `make`: 0 with a certificate, otherwise 3 with a message (also for a statement list of
more than 8 MiB). UNRESOLVED means the checker could not decide within its limits (contract,
section 4); it is never a rounded answer. The slowest inputs the limits allow (a Bessel argument near 400 written with
100 digits) took 32 s to 76 s in the lead's test; ordinary inputs take well under a second.

## Contract 0.3 (new in 0.5.0)

`docs/contract/certificate-v0.3.md`, revision 1 (frozen at 5494117), with its fixtures and expected-status matrix
(`docs/contract/fixtures-v0.3/`, `docs/contract/certificate-v0.3-fixtures.tsv`). Opt-in: certificates of formats
`oscint-certificate/0.1` and `/0.2`, checked without the new options, get exactly the verdicts, exit codes and verdict
keys of 0.4.1 (only `checker` names the new version).

- **Verdict format, from the certificate alone.** A 0.3 verdict (`oscint-verdict/0.3`) if and only if the bytes parse
  (strict JSON: UTF-8 without byte-order mark, Unicode scalar values, no duplicate member name after unescaping,
  depth at most 32, numbers of any size) to an object whose `format` is the string `oscint-certificate/0.3` after
  unescaping; a 0.2 verdict otherwise (an unknown format such as `/0.4` is REJECTED, never read as another version).
  There is no option that selects it. `hop-entry` takes formats 0.2 and 0.3 (0.1 is REJECTED).
- **Rules for format 0.3.** Rules 1 to 5 as in 0.2 (the 0.2 gate of `hop-entry` excepted), then: 6, the statement
  list must be pinned (`--expect-statements-sha256`), for every kind; 7, for a kind that cites a statement (all but
  `bessel-j`), a pinned acceptance manifest must list the cited statement with its exact (label, name, commitment,
  `proved_by`); 8, `hop-entry` only in a build whose activation constant is true. Each failing rule is UNRESOLVED.
- **The 0.3 verdict** has the keys of the 0.2 verdict and `accepted` (true, false, or null without a manifest, for
  `bessel-j`, when rule 1 decided, or after an internal failure), `acceptance_sha256` (the manifest's SHA-256 in lower
  case, or null), `acceptance_pinned` and `acceptance_subject` (the manifest's `subject_commit`, or null). `false`
  means only "not listed in the pinned manifest".
- **Trust inputs** (`check`): `--acceptance MANIFEST --expect-acceptance-sha256 HEX` (both or neither, and only with a
  pinned statement list) and `--require-format 0.3`. They are checked before the certificate is read, in the order of
  section 2: the list; the pair; the pin; the manifest read with the bound 8 MiB + 1; its SHA-256 (64 hexadecimal
  characters, either case); its schema (`oscint-acceptance/1`, section 3, strict: any defect anywhere, also in an
  entry no certificate cites); its `registry_sha256`; every entry against the list. With a manifest or
  `--require-format 0.3`, a certificate that does not parse to format 0.3 gives no verdict: so a certificate edited
  from 0.3 to 0.2 cannot obtain a legacy CERTIFIED from a consumer who pins acceptance. Every failure is exit code 3,
  nothing on standard output. The checker does not examine the manifest's evidence: that is the producer's
  `tools/acceptance.py check`, and the expected SHA-256 vouches for it; take it from a source you trust.
- **Command-line grammar.** Options in full (abbreviations are refused: `allow_abbrev=False`), as `--name value` or
  `--name=value`, each at most once (a repeated option is refused); an empty value counts as given; `-` is standard
  input only for the certificate of `check` (`--acceptance -` and `--statements -` name a file called `-`).
- **`make --contract 0.3`** (exactly `0.2`, the default, or `0.3`) writes the same certificate with format
  `oscint-certificate/0.3`; `check` certifies it only with a pinned list and, for a kind that cites a statement, a
  pinned manifest that lists it (and, for `hop-entry`, an activated build, which this version is not).
- **API.** `PinnedAcceptance.from_bytes(raw, expected_sha256, registry)` is the only way a manifest enters: it runs
  the checks above against a pinned `PinnedRegistry` (`UsageError` for `expected_sha256=None`, a registry that is not
  pinned, or arguments of the wrong type; `AcceptanceError`, a `TransportError`, for every other failure), holds the
  manifest's bytes and the registry's SHA-256 (`sha256`, `registry_sha256`), validates them again at every use, cannot
  be constructed otherwise, changed, subclassed or pickled. `verify_bytes` and `verify_file` take
  `acceptance=` and `require_format="0.3"` (a registry other than the one the acceptance was checked against, or an
  unpinned one, is a `UsageError`; a certificate that does not parse to format 0.3 with either is an
  `AcceptanceError`); `make_certificate` takes `contract_version="0.2"` or `"0.3"`. New constants:
  `CERT_FORMAT_03`, `VERDICT_FORMAT_03`, `api.ACCEPTANCE_LIMIT`.
- **Activation of `hop-entry` under 0.3** is the constant `HOP_ENTRY_ACTIVATED = False` in `oscint_cert/cert.py`; no
  option, API parameter, environment variable, certificate or manifest sets it, and turning it on is a separate change
  of both checkers on the owner's decision. The matrix rows that need it on run only through a private module of the
  tests (`tests/_activation.py`), which passes the value to the internal `cert._check_bytes`; their verdicts have
  `checker` ending in `+activation-test`. No activated package is built.

Tests: `tests/test_contract_v03.py` runs every row of the matrix through the API and through `python3 -I -m
oscint_cert check` (the two must agree), checks every fixture's SHA-256 (deriving the five large ones of
`DERIVED.txt` in a temporary directory), and holds the API-only and command-line-only cases of the page's section 9
and its mutation controls (copies of the package with one deliberate defect each, every one caught by its rows).

## Workflow facade (experimental)

`oscint_cert.model` and `oscint_cert.workflow` (packet ADOPT, milestone M1, first slice, with the decisions of its
review rounds 2 and 3; not released) put a typed, exact front end over the producer and the checker. They are
additive and may change or go away until accepted: no existing signature changes, nothing is exported from
`oscint_cert` (import the two modules by name), standard library only. There is no Rust counterpart yet.

```python
from oscint_cert import model as M, workflow as W
raw = open("../stamps/statements.json", "rb").read()
trust = W.TrustContext.from_bytes(raw, "<hex from the release notes>")      # PinnedRegistry.from_bytes inside
lap = M.from_physical_hamiltonian(1, [([1], "-1", "0"), ([-1], "-1", "0"), ([0], "2", "0")])  # H_phys = -Δ, h = Δ
req = W.prepare_entry(lap, [0], [3], "2", algorithm=W.ALGORITHM_LATTICE_ENVELOPE, degree=None,
                      boundary=M.Infinite())
out = W.execute_entry(req, trust)     # make_certificate, then verify_bytes on the identical bytes
type(out).__name__, out.status        # ("Verdict", "CERTIFIED")
W.write_capsule("run-1", out, req, trust)          # a new directory; never overwrites
W.verify_capsule("run-1", trust).consistent        # True: bound to its request, replayed, equal byte for byte
```

- **Model** (`oscint_cert.model`, frozen dataclasses with tuple fields, validated by every constructor and by
  `dataclasses.replace`). `ExactRational` from a numeral string of the contract, a built-in `int` or, explicitly, a
  `Fraction`; a `float`, a `bool` or a `Decimal` is refused (`InexactNumberError`). Three caps, in this order: a
  numeral given as text of more than 100 characters is refused before it is scanned or any integer is built; a
  numerator or denominator of more than 100 digits is refused by comparison, before it is converted to text (an `int`
  or a `Fraction` given by the caller is already built); and at construction a value whose canonical numeral has more
  than 100 characters is refused, since that is the contract's input budget and the producer would refuse it (so
  `"0."` and 98 digits, 198 characters once canonical, is refused with a message: give it in canonical form). `Site`:
  exactly d integers, 1 ≤ d ≤ 4. `InfiniteStencil`: unique offsets; every entry, also one with coefficient 0, needs
  its opposite with the conjugate coefficient, checked before anything uses the stencil; a missing opposite is
  refused, never completed, and no entry is pruned. `Infinite`, `Periodic` and `OpenBox` are distinct boundaries; the
  last two are refused (`UnsupportedBoundary`) before the producer, since no kind covers them, and `prepare_entry` has
  no default boundary. The sign is explicit: `InfiniteStencil.of`, the constructor and `dataclasses.replace` take h
  of `u′ = iHu` as given (`sign` "checker"); only `from_physical_hamiltonian` converts `iψ′ = H_phys ψ` by
  `h = −h_phys` and records `sign` "negated-physical" (through a private token: `sign` is no constructor argument);
  nothing else changes a sign.
- **Requests and algorithms.** `prepare_entry(model, source, target, time, *, algorithm, degree, boundary, digits=30,
  tolerance=None)`. `"hop-entry/taylor"` asks for the kind `hop-entry` (gated in this build: UNRESOLVED where it
  would otherwise certify). `"lattice-envelope/ls-d"` asks for the kind `lattice-envelope`, the LS-D bound on
  `|u(t, x)|` at every site for `u(0) = δ_source`; only for a model whose operator is the Laplacian of LS-D (h(±e_j)
  = 1, h(0) = −2d), with `degree=None`. `tolerance` is a goal of the planner only, never given to the producer or
  the checker.
- **Trust.** `TrustContext.from_bytes(registry_raw, expected_sha256, acceptance_raw=..., expected_acceptance_sha256=...)`
  calls `PinnedRegistry.from_bytes` and `PinnedAcceptance.from_bytes`; an expected SHA-256 is required (no unpinned
  registry, no digest map, no network). `TrustContext.local_self_pin(raw)` pins the bytes to their own hash: byte
  identity, not trust. The checker's verdict cannot show the difference (the registry is pinned, so the verdict says
  `statements_pinned` true, and with an acceptance rule 6 of contract 0.3 is met); the label "local-self-pin" is
  recorded only in a capsule's `run.json` (`pin_origin`), which `verify_capsule` checks for form and reports as a
  recorded claim (no evidence in the capsule can confirm it). With an
  acceptance the facade asks the producer for format 0.3 (contract 0.3), else 0.2.
- **Outcomes and bindings.** `execute_entry(req, trust, *, worker_limits=None)` returns exactly one of `Verdict` (a
  `CheckResult` made by the checker, the raw certificate and verdict bytes), `TransportFailure` (exit code 3, no
  verdict), `WorkerLimit` (`timeout`, `memory` or `crash`: the worker gave no verdict, or its checker reported an
  exception under the limits, an internal failure or a MemoryError), `ProducerFailure` (no certificate), `NotRun` (a
  batch budget or a cancellation) or `FacadeError` (an exception in this process, recorded by `execute_many`). Only
  `Verdict` has a `status`; no outcome, request, binding, batch item, plan, report or trust context has a truth
  value; the facade's code contains no status string, it passes on what the checker returned. Every outcome carries a
  `RunBinding` that only the facade makes (calling `RunBinding(...)` or `Verdict(...)`, or `dataclasses.replace` on
  either, raises `TypeError`, and so does a subclass of `RunBinding` or of any outcome type): the request's digest
  from the request, the pins from the trust context, and for a `Verdict` the format and acceptance digest from the
  `CheckResult`, which must agree with the trust context (else `WorkflowDefect`). The checker always receives the
  bytes the producer wrote, which must be a certificate of the request (its kind and producer inputs, the trust
  context's format) and whose SHA-256 must be the verdict's `certificate_sha256`, else `WorkflowDefect` (explicit
  tests, kept under `python -O`).
- **The worker route.** With `worker_limits` (POSIX), `check` runs in `worker.check_in_worker` on files holding
  those bytes, and `verify_bytes` does not run in this process: the worker's printed verdict becomes the
  `CheckResult` (by the checker's own internal constructor) once the facade has checked that it is in the checker's
  verdict format (exactly as `check` prints it), is about these bytes, names the request's kind and the trust
  context's statement list, pin, acceptance manifest and format, has the exit code of its status and, under contract
  0.3, an `accepted` coherent with its status (null, true or false, and true for CERTIFIED: both kinds the facade
  requests are theorem-bearing). The worker sets its own address-space and CPU limits in the child (no
  `preexec_fn`), reads the child's output with a bound while it runs, and reports as `memory` a MemoryError at
  start-up and one that the checker reports as a transport error (exit 3 with a MemoryError named on standard
  error; under contract 0.3 pins, a MemoryError while the checker chooses the verdict format is reported so). A
  memory limit is an int between 1 MiB and 2^63 − 1. The deadline and the memory limit bound the worker only: the
  producer runs in this process, under the checker's algorithmic budgets but with no deadline.
- **Batches.** `execute_many(requests, trust, *, max_items, per_item_deadline, total_deadline, total_output_cap)`
  runs sequentially, every check in a worker, keeps input order and index and never loses an item: an exception
  while an item runs (no file descriptor left, a `WorkflowDefect`, any other `Exception`) becomes a `FacadeError` at
  its index, and the worker's temporary files are removed in every case. Once a budget is exhausted, or `cancel()`
  returns a truthy value or raises (the exception is named in the detail), every remaining item is `NotRun`. What
  the deadlines bound: `per_item_deadline` is the worker's deadline (the check only, not the producer's time);
  `total_deadline` is checked between items, so a batch can end later by one item's producer time and its worker
  deadline. The item that crosses the output cap is kept.
- **Planner.** `plan_entry(req, tolerance, budget)` is advice only: the smallest degree N ≤ `budget` whose radius
  `(|t| M′)^{N+1}/(N+1)!` (contract 0.2, section 8, computed exactly) is at most the tolerance, with whether the
  planned request lies in the conformance envelope; else `NoFeasiblePlan`. The checker knows nothing of it.
- **Evidence capsule `oscint-run/1`.** `write_capsule(directory, outcome, request, trust)` refuses an outcome computed
  for another request or trust context (the binding is derived again from the request, the trust context and, for a
  `Verdict`, its own `CheckResult`, which must agree with the trust context), a `Verdict` whose certificate is not the
  bytes its result is about (SHA-256) or whose verdict bytes are not its result's text, and certificate bytes that are
  not a certificate of `request`, then creates the new directory and writes, each file created exclusively relative to
  it, `request.json`, the raw `certificate.json` and `verdict.json` (when there are any), then `run.json` with the keys
  of the packet's list (hashes, the pins given, `pin_origin`, checker, contract, check, exit code, outcome, `elapsed_ms`
  labelled as observed and not evidence, assumptions, units, toolchain, algorithm, limits). A failure after the
  directory was made raises `CapsuleWriteError`, which names the partial directory and leaves it in place (incomplete:
  no `run.json`). `verify_capsule(directory, trust)` opens the directory once without following a link and reads
  everything relative to it, lists at most 16 entries (more is one problem), reads only regular files with the fixed
  names, rebuilds the request from `request.json` (whose bytes must be its canonical serialisation), requires the
  certificate to be one of that request, validates every key of `run.json` (types, the outcome's tag and what it
  implies, the pins equal to the replayer's own `trust`, never used as pins, the contract and check, and the fields
  derived from the request), re-runs the checker on the saved certificate bytes and compares the result with
  `verdict.json` byte for byte. A capsule that records a `transport-failure` (the checker did not examine the
  certificate, which does not depend on resources) whose certificate replays in process (no `worker_limits`), under the
  same pins, to a verdict is inconsistent: the replay contradicts the recorded outcome. A recorded `worker-limit` is not
  compared with the replay: a worker limit depends on the worker's resources, so a replay without limits (or with other
  limits) that completes to a verdict does not contradict it. The replay's own outcome is reported separately;
  `recorded_outcome` and `pin_origin` are reported only for a consistent capsule, and both are recorded claims checked
  for form, not facts the capsule can prove: the recorded outcome is compared with the replay only as just described (a
  recorded verdict must be the replayed one, a recorded transport-failure must not replay in process to a verdict), and
  a recorded `worker-limit`, like an outcome without a certificate (`producer-failure`, `not-run`, `facade-error`), is
  not compared at all. A capsule certifies nothing, and what `run.json` records that cannot be derived (elapsed time,
  the worker's limits, the toolchain, whose `python` and `implementation` are never empty, `pin_origin`) is checked for
  form and consistency only; likewise a request's sign label is a description that anyone writing files can choose.

Tests: `tests/test_workflow.py` and `tests/test_worker.py` (in CI's unittest line; they also pass under
`python3 -O`), with negative controls for the invariants listed above (worker limits exercised with real limits);
`examples/python/workflow_capsule.py` runs the facade end to end.

## Residual evaluator (development only)

`oscint_cert/residual.py` (`python3 -I -m oscint_cert.residual`) implements the residual evaluator of
`docs/dev/residual-evaluator-spec.md` (specification version 0). It is a development-only backend: an exact calculator
that issues no verdict and no certificate and defines no certificate kind. It is not part of the certificate contract,
`check` never calls it, and nothing it prints is machine-checked. Tests: `tests/test_residual.py`.

### Typed front end for the residual evaluator (development only)

`oscint_cert/trajectory.py` (import `oscint_cert.trajectory`; not exported from `oscint_cert`; standard library only,
NumPy values accepted by duck typing and never imported) builds the evaluator's input from typed data and runs the
frozen evaluator in process (`residual.evaluate`, unchanged). `build_request(stencil, t, datum, candidate, *,
digits=6, degree=None, float_conversion=None, allow_binary_float=False)` takes an `InfiniteStencil` (h of `u′ = iHu`;
`from_physical_hamiltonian` for `iψ′ = H_phys ψ`), an exact signed time, an exact datum `{site: value}` and a candidate
`{site: [c_0, …, c_N]}` meaning `V(s) = Σ_j s^j v_j` with `v_j(site) = c_j` (a Gaussian value is a tuple `(re, im)`);
`.to_bytes()` gives the canonical `oscint-residual-input/0` bytes (the tests regenerate 39 frozen fixture inputs byte
for byte). Physical inputs must be exact: a float is refused unless `allow_binary_float=True`, which takes its exact
binary value. Floats in the candidate need an explicit `FloatConversion.exact_binary()` or
`FloatConversion.rational_approx(max_denominator)`: rounding the candidate is legitimate because the residual is
recomputed exactly for the candidate as rounded. NaN, infinities, bools, `Decimal`, duplicate sites and ambiguous
shapes are refused. `evaluate_trajectory(request, *, site=None, radius="gram", tolerance=None, sqrt_digits=30)`
returns a `TrajectoryResult` with separate fields: `input_validity` (`valid`, `invalid`, `over-cap`), `calculation`
(`development-calculation` or `not-evaluated`), the exact `quantities` of the evaluator, for a queried site the
`amplitude` (centre `c = V(1, x)`, radius `R` = `radius_gram` or `radius_l1`, outward rational bounds on `|c|` by
integer square roots, and when `‖f‖² = 1` the probability interval `[max(0, |c| − R)², min(1, |c| + R)²]` enclosed
from outside), and a `tolerance` check (`probability-width` or `amplitude-radius`: `met`, `not-met` or
`not-applicable`).

What it does not guarantee: reading `R` as a bound on `‖u(t) − V(1)‖`, and hence the amplitude disk and the
probability interval, rests on the global-residual derivation RES-G (the spec's appendix A), which is a paper
derivation and **not a proved statement** of this repository. Every result is a development calculation: no
verdict, no certificate, never CERTIFIED. `d = 0` is not supported (the model has `1 ≤ d ≤ 4`). Example:
`PYTHONPATH=python python3 examples/python/trajectory_seed.py`. Tests: `tests/test_trajectory.py`.

One model at three levels of assurance: `PYTHONPATH=python python3 examples/python/sim_entry_journey.py` takes the chain
of batch SIM (`docs/statements.md`), physical hopping `−1`, datum `δ₀`, time `1/10`, detector `+1`. It computes
`|u(1/10, +1)|²` as (1) a development calculation of this front end on Taylor candidates of degree 2 and 8, (2) the
exact arithmetic of the proved HOP-E (`oscint_cert.hop`; the certificate kind stays gated), and (3) it checks that
these numbers are the endpoints of the frozen statements SIM-ENTRY-2 and SIM-ENTRY-8. Those two statements are
proved in Lean (`OscInt.API.simEntryTwo`, `OscInt.API.simEntryEight`); their status and evidence are in
`docs/STATUS.md`. Test: `tests/test_sim_journey.py`.
