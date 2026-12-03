<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# The residual evaluator, specification version 0 (development backend)

This page is the normative specification of a small exact-arithmetic program, the *residual evaluator*, and of its
frozen fixture matrix (`docs/dev/residual-fixtures-v0`). The evaluator is to be implemented twice, independently, in
Python and in Rust, from this page and the fixtures alone. Two conforming implementations produce byte-identical
standard output and the same exit code on every input.

**What it is.** A calculator. For a Hermitian finite-range hopping on `ℤ^d` with Gaussian-rational coefficients, a
rational time, a finitely supported datum and a polynomial-in-time candidate, it computes the exact residual of the
candidate in the equation `u′ = iHu` and a few exact rational numbers derived from it (section 5).

**What it is not.** It is a development backend. It issues no verdict, no certificate, no certificate kind and no
status such as CERTIFIED, REJECTED or UNRESOLVED; it is not part of the certificate contract
(`docs/contract/certificate-v0.3.md`) and nothing in that contract refers to it. Its output object carries
`"development_only":true`. The interpretation of the two radii as error bounds (appendix A) is a **paper derivation,
not machine-checked**: no Lean statement of this repository states it, and no output of the evaluator may be reported
as a proved or certified bound. The model and its sign convention are those of the frozen statements
`OscInt/Statements/FiniteRange.lean` and `OscInt/Statements/FiniteRangePropagation.lean`; this page reuses their
definitions and cites none of their theorems as covering the evaluator's numbers.

The words "must", "must not" and "may" are normative. Sections 1 to 9 are normative; the appendices are not, except
that the fixture matrix (section 9) is.

## 1. Mathematics

**Lattice and operator.** `d ≥ 0` is an integer; a *site* is an element of `ℤ^d` (for `d = 0` there is exactly one
site, the empty tuple). `S ⊂ ℤ^d` is a finite set of *offsets* and `h : S → ℚ(i)` a *hopping* with Gaussian-rational
values. The hopping is *Hermitian* when `S = −S` and `h(−z) = conj h(z)` for every `z ∈ S`. The operator is

    (H g)(x) = Σ_{z ∈ S} h(z) · g(x − z).

Equivalently: an entry `g(y)` contributes `h(z) · g(y)` to the site `y + z`, for every `z ∈ S`.

**Equation.** `u′(τ) = i H u(τ)`, `u(0) = f` (the convention of the Lean statements; a physical Hamiltonian
`i ψ′ = H_phys ψ` is the case `H = −H_phys`). `t` is a rational time of any sign, possibly 0. `f : ℤ^d → ℚ(i)` is
finitely supported.

**Candidate.** `N ≥ 0` and finitely supported `v_0, …, v_N : ℤ^d → ℚ(i)`. In the normalized time `s ∈ [0, 1]`,
`V(s) = Σ_{j=0}^{N} s^j v_j` approximates `U(s) = u(s·t)`.

**Residual coefficients.** With `v_{N+1} := 0`, for `j = 0, …, N`:

    r_j = (j + 1) · v_{j+1} − i · t · H v_j.

Each `r_j` is finitely supported. Its support may contain sites at which every `v_k` vanishes (one hop outside the
candidate's support). These *exterior* sites are part of `r_j` and enter every quantity below. An evaluator that
restricts the residual to the sites listed in the candidate is wrong (fixtures v006 and v007 detect it).

**Inner product and norm.** `⟨a, b⟩ = Σ_x conj(a(x)) · b(x)` (conjugate-linear in the first argument),
`‖a‖² = ⟨a, a⟩ = Σ_x (Re a(x))² + (Im a(x))²`.

**Quantities.** All of the following are nonnegative rationals.

1. `e0sq = ‖f − v_0‖²`.
2. `residual_sq[j] = ‖r_j‖²`, `j = 0, …, N`.
3. `E = Σ_{j=0}^{N} Σ_{k=0}^{N} ⟨r_j, r_k⟩ / (j + k + 1)`. The double sum is real because `⟨r_k, r_j⟩ = conj ⟨r_j, r_k⟩`;
   equivalently `E = Σ_j ‖r_j‖²/(2j + 1) + 2 · Σ_{j<k} Re⟨r_j, r_k⟩/(j + k + 1)`, and `E = ∫_0^1 ‖Σ_j s^j r_j‖² ds`.
4. Bernstein coefficients of the residual polynomial `R(s) = Σ_j s^j r_j`, of degree `N`, for `i = 0, …, N`:
   `b_i = Σ_{k=0}^{i} r_k · C(i, k)/C(N, k)` (`C` the binomial coefficient), and `bernstein_sq[i] = ‖b_i‖²`.
5. `B2 = (Σ_{i=0}^{N} ‖b_i‖²)/(N + 1)`. Always `E ≤ B2`.
6. For the integer `digits ≥ 0` and a rational `x ≥ 0`: `up(x)` is the rational `k/10^digits` where `k` is the least
   integer `k ≥ 0` with `k² ≥ x · 10^(2·digits)`. (The square root of `x` rounded up to `digits` decimal places;
   `up(0) = 0`; if `x` is the square of a multiple of `10^(−digits)`, `up(x)` is that multiple exactly.)
7. `up_e0 = up(e0sq)`, `up_E = up(E)`, `up_bernstein[i] = up(‖b_i‖²)`.
8. `radius_gram = up(e0sq) + up(E)`.
9. `radius_l1 = up(e0sq) + (Σ_{i=0}^{N} up(‖b_i‖²))/(N + 1)`.
10. `residual_sites`: the number of sites `x` with `r_j(x) ≠ 0` for at least one `j`. `exterior_sites`: the number of
    those sites at which `v_k(x) = 0` for every `k = 0, …, N`. Both are defined by values, not by what the input
    lists.

Every value is computed exactly (rational arithmetic on arbitrary-size integers). Floating point must not be used
anywhere, not even for the square root: `k` is found by integer arithmetic, for example `m = ⌈x · 10^(2·digits)⌉`,
`k = 0` if `m = 0`, otherwise `k = isqrt(m − 1) + 1` with the integer square root `isqrt`.

## 2. Input

The input is one byte string (standard input or a file, section 8).

### 2.1 JSON subset

The bytes must be one JSON text (RFC 8259) restricted as follows. A violation of any item is the error class
`input-syntax`.

1. Valid UTF-8, without a byte-order mark. Exactly one JSON value, optionally surrounded by JSON whitespace (space,
   tab, line feed, carriage return); anything else after the value is an error; the empty input is an error.
2. Every JSON number, anywhere in the text, is an integer token `-?(0|[1-9][0-9]*)`: no fraction part, no exponent,
   no leading zeros, no `+`. `NaN`, `Infinity` and any other non-JSON token are errors. A token with more than 300
   digits is an error. The token `-0` is valid and denotes 0.
3. No object, at any depth, has two equal keys; keys are compared after decoding their escapes.
4. Every string (keys included) decodes to a sequence of Unicode scalar values: a `\uD800`–`\uDBFF` escape must be
   followed immediately by a `\uDC00`–`\uDFFF` escape (one scalar value); any other surrogate escape is an error.
   Unescaped control characters below U+0020 in a string are errors (RFC 8259).
5. Nesting depth at most 32: the top-level value has depth 1, an array or object inside a value of depth `k` has
   depth `k + 1`, scalars add nothing. (A valid input has depth 5.)

Key order in objects is free. The literals `true`, `false` and `null` are valid JSON; no position of the schema
accepts them (class `input-schema`).

### 2.2 Schema

The value is an object with exactly these seven keys:

| Key | Content |
|---|---|
| `format` | the string `oscint-residual-input/0` |
| `d` | JSON integer, the dimension |
| `hops` | array (possibly empty) of *hop entries*: objects with exactly the keys `z`, `re`, `im` |
| `t` | numeral, the time |
| `datum` | array (possibly empty) of *site entries*: objects with exactly the keys `x`, `re`, `im`; the datum `f` |
| `candidate` | array of `N + 1` *coefficients* `v_0, …, v_N`; each coefficient is an array (possibly empty) of site entries |
| `digits` | JSON integer, the number of decimal places of `up` |

In an entry, `z` (an offset) and `x` (a site) are arrays of `d` JSON integers, and `re`, `im` are numerals: the entry
has the value `re + i·im`. The degree is `N = (length of candidate) − 1`; there is no separate key for it. A site
that an array does not list has the value 0 there. The order of entries in an array is free and has no effect.

**Numerals.** A numeral is a JSON string holding an exact rational in one of three forms, ASCII digits `D` only (the
forms of the certificate contract, `docs/contract/certificate-v0.md` section 2): an integer `-?D+`, a fraction
`-?D+/D+` whose denominator has at least one nonzero digit, or a finite decimal `-?D+.D+`. No `+`, no spaces, no
exponent, no sign on the denominator. Leading zeros, `-0`, and unreduced fractions are accepted. A JSON number is
never a numeral.

The *written numerator* `n_w` and *written denominator* `d_w` of a numeral are: for `-?A` : `n_w = A`, `d_w = 1`; for
`-?A/B` : `n_w = A`, `d_w = B`; for `-?A.F` : `n_w` is the integer with the digit string `AF` and
`d_w = 10^(number of digits of F)`. Its value is `± n_w/d_w`.

**Zero entries.** An entry with value 0 is allowed everywhere (hops, datum, coefficients) and is semantically inert:
removing it changes no output. It still counts for the duplicate rule, for the Hermitian rule and for the caps.

**Duplicates.** Two entries with the same offset in `hops`, two entries with the same site in `datum`, or two entries
with the same site inside one coefficient are an error (`input-duplicate`); values are never summed. The same site
in two different coefficients, or in the datum and a coefficient, is normal.

**Hermitian.** For every hop entry with offset `z` and value `h` there must be a hop entry with offset `−z` and value
`conj h` (equal as rationals: real parts equal, imaginary parts opposite). For `z = 0` (and for the only offset of
`d = 0`) this says `im = 0`. An entry of value 0 needs its opposite entry like any other. Otherwise:
`input-not-hermitian`.

## 3. Validation order and error classes

The evaluator decides the outcome by the following steps, in this order. The first step that fails determines the
error class; later steps are not consulted. Within one step every failure has the same class, so the order inside a
step is free. An implementation may organize its code differently provided the reported class is the one this order
gives.

| Step | Check | Class on failure |
|---|---|---|
| 1 | The input is read (section 4, reading). A read failure. | `transport` |
| 1 | More than 1048576 bytes. | `resource-limit` |
| 2 | The whole text is in the JSON subset of section 2.1. | `input-syntax` |
| 3 | Shape, without regard to `d`: the top-level value is an object with exactly the seven keys; `format` is the required string; `d` and `digits` are JSON integers; `t` is a well-formed numeral; `hops`, `datum`, `candidate` are arrays; every hop entry and site entry is an object with exactly its three keys, whose `z` or `x` is an array of JSON integers (of any length) and whose `re` and `im` are well-formed numerals; every coefficient is an array. | `input-schema` |
| 4 | `d ≥ 0`, `digits ≥ 0`, and `candidate` is not empty. | `input-range` |
| 5 | Every `z` and every `x` has exactly `d` elements. | `input-schema` |
| 6 | The caps of section 4. | `resource-limit` |
| 7 | No duplicates (section 2.2). | `input-duplicate` |
| 8 | Hermitian (section 2.2). | `input-not-hermitian` |

Consequences, each covered by a fixture: a malformed numeral is `input-schema` whatever its length (the numeral
grammar is step 3, the length cap step 6); a float literal anywhere is `input-syntax` even next to a shape error;
`d = −1` is `input-range` even though no tuple can then have the right length; an over-cap value next to a duplicate
or a non-Hermitian hop list is `resource-limit`; a duplicate offset next to a missing opposite offset is
`input-duplicate`.

The closed set of error classes:

| Class | Meaning | Exit code | Standard output |
|---|---|---|---|
| `input-syntax` | the bytes are not a JSON text of the subset | 1 | the error line |
| `input-schema` | the JSON value does not have the required shape (keys, types, numeral grammar, tuple length) | 1 | the error line |
| `input-range` | `d < 0`, `digits < 0`, or no coefficient | 1 | the error line |
| `input-duplicate` | a repeated offset or site | 1 | the error line |
| `input-not-hermitian` | the hop list is not Hermitian | 1 | the error line |
| `resource-limit` | a cap of section 4 is exceeded; says nothing about the input's correctness | 2 | the error line |
| `transport` | the input could not be read | 3 | nothing |
| `usage` | wrong command line | 3 | nothing |
| `internal` | a defect or an exhausted resource of the implementation itself (out of memory, a caught panic or exception) | 4 | nothing |

Success is exit code 0. The classes `transport`, `usage` and `internal` are not exercised by the fixtures. An
implementation must not turn an internal failure into a success or into one of the six input classes.

## 4. Resource caps

All caps are explicit numbers and are decided from the length of the input, from counts of array elements and from
the text of tokens, before any site table is built and before any arithmetic on the values. A value exactly at a cap
is accepted; one above it is `resource-limit`.

| Quantity | Cap |
|---|---|
| bytes of the input | 1048576 (1 MiB) |
| `d` | 4 |
| `digits` | 60 |
| number of hop entries | 64 |
| degree `N` (the candidate has at most 65 coefficients) | 64 |
| number of datum entries | 2048 |
| number of candidate entries, summed over all coefficients | 2048 |
| site bound `W` = (datum entries) + (candidate entries) × (hop entries + 1) | 32768 |
| modulus of a coordinate of a site `x` | 1000000 |
| modulus of a coordinate of an offset `z` | 1000 |
| length of a numeral, in characters | 200 |
| written numerator `n_w` and written denominator `d_w` of a numeral (section 2.2) | each less than 2^256 (bit length at most 256) |

All entries count, zero entries included. The numeral caps apply to the numeral as written, not to its reduced value:
`2^256/2^256` is over the cap although its value is 1, and a decimal with 78 fraction digits is over the cap because
its written denominator is `10^78 ≥ 2^256` (77 fraction digits are within it). Leading zeros count toward the 200
characters and not toward the bit length. A numeral longer than 200 characters must be refused without converting it
to an integer. The JSON-integer limit of 300 digits (section 2.1) is syntax, not a cap: a `digits` of 300 digits is
read and then refused here; one of 301 digits is `input-syntax`.

`W` bounds the number of distinct sites the evaluator has to hold (the datum's sites and, for every candidate entry,
its own site and one site per hop). Residual sites have coordinates of modulus up to 1001000; they must be kept
(fixture v055).

**Reading.** An implementation reads at most 1048577 bytes from its source and stops there. Exactly 1048576 bytes are
within the cap. If 1048577 bytes were obtained the outcome is `resource-limit`, decided before any parsing (so it
takes precedence over every other class). A failed read is `transport`.

**What the caps do not bound.** Time, and the size of intermediate and output integers beyond what the caps imply.
The caps bound the input and the number of sites; exact rational arithmetic on inputs near several caps at once can
be slow. A deadline is the caller's (a worker process with a time and a memory limit); a run that is killed is not an
outcome of this specification. An implementation must not add caps of its own that change accept or reject on any
input: every input that passes steps 1 to 8 must be evaluated, or fail with `internal`.

## 5. Evaluation

For an input that passes steps 1 to 8, the evaluator computes the quantities of section 1 from the values of the
entries: `S` is the set of listed offsets, `h` their values, `f` the datum, `v_j` the coefficients, `t` the time,
`N + 1` the number of coefficients. Nothing else enters. In particular the result does not depend on the order of
entries, on the form in which a numeral is written, on zero entries, or on `digits` except through `up`.

## 6. Output

On success the evaluator writes exactly one line to standard output and exits with code 0. The line is a JSON object
followed by one line feed (byte 0x0A); there is no other whitespace anywhere, no byte-order mark, and all bytes are
ASCII. The keys appear exactly once each, in exactly this order:

| # | Key | Value |
|---|---|---|
| 1 | `format` | the string `oscint-residual-output/0` |
| 2 | `development_only` | the literal `true` |
| 3 | `d` | integer, as in the input |
| 4 | `degree` | integer `N` |
| 5 | `digits` | integer, as in the input |
| 6 | `residual_sites` | integer (section 1, item 10) |
| 7 | `exterior_sites` | integer (section 1, item 10) |
| 8 | `e0sq` | rational |
| 9 | `residual_sq` | array of `N + 1` rationals, `‖r_0‖², …, ‖r_N‖²` |
| 10 | `E` | rational |
| 11 | `bernstein_sq` | array of `N + 1` rationals, `‖b_0‖², …, ‖b_N‖²` |
| 12 | `B2` | rational |
| 13 | `up_e0` | rational |
| 14 | `up_E` | rational |
| 15 | `up_bernstein` | array of `N + 1` rationals |
| 16 | `radius_gram` | rational |
| 17 | `radius_l1` | rational |

**Formatting.** The object is written as `{"key":value,"key":value,…}`: a colon between key and value, a comma
between members and between array elements, nothing else. An integer is a JSON number in decimal without leading
zeros (all are nonnegative). A rational is a JSON string holding its canonical numeral: with the value `p/q` in
lowest terms, `q > 0`, the string is the decimal digits of `p` if `q = 1`, otherwise the digits of `p`, a slash, the
digits of `q`; no sign (all are nonnegative), no leading zeros, no decimal point; zero is `"0"`. The `up` values and
the radii are reduced like every other rational (for example `up(2)` at 6 digits is `"707107/500000"`, not
`1414214/1000000`). Arrays are `[v,v,…]`.

Example (fixture v006; the output is one line, wrapped here for the page):

```
{"format":"oscint-residual-output/0","development_only":true,"d":1,"degree":0,"digits":6,"residual_sites":2,
"exterior_sites":2,"e0sq":"0","residual_sq":["2"],"E":"2","bernstein_sq":["2"],"B2":"2","up_e0":"0",
"up_E":"707107/500000","up_bernstein":["707107/500000"],"radius_gram":"707107/500000","radius_l1":"707107/500000"}
```

Standard error may carry free-form diagnostics on any outcome; it is not compared.

## 7. Error output

For the six classes `input-syntax`, `input-schema`, `input-range`, `input-duplicate`, `input-not-hermitian` and
`resource-limit`, the evaluator writes exactly one line to standard output, with the class in place of `CLASS`,
followed by one line feed, and exits with the code of section 3:

```
{"format":"oscint-residual-error/0","error":"CLASS"}
```

A human-readable reason goes to standard error (free form). For `transport`, `usage` and `internal` nothing is
written to standard output. The evaluator never writes a partial success line: the output of section 6 is produced
only after the whole evaluation has succeeded.

## 8. Command line

Both implementations expose the same shape, marked development-only in their help text and documentation:

- Python: `python3 -m oscint_cert.residual [PATH]` (a module `residual` of the package in `python/oscint_cert`).
- Rust: an example target named `dev_residual` of the crate in `rust/oscint-cert` (next to the existing example in
  `rust/oscint-cert/examples`), run as `cargo run --quiet --example dev_residual -- [PATH]`, or as the built example
  binary `dev_residual [PATH]`.

`PATH` is optional. Without it, or with `-`, the input is standard input; otherwise it is the file at `PATH`. More
than one argument, or an argument that begins with `-` other than `-` itself, `-h` and `--help`, is `usage` (exit
code 3). `-h` or `--help` prints a usage text that contains the words "development only" to standard output and exits
with code 0. There are no other options: `digits` and everything else are in the input.

The evaluator is deliberately not a subcommand of the certificate checkers (`python3 -m oscint_cert`, `oscint-cert`):
their command sets and exit codes are defined by the certificate contract, where the codes 0, 1, 2 mean CERTIFIED,
REJECTED, UNRESOLVED. Here they mean only "evaluated", "input error", "over a cap". A library entry point, if an
implementation offers one, takes the input bytes and returns either the output line or an error class; it has the
same outcomes.

## 9. Fixtures and conformance

The frozen matrix is the directory `docs/dev/residual-fixtures-v0`:

- `docs/dev/residual-fixtures-v0/manifest.json`: one object per case with `id`, `category`, `input` (file name),
  `input_sha256`, `exit` (expected exit code), `error` (expected class, or `null`), `expected` (the file holding the
  exact expected standard output of a successful case, or `null`), `expected_sha256` (SHA-256 of the expected
  standard output; for an error case that is the SHA-256 of the error line of section 7), `comment`, and where it
  applies `same_output_as` (the id of a case whose expected output is byte-identical). The array `derived` holds
  cases whose input is not stored: the input is the named file followed by the given byte repeated up to
  `total_bytes` (the two cases at the byte cap).
- `docs/dev/residual-fixtures-v0/SHA256SUMS`: SHA-256 of every other file of the directory, in the format of
  `sha256sum`.
- `ID.json` is the input of case `ID`, byte for byte (several inputs are deliberately not JSON); `ID.expected.json`
  is the expected standard output of a successful case.

Case ids: `v…` succeed; `e…` are `input-syntax`, `s…` `input-schema`, `r…` `input-range`, `u…` `input-duplicate`,
`h…` `input-not-hermitian`, `c…` `resource-limit`; `x…` are derived.

**Conformance.** An implementation conforms to version 0 when, for every stored and derived case, fed the input
bytes on standard input (and again through `PATH`), its exit code equals `exit` and its standard output equals the
expected bytes exactly. Each implementation must run the whole matrix in its own test suite, and the two
implementations must additionally be compared with each other on inputs outside the matrix (a differential run);
agreement of the two is never a substitute for the expected values of the matrix. The comments of the cases state
closed forms, the relations between paired cases, and, for the controls, the value a specific wrong implementation
would produce (interior-only residual; bilinear instead of sesquilinear form).

**How the expected values were made.** By two reference computations written for this purpose and not kept in the
repository: one evaluates the Gram formula of section 1 with rational numbers; the other clears denominators to
Gaussian integers, expands the scalar polynomial `‖R(s)‖²` coefficient by coefficient and integrates term by term,
obtains the Bernstein coefficients by solving the Bernstein-to-power triangular system (and converts back), and
checks the minimality of each `up` value. Their outputs agreed byte for byte on every case, `E ≤ B2` held on every
successful case, and the stated closed forms were checked. The matrix is frozen: a change of any expected value is a
new version of this specification, with a new directory.

## 10. Out of scope

Not defined by this version, and not to be added by an implementation: finite devices and open boxes; periodic boxes
and tori; matrix-valued hopping; non-Hermitian hopping; candidates that are piecewise in time (time steps, restarts)
or not polynomial; a dual or adjoint correction of the bound; a-posteriori improvement of the candidate; any
floating-point or interval evaluation; irrational coefficients or times; data that are not finitely supported; any
verdict, certificate, acceptance or status; any connection to the statement list or to the acceptance manifest of the
certificate contract.

## Appendix A. Derivation of the formulas (paper derivation, not machine-checked)

Label: the following is a paper derivation. It is not formalized in Lean in this repository and no machine-checked
statement covers it. The evaluator computes numbers; this appendix explains what they are intended to bound.

**A.1 Residual.** Let `U(s) = u(s·t)`, so `U′(s) = i t H U(s)`, `U(0) = f`. For `V(s) = Σ_{j=0}^{N} s^j v_j`:
`V′(s) = Σ_{j=0}^{N−1} (j + 1) s^j v_{j+1}` and `i t H V(s) = Σ_{j=0}^{N} s^j · i t H v_j`. Hence, with
`v_{N+1} = 0`, `R(s) := V′(s) − i t H V(s) = Σ_{j=0}^{N} s^j r_j` with the `r_j` of section 1. `H` maps finitely
supported functions to finitely supported functions, moving support by at most one offset; hence the exterior sites.

**A.2 Duhamel.** The error `e(s) = U(s) − V(s)` satisfies `e′ = i t H e − R`, `e(0) = f − v_0`. `H` is bounded on
`ℓ²(ℤ^d)` (norm at most `Σ |h(z)|`) and, for a Hermitian hopping, self-adjoint, so `i t H` is skew-adjoint and
`Re⟨e, i t H e⟩ = 0`. Therefore `d/ds ‖e‖² = 2 Re⟨e, e′⟩ = −2 Re⟨e, R⟩ ≤ 2 ‖e‖ ‖R‖`, which gives
`d/ds ‖e‖ ≤ ‖R‖` wherever `e ≠ 0` (and, by the usual argument with `sqrt(‖e‖² + ε)`, in integrated form everywhere):

    ‖u(t) − V(1)‖ = ‖e(1)‖ ≤ ‖f − v_0‖ + ∫_0^1 ‖R(s)‖ ds.

Equivalently, by the variation-of-constants formula `e(1) = G(1) e(0) − ∫_0^1 G(1 − s) R(s) ds` with the unitary
group `G(s) = exp(i s t H)`.

**A.3 Gram radius.** By the Cauchy–Schwarz inequality on `[0, 1]`, `∫_0^1 ‖R‖ ds ≤ (∫_0^1 ‖R‖² ds)^(1/2)`, and
`∫_0^1 ‖R(s)‖² ds = Σ_{j,k} ⟨r_j, r_k⟩ ∫_0^1 s^(j+k) ds = Σ_{j,k} ⟨r_j, r_k⟩/(j + k + 1) = E`. So
`‖u(t) − V(1)‖ ≤ sqrt(e0sq) + sqrt(E) ≤ up(e0sq) + up(E) = radius_gram`.

**A.4 Power to Bernstein.** The Bernstein polynomials of degree `N` are `B_{i,N}(s) = C(N, i) s^i (1 − s)^(N−i)`.
For `k ≤ N`: `s^k = Σ_{i=k}^{N} (C(i, k)/C(N, k)) B_{i,N}(s)` (expand `s^k = s^k (s + (1 − s))^(N−k)` and use
`C(N−k, i−k)/C(N, i) = C(i, k)/C(N, k)`). Hence `R(s) = Σ_i b_i B_{i,N}(s)` with
`b_i = Σ_{k ≤ i} r_k C(i, k)/C(N, k)`. Conversely `r_k = Σ_{i ≤ k} (−1)^(k−i) C(N, k) C(k, i) b_i`.

**A.5 Bernstein radius.** On `[0, 1]` the `B_{i,N}` are nonnegative and sum to 1, and
`∫_0^1 B_{i,N}(s) ds = 1/(N + 1)` for every `i`. By the triangle inequality `‖R(s)‖ ≤ Σ_i ‖b_i‖ B_{i,N}(s)`, so
`∫_0^1 ‖R‖ ds ≤ (Σ_i ‖b_i‖)/(N + 1)` and
`‖u(t) − V(1)‖ ≤ sqrt(e0sq) + (Σ_i ‖b_i‖)/(N + 1) ≤ radius_l1`.

**A.6 `E ≤ B2`.** `R(s)` is a convex combination of the `b_i` with weights `B_{i,N}(s)`, and `‖·‖²` is convex, so
`‖R(s)‖² ≤ Σ_i ‖b_i‖² B_{i,N}(s)`; integrating gives `E ≤ (Σ_i ‖b_i‖²)/(N + 1) = B2`. Also, by the inequality between
the arithmetic and the quadratic mean, `((Σ_i ‖b_i‖)/(N + 1))² ≤ B2`. Neither of `sqrt(E)` and
`(Σ_i ‖b_i‖)/(N + 1)` dominates the other in general (in the fixtures both orders occur); both bound
`∫_0^1 ‖R‖ ds`.

**A.7 Rounding.** `up(x) ≥ sqrt(x)` by definition, so replacing each square root by its `up` value only enlarges the
two radii; the excess is below `10^(−digits)` per square root.

**A.8 Special cases used by the fixtures.** For the exact Taylor candidate `v_j = (i t)^j H^j f / j!`:
`r_j = 0` for `j < N` and `r_N = −(i t)^(N+1) H^(N+1) f / N!`, so `e0sq = 0`,
`E = t^(2N+2) ‖H^(N+1) f‖² / (N!² (2N + 1))`, `b_N = r_N` and the other `b_i = 0`, `B2 = (2N + 1) E/(N + 1)`; and
`‖H^(N+1) f‖² = ⟨f, H^(2N+2) f⟩`. For `d = 1`, `h(±1) = 1`, `f` the unit vector at 0:
`‖H^m f‖² = C(2m, m)`. Symmetries: replacing `t`, `h`, `f`, `v_j` by `−t`, `conj h`, `conj f`, `conj v_j` conjugates
every `r_j` and changes no output; replacing `t` by `−t` alone changes the output in general.

**A.9 Check performed when the fixtures were made.** On 28 small successful cases the true solution was enclosed
independently by its Taylor series with the tail bound `(|t| M)^(K+1)/(K+1)! · ‖f‖`, `M = Σ (|re| + |im|)` over the
hops, to within `10^(−30)`, in exact rational arithmetic; in every case the lower end of the enclosure of
`‖u(t) − V(1)‖` was at most `radius_gram` and at most `radius_l1`. This is a numerical consistency check of the
derivation, not a proof of it.

## Appendix B. Notes for implementers (not normative)

- A convenient exact representation clears denominators once: Gaussian-integer numerators over one positive common
  denominator for the hops, one for the datum and coefficients, and `t = a/b`; then every `r_j` has Gaussian-integer
  numerators over `b · D_h · D_v`. Any exact representation is acceptable; only the output is specified.
- Build each `r_j` as a map from sites to values keyed by the full integer tuple; add the term `(j + 1) v_{j+1}` and,
  for every entry `v_j(y)` and every hop `z`, subtract `i t h(z) v_j(y)` at the site `y + z`.
- `−i t (a + i b) = t b − i t a`. A sign error in `i` or in `t` is detected by fixtures v021 to v023; a missing
  conjugate in the inner product by v024 and v025.
- Zero values can arise by cancellation; `residual_sites` and `exterior_sites` count nonzero values only.
- Python: the standard `json` module accepts `NaN`, lone surrogate escapes and nesting far deeper than 32, decodes
  UTF-16 input when given bytes, and builds integers of any length; each of these needs an explicit guard to meet
  section 2.1. Rust: a float type must not appear in the number path of the parser.
- Python 3.11 and later refuse to convert an integer of more than 4300 digits to text by default
  (`sys.set_int_max_str_digits`); output integers can be longer than that inside the caps, so the limit has to be
  lifted or bypassed for the output, which is an implementation matter and not a cap of this specification.
- Duplicate detection and the Hermitian check compare values and integer tuples, not text: the offsets `[0]` and
  `[-0]` are equal, and `"2/4"` equals `"0.5"`.
