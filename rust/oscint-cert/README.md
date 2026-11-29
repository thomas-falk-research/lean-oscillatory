<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# oscint-cert (experimental Rust checker)

Independent Rust implementation of [the OscInt numerical certificate contract](../../docs/contract/certificate-v0.md), version 0.2, revision 1 ([the amendments](../../docs/contract/certificate-v0.2.md) to 0.1 revision 3). It is not one of the trust-chain verification tools in `tools/`. It uses exact BigInt/rational arithmetic and no unsafe code. The crate source declares MSRV 1.79 and `publish=false`. Use the intended checkout and the pinned dependencies; no crates.io release is implied.

Version 0.3.0 implements contract 0.2. Version 0.2.1 implemented 0.1 revision 3 and stays in the history.

```sh
# From rust/oscint-cert/ in the intended checkout:
cargo test --locked --release
cargo build --locked --release
```

Produce an example with the [Python source workflow](../../python/README.md), then inspect the Rust binary's supported CLI before using it. For the existing `check` path, use the same raw certificate and registry, and an independently obtained `--expect-statements-sha256` pin:

```sh
# From rust/oscint-cert/, with CERT_FILE and EXPECTED_SHA set:
./target/release/oscint-cert check "$CERT_FILE" \
  --statements ../../stamps/statements.json --expect-statements-sha256 "$EXPECTED_SHA"
```

If a workspace or CARGO_TARGET_DIR overrides the binary location, use the actual build output. Across the independent Python and Rust checkers, compare status and evidence, not byte identity of the formatted JSON. Read the contract for the status and exit semantics, assumptions, numerical precision and supported ranges.

Caveats:
- A producer result, a partial check or an unresolved result is not certification.
- A valid verdict is conditional on the verified statement registry, the exact model and trust in the checker.
- Neither implementation is thereby proved correct.
- The current source implies no public crate or FFI, and no support for arbitrary-stencil kernels.

Report minimal reproducible discrepancies through [support](../../SUPPORT.md) or [security](../../SECURITY.md), as appropriate.

## What 0.3.0 changes (contract 0.2, sections 1 to 6)

- **Strings** must be Unicode scalar values. The crate's own JSON reader (`src/json.rs`) refuses a lone or reversed surrogate escape anywhere, also in `producer` and in keys. A certificate containing one is REJECTED; a statement list containing one is unusable (exit code 3). This reader alone decides whether a text is JSON: serde_json is no longer consulted on reading (it is compared with the reader in a test). A number of any size or form allowed by the grammar, such as `1e400` or an integer of 5000 digits, is part of a JSON value, so the verdict echoes the kind and the field decides. In a certificate such a number where an integer or string is required is REJECTED; in a statement list it fails the integer rule below. In round 2 of 0.3.0, serde_json's refusal of numbers beyond the range of an `f64` made such a certificate "not JSON", with `kind` null.
- **`a ≤ b` and `lo ≤ hi`:**
  - When both numerals have at most 4000 characters, the condition is decided exactly.
  - Otherwise it is decided from the text: by the signs, then by the digits when both are integers or decimals (leading zeros of the integer part and trailing zeros of the fractional part do not count).
  - Otherwise it is undecided, and the length limit then gives UNRESOLVED. This covers the case of at least one fraction, at least one numeral longer than 4000, and equal nonzero signs. It is the lead's erratum to revision 1 of section 2, step 3, and includes a long integer or decimal against a short fraction.
- **`kind`** is `null` in the verdict unless the certificate's kind is a known one. It is also `null` for a text that is not a JSON value under the contract (erratum L-2): invalid UTF-8, a lone surrogate, nesting deeper than 32, a duplicate key, a grammar error, whatever kind the text names.
- **A computation the checker cannot complete after rule 1** is UNRESOLVED, with a reason beginning "the checker could not complete the computation…". This covers a budget, an internal or printing limit, or a panic inside the computation, which keeps the verdict's kind and statement.
- **An internal failure outside the computation** (erratum L-7) is UNRESOLVED, with a reason beginning "internal failure of the checker outside the computation…". This covers a panic during validation, caught as a last resort, where the verdict has `kind` null. It is never CERTIFIED and never REJECTED.
- **Transport limits:**
  - A certificate of more than 1 MiB, or a statement list of more than 8 MiB, is a transport error: exit code 3, a message on standard error, nothing on standard output, for `check` and `make`. In the library it is a `TransportError`.
  - At most limit + 1 bytes are read from a file, standard input or a pipe, so `/dev/zero` or an endless pipe ends at once. Bytes in memory are measured before anything is parsed or hashed.
  - Nesting deeper than 32 is refused by the reader when it meets the 33rd opening bracket, before building anything for it.
  - A verdict lists at most 64 reasons (63 and one that counts the rest), each of at most 512 Unicode scalar values (511 and `…`).
  - **Statement lists** (erratum L-1): a list is unusable (exit code 3) unless `statements` is an array of objects and every JSON number anywhere in it is an integer of at most 300 digits written without a fraction or an exponent. The crate's own rule decides this on the literal token, so `1e400` or a 400-digit integer is refused by the rule, not by the range of an `f64`. `"statements": ""`, `{}` and `[1]` are refused, while `[]` and `[0, -0]` in an extra field are accepted.
  - **The size of a verdict** (erratum L-8) is bounded by construction:
    - `recomputed` holds two numerals of at most 4000 characters each. End points are rounded outward to multiples of 2^-12000 (a denominator of at most 3613 digits), and an end point that would still need more than 4000 characters is a printing limit, so the verdict is UNRESOLVED rather than printed.
    - In `hypothesis.detail`, the failing `point` comes from at most 4096 bisections of [a, b], with a and b of at most 100 characters, so it has fewer than 3000 characters. `mu` has at most about 200. The informative `value` is `null` if it would need more than 4000 characters per end point.
  - **Closed standard input** (finding L-3, a recorded difference): the Rust runtime reopens a closed descriptor 0 on `/dev/null` before `main`, so `check -` reads 0 bytes and answers REJECTED, not a transport error. Nothing sound can be done about it. The reopened descriptor cannot be told apart from a caller's deliberate `< /dev/null`, so the crate leaves it as recorded in the contract.
- **Formats:** `check` accepts `oscint-certificate/0.1` and `/0.2` with identical verdicts, `make` writes `/0.2`, and verdicts are `oscint-verdict/0.2`.

Measured peak memory (resident set size, one `check` run each on 1 MiB inputs, release build, Linux x86_64):

| Input | Peak RSS |
|---|---|
| A valid certificate with a producer filling the MiB | 13 MiB |
| An array of empty arrays, objects or strings | 17 MiB |
| An object of 111,847 distinct keys | 30 MiB |
| A certificate with as many extra keys (each a reason) | 30 MiB |
| An array of about 524,000 zeros | 36 MiB |
| Repeated nesting at depth 32 (the worst found) | 75 MiB |
| 64 phase terms with 4000-digit amplitudes | 13 MiB, 16 s, UNRESOLVED |

Most of the memory is the reader's tree of the text. Before serde_json was taken off the reading path, the same inputs needed up to 145 MiB.

## Library (experimental, 0.3.0)

Calls:
- `oscint_cert::PinnedRegistry::from_bytes(raw, Some(expected_sha256))`, or `from_reader(source, …)`, reads the statement list.
- `oscint_cert::verify_bytes(certificate_bytes, &registry)`, or `verify_reader(source, &registry)`, returns `Result<CheckResult, TransportError>`.
- `oscint_cert::make(kind, inputs_json, &registry, claim_bits)` writes a certificate.
- `oscint_cert::kinds()` lists the kinds.

Results:
- A `CheckResult`'s verdict is byte-identical to the command line's for the same bytes and list (tested in `tests/api.rs`).
- A `TransportError` is never a verdict. It means the certificate is too large or unreadable, or the list is too large, unreadable, unusable or has the wrong hash (the command line's exit code 3).
- `verify_bytes` changed from returning `CheckResult` in 0.2.1, because a transport error must be distinct from every verdict.

The binary uses this interface only. The crate stays `publish = false`.

## Trust boundary

What the checker trusts, and what CERTIFIED means, is section 1 of the contract. This section is about the crate as a library: what code in another crate can do with it.

**In 0.2.1, safe code could forge a verdict.** `StatementList` and `StatementEntry` had public fields, and the functions that check against a list (`check::check`, `check_staged`, `check_guarded`, `make`, `load_statements*`) were public. Code in another crate could therefore:
- build a list with made-up entries, the SHA-256 of the genuine list and `pinned: true`;
- or copy `PinnedRegistry::statement_list()` and edit it.

It then obtained a CERTIFIED verdict, `statements_pinned: true` and a statement match for contents never parsed from bytes with the hash reported. The five ways are in `tests/trust_boundary.md`, section A. Each one compiles and its assertions hold against 0.2.1: they were run there as tests, all 5 pass. No path existed through `PinnedRegistry`/`verify_bytes` alone: their fields were already private.

**In 0.3.0 those paths are closed:**
- The checking modules are private.
- The public interface is module `api` (re-exported at the root), the read-only views `StatementList` and `StatementEntry`, `Status`, `StatementsError` and `sha256::sha256_hex`.
- `StatementList`, `StatementEntry`, `PinnedRegistry` and `CheckResult` have private fields and no public constructor. They are made only by reading bytes, and no public function takes a `StatementList`.
- The verdict's `statements_sha256` and `statements_pinned` come from the registry that read the list's bytes, and its `certificate_sha256` is computed over the bytes checked.

`tests/trust_boundary.md` is included in the crate as compile-fail doctests: the 5 paths of section A and 8 attempts on the new interface (section B), plus a control that compiles and runs. Stable rustdoc does not check the error code of a compile-fail test, so each snippet was also compiled on its own against both versions. Against 0.3.0, every one fails with a privacy error only:
| Snippet | Errors against 0.3.0 |
|---|---|
| A1 | 4 × E0603 (private item) |
| A2 | 4 × E0616 (private field) |
| A3 | 2 × E0603, 1 × E0616 |
| A4 | 2 × E0603 |
| A5 | 3 × E0603, 2 × E0616 |
| B1 (both snippets) | 1 × E0451 (private field in a constructor) each |
| B2 (both snippets) | 1 × E0616 each |
| B3 (both snippets) | 1 × E0451 each |
| B4 (both snippets) | 1 × E0603 each |

Against 0.2.1, A1–A5, B2 and B4 compile.

**What this does not protect against.** Rust's visibility rules keep *safe code in other crates* from building or editing these values. They are no protection against code running in the same process that is malicious:
- `unsafe` code (`transmute`, raw pointers);
- editing the process's memory, a debugger, or a modified copy of this crate;
- simply printing a verdict of its own.

A verdict is a JSON text: anyone can write one. Several limits remain:
- **Self-pinning.** `PinnedRegistry::from_bytes(raw, Some(&sha256(raw)))` is a "pinned" registry. The pin says only that the caller supplied a digest the bytes have; where that digest came from is the caller's responsibility (contract, section 1).
- **Whose binary.** Whoever relies on a verdict must run the checker themselves, from a build they trust, on the certificate's bytes and a list whose SHA-256 they obtained from a trusted source.
- **Not proved.** The crate does not claim more: it is tested, not proved correct.

**Public items before (0.2.1) and after (0.3.0).**

| Item (0.2.1 path) | 0.2.1 | 0.3.0 |
|---|---|---|
| `kinds`, `verify_bytes`, `PinnedRegistry` (`from_bytes`, `sha256`, `is_pinned`, `statement_list`), `CheckResult` (`status`, `reasons`, `verdict`, `verdict_text`, `certificate_sha256`, `statements_sha256`, `statements_pinned`, `exit_code`) | public | public; `verify_bytes` returns `Result<CheckResult, TransportError>`; `statement_list` returns a read-only view |
| `TransportError` (struct, `kind()`) | public | public enum (`CertificateTooLarge`, `CertificateUnreadable`, `Statements`), `statements_error()`; `kind()` removed |
| — | — | new, public: `verify_reader`, `PinnedRegistry::from_reader`, `make` (takes a `PinnedRegistry`), `MAX_CERTIFICATE_BYTES`, `MAX_STATEMENTS_BYTES` |
| `Status` (`as_str`, `exit_code`), `StatementsError` | public | public; `StatementsError` gains `TooLarge`, `Unreadable`, is `non_exhaustive` |
| `check::StatementList` (pub fields `sha256`, `entries`, `pinned`; `find`) | public, constructible, editable | public read-only view at the root: fields crate-private; `find`, `entries`, `sha256`, `is_pinned` |
| `check::StatementEntry` (pub fields `label`, `name`, `commitment`, `proved_by`) | public, constructible, editable | public read-only view at the root: fields crate-private; `label`, `name`, `commitment`, `proved_by` |
| `check::{check, check_staged, check_guarded, make, load_statements, load_statements_expecting, load_statements_typed}` | public | crate-private (the two `load_statements*` wrappers are test-only) |
| `check::{read_inputs, compute, enclose, kind_spec, KINDS, KindSpec, Inputs, Findings, Claim, Enclosure, Stage}` | public | crate-private |
| `check::{CHECKER, CERT_FORMAT, VERDICT_FORMAT, STATEMENTS_FORMAT, FIRST_PRECISION_BITS, MAX_INTEGER_DIGITS, MAX_PHASE_TERMS, PRINT_MIN_EXP}` | public | crate-private |
| `json::{J (get, type_name, as_integer), parse}` | public | crate-private |
| `num::{CalcError (message), Res, MAX_NUMERAL_LEN, MAX_INPUT_NUMERAL_LEN, MAX_RESULT_EXP, NumErr, Numeral, read_numeral, parse_rational, fmt_ratio, shr_floor, shr_ceil, div_ceil, iroot, Fl (and its 24 methods), cmp_ratio_fl, Iv (and its 23 methods)}` | public | crate-private (`NumErr`, `parse_rational` test-only; `Fl::abs`, `Iv::mag` removed as unused) |
| `quant::{population, envelope, vdc_bound, vdc_bound_exact, PhaseTerm, HypStatus (as_str), HypResult, PIECE_BUDGET, decide_hypothesis}` | public | crate-private |
| `bessel::{N_MAX, X_MAX, bessel_j}` | public | crate-private |
| `trig::{pi_fx, Trig (new, pi, cos, sin), pi_iv}` | public | crate-private |
| `sha256::sha256_hex` | public | public (a pure function: it computes a pin, it cannot forge one) |

The tests that use the private machinery moved from `tests/adversarial.rs` and `tests/audit.rs` to `src/tests/`, as unit tests of the crate.
