<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# oscint-cert (experimental Rust checker)

Independent Rust implementation of [the OscInt numerical certificate contract](../../docs/contract/certificate-v0.md), version 0.2, revision 2 ([the amendments](../../docs/contract/certificate-v0.2.md) to 0.1 revision 3), and of the opt-in strict format of [version 0.3, revision 1](../../docs/contract/certificate-v0.3.md). It is not one of the trust-chain verification tools in `tools/`. It uses exact BigInt/rational arithmetic and no unsafe code. The crate source declares MSRV 1.79 and `publish=false`. Use the intended checkout and the pinned dependencies; no crates.io release is implied.

Version 0.5.0 (a development version, not released, not tagged) adds contract 0.3, revision 1 (below, "What 0.5.0 changes"); certificates of formats 0.1 and 0.2 get exactly the verdicts of 0.4.1. Version 0.4.1 (not released) implements contract 0.2 and the kind `hop-entry` of its section 8 as decided in revision 2 of that section (in force from checkers 0.4.0), gated: this checker never answers CERTIFIED for it (below). 0.4.1 changes only the gate's reason text (the same text as the Python checker 0.4.1) and nothing else in this crate. Version 0.3.0 implemented contract 0.2 without that kind, and 0.2.1 implemented 0.1 revision 3; both stay in the history.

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

## What 0.5.0 changes (contract 0.3, revision 1; development version)

Contract 0.3 adds one certificate format, `oscint-certificate/0.3`, whose verdicts need a pinned statement list and, for a kind that cites a theorem, a pinned acceptance manifest that lists the cited statement. The page is `docs/contract/certificate-v0.3.md` as frozen at 5494117; this crate was written from it, its fixtures and its matrix, without reading or calling the Python checker.

- **Verdict format.** A certificate whose bytes parse (UTF-8 without a byte-order mark, strict JSON, Unicode scalar values only, no duplicate member, nesting at most 32, numbers of any size) to an object whose `format` is the string `oscint-certificate/0.3` gets a verdict of format `oscint-verdict/0.3`: the keys of the 0.2 verdict and `accepted`, `acceptance_sha256`, `acceptance_pinned`, `acceptance_subject`. Every other certificate within the transport limit gets exactly the 0.2 verdict of 0.4.1 (an unknown format such as `/0.4` is REJECTED). `check` has no option that selects the verdict format.
- **Rules for format 0.3.** Rules 1 to 5 of contract 0.2 (the format may be 0.3, also for `hop-entry`), then: 6, a statement list that is not pinned is UNRESOLVED; 7, for `lattice-population`, `lattice-envelope`, `vdc-hypothesis` and `hop-entry`, `accepted` not `true` is UNRESOLVED; 8, `hop-entry` in a build where it is not activated is UNRESOLVED, with a reason naming the activation gate; 9, CERTIFIED. `bessel-j` is theorem-free: CERTIFIED with a pinned list and no manifest. `accepted` is `null` without a manifest, for `bessel-j`, when rule 1 decided, and after an internal failure of the checker (including a panic or an internal error inside the computation; a budget the computation exhausts is rule 2 and keeps `accepted`); otherwise it says whether the manifest lists the statement's label, name, commitment and `proved_by`.
- **Activation of `hop-entry`.** A constant of the source, `check::HOP_ENTRY_ACTIVATED`, `false` in 0.5.0. It reaches the checking functions only through `check::SHIPPED`, the only build value the crate's non-test code uses. The rows of the matrix with `act` `on` run through `api::verify_bytes_activation_test`, which is `#[cfg(test)]` and `pub(crate)`: it does not exist when the crate is built as a library or a binary, and nothing in the command line, the public interface, the environment or any input file selects it (`tests/trust_boundary_v03.md`, section D). Its verdicts have `checker` ending in `+activation-test`. Certificates of formats 0.1 and 0.2 keep the gate of contract 0.2, section 8, on every path.
- **Trust inputs** (contract 0.3, section 2), checked in this order before the certificate is read, each failure a transport error (exit code 3, nothing on standard output): the statement list and its pin; the acceptance manifest and its expected SHA-256 both or neither (`AcceptanceError::OptionPair`); with them, a pinned list (`RegistryNotPinned`); the manifest read with the bound 8 MiB + 1 (`Read`, `TooLarge`); its expected SHA-256, 64 hexadecimal digits of either case, matched (`Digest`); the strict schema of section 3, a defect anywhere being an error (`Schema`); its `registry_sha256` (`Registry`); every entry against its row of the list (`Entry`). Then, after the certificate is read: with a manifest or `--require-format 0.3`, a certificate that does not parse to format 0.3 is `AcceptanceError::Format`, never a legacy verdict. The checker does not examine the manifest's evidence (replay records, reviews, stamps).
- **Command line.** `check <file> --statements <list> [--expect-statements-sha256 <hex>] [--acceptance <manifest> --expect-acceptance-sha256 <hex>] [--require-format 0.3]`; `make ... [--contract 0.2|0.3]` (only exactly `0.2` and `0.3`; 0.2 without the option). Options as `--name value` or `--name=value`, each at most once; a repeated, abbreviated or unknown option or a missing value is a usage error (exit code 3); an empty value counts as given; `-` is standard input only for the certificate of `check`. `--name=value` was a usage error up to 0.4.1; no other command line changes, and the usage text lists the new options.
- **Library.** New: `PinnedAcceptance::from_bytes(raw, expected_sha256, &registry)` (the only constructor; it records the SHA-256 of the registry), `VerifyOptions { acceptance, require_format_03 }`, `verify_bytes_with`, `verify_reader_with`, `make_with_contract(kind, inputs, &registry, claim_bits, contract)`, `AcceptanceError` (in `TransportError::Acceptance`), `MAX_ACCEPTANCE_BYTES`. `verify_bytes`, `verify_reader` and `make` keep their signatures; `verify_bytes` is `verify_bytes_with` with the default options, so a certificate of format 0.3 gets its 0.3 verdict there too. Every entry point refuses an acceptance with an unpinned registry (`RegistryNotPinned`) or with a registry other than the one it was checked against (`RegistryMismatch`, a variant the contract does not name).
- **`make`** writes format 0.3 on request: the schema of format 0.2 with `format` changed, self-checked by rules 1 to 5 only, and written exactly when the same certificate would be written in format 0.2.
- **Tests.** `src/tests/contract_v03.rs` runs all 136 rows of `docs/contract/certificate-v0.3-fixtures.tsv` through the API (the ten rows with `act` `on` through the test-only path), and `tests/contract_v03.rs` the 126 `both` rows through the public API and the built binary, which agree byte for byte; both check every fixture's SHA-256 and derive the five files of `DERIVED.txt` (shared code: `tests/support/matrix_v03.rs`). The other required cases of section 9 (API only, `make`, the command line), the order of the trust inputs, a SYNTHETIC manifest generated from `stamps/statements.json`, the activation constant, and the control that sets it to `true` in a test-local copy (row N18 becomes CERTIFIED) are tests as well. The tests that used `oscint-certificate/0.3` as an unknown format use `/0.4` (the edit section 9 authorises).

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
  - At most limit + 1 bytes are read from a file, standard input or a pipe, so `/dev/zero` or a pipe that keeps producing bytes ends at once. Bytes in memory are measured before anything is parsed or hashed. The limit bounds bytes, not time: a source that stalls (a pipe whose writer neither writes nor closes, a FIFO with no writer) blocks the read and the checker waits (observed 2026-11-30 for both checkers, each stopped by a 5-second `timeout`). For untrusted input pass a finite regular file or bytes in memory, and impose a deadline from outside the checker.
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

## The kind `hop-entry` (contract 0.2, section 8, revision 2; gated)

What a `hop-entry` certificate is about:
- **The equation.** `u′ = iHu` on ℓ²(ℤ^d), d ≤ 4, with `(Hg)(x) = Σ_{z∈S} h(z) g(x − z)` for a finite Hermitian list of offsets `z` with rational coefficients `h(z) = re + i·im`.
- **The datum.** The unit vector at `source`.
- **The claim.** Four enclosures of `u(t, target)` at a rational time `t`: of `re`, `im`, the `amplitude` `|u|` and the `probability` `|u|²`.
- **The statement it cites.** HOP-E (`OscInt.Statements.HopEntryStatement`). It is frozen and proved in Lean: its `proved_by` in `stamps/statements.json` is `OscInt.API.hopEntry` (since the proofs commit of 2026-11-29), and it is machine-checked as stated by the replay of c9a7bda (`docs/replay/2026-11-29-session18-PRP-verify-all.txt`). The kind stays gated: lifting the gate is the owner's decision, open together with the design of acceptance provenance, and this version does not lift it.

**The checker** (`src/hop.rs`, `src/check.rs`) does the following, in exact Gaussian-integer and rational arithmetic, written from the Lean definitions `gaussWalk`, `gaussTaylorNum`, `gaussMass` and `hopRadius`:
- **Validation.** Every row of the input table of section 8:
  - REJECTED: d < 0, a wrong length, two entries with one offset, a list that is not Hermitian (checked exactly), N < 0, a domain other than `{"type": "infinite"}`, digits outside 1 to 100, format `0.1`.
  - UNRESOLVED: d > 4, more than 64 entries, offset coordinates above 1000, N > 256, source or target coordinates above 10^6, numerals of more than 100 characters.
- **The centre and radius.** `P = A_N(x)/((bD)^N N!)` and `r = (|t| M′)^{N+1}/(N+1)!`. `D` is the lcm of the reduced denominators of every `re` and `im` (any common denominator gives the same P and r; tested), `c = D·h`, and `t = a/b` in lowest terms.
- **Numerals.** `re`, `im` and `t` are input numerals, so more than 100 characters is UNRESOLVED. The Hermitian condition between two numerals is a section-2 condition: exact when both have at most 4000 characters, otherwise decided from the text where it suffices, otherwise UNRESOLVED by the length limit.
- **The modulus.** `L ≤ |P| ≤ U` with `L = floor(10^g |P|)/10^g` and `U = ceil(10^g |P|)/10^g`, by an integer square root. This is within the `2·10^(−g)` that section 8 allows.
- **Rule 4.** The four claimed enclosures are compared with the checker's: one disjoint gives REJECTED; all containing goes on. Otherwise the modulus is recomputed once at `2·digits + 10` digits (capped at 210), and if still neither, UNRESOLVED. The `re` and `im` enclosures are exact and do not depend on `digits`, so a straddling `re` or `im` claim is UNRESOLVED after the recomputation.
- **`recomputed`** is an object of the four enclosures, printed exactly. An enclosure with an end point of more than 4000 characters is printed as `null`; the decision uses the exact values.
- **The assumptions.** `single-site-datum-zd` and `sign-convention`, in that order.
- **The conformance envelope** (revision 2, item 4', the lead's correction of item 4). Every input with at most 16 entries, N ≤ 32 and at most 2000 sites in `R_N(y)`, and with D, the reduced time's numerator and denominator and every reduced coefficient numerator at most 10^6 in modulus, is decided by exact arithmetic. No budget of this checker refuses it. `hop::admit` checks these conditions, and the budgets below, before any arithmetic.
  - Corners measured on the test machine (`make` and `check` together, release build): 16 entries in d = 1 with 1921 sites, D = 999999, numerators 10^6 and t = −10^6/999999 at N = 32 took 0.45 s; the largest radius (D = 1, numerators 10^6, t = 10^6) took 0.33 s; d = 2 with 1985 sites at N = 31 took 0.04 s; d = 4 with 1201 sites at N = 5 took 0.004 s.
  - The exact centre at the first corner agrees with the test's independent dense oracle. The longest claim numeral `make` writes at the corners has 511 characters.
- **Budgets** (rule 2, UNRESOLVED). Outside the envelope only, where the target-cone recurrence is used (the walks in full for the first `⌈N/2⌉` steps, then only on the sites from which the target is reachable in the remaining steps; the same exact numbers):
  - `ρ_⌊N/2⌋ · max(1, |S|) · max(1, N) ≤ 10^4 · 64 · 64`, `ρ_j` the number of sites within `j` live hops of the target, counted by a capped search before any arithmetic (before the cone, `|R_k(y)|` of the direct recurrence, for every input);
  - an estimate of the size of every integer built, at most 2^20 bits;
  - at most 4·10^9 limb products in the recurrence, estimated before it starts and counted while it runs.
- **Beyond the envelope.** Inputs within these budgets are still decided; for example, a 64-entry line with small common denominators at N = 64 takes about 12 s for `make` and `check`. Others are refused at once, before the recurrence: 64 entries with pairwise distinct 17-digit denominators make D about 3500 bits long. For that case, one exact centre took 4.6 s at N = 8, 39 s at N = 16 and 333 s at N = 32, and did not finish in 30 minutes at N = 64. This is why revision 2's first envelope (64 entries, N ≤ 64, 10^4 sites, numerals of 20 characters) was corrected.

**The gate.** Where rules 1 to 5 would give CERTIFIED, the verdict is UNRESOLVED with the reason `hop-entry is gated (contract 0.2, section 8): the owner has not lifted the gate` (the constant `oscint_cert::HOP_ENTRY_GATE`). It is a constant in the code, not an option. It applies after rule 5. With a statement list in which HOP-E has no proof, rule 5 decides first and its reason is reported. With the shipped statement list, where HOP-E has a proof, rules 1 to 5 pass for a correct certificate and the gate alone keeps it from CERTIFIED. Either way, no `hop-entry` verdict of this checker is CERTIFIED.

**The producer** (revision 2, item 5). `oscint-cert make hop-entry --inputs '<json>' --statements <list>` writes a certificate of format `oscint-certificate/0.2`. Its claim is the checker's own four enclosures at the given `digits`, rounded outward: each lower end down and each upper end up, to a multiple of 10^(−digits). Each end is written as an integer when it is one, and otherwise as a finite decimal without trailing zeros. A zero-width claim arises only when the enclosure is that point.
- Inside the envelope of item 4' an end has at most about 520 characters: |re|, |im| ≤ 1 + r with r ≤ (10^6 · 32·10^6)^33/33! < 10^409, plus at most 100 decimal places. The corner with the largest radius writes 511 characters.
- Outside it, a claim is still short whenever the radius is small: the 64-entry line, whose exact enclosure has a 4214-character end, gets a claim of 34 characters at most.
- `make` exits 0 and says on standard error that the checker will answer UNRESOLVED.
- It exits 3, as for the other kinds, for inputs outside the table or a statement missing from the list. Outside the envelope only, it also exits 3 for an end point of more than 4000 characters.
- In the library, `oscint_cert::make("hop-entry", …)` does the same, and `kinds()` lists the kind.

**What a CERTIFIED verdict would mean once the gate is lifted** (a later revision of the contract, and a change of this code):
- HOP-E is machine-checked as stated and accepted;
- the four claimed enclosures contain the checker's own enclosures of the four quantities, for the infinite lattice ℤ^d, the unit datum at `source` and the sign convention `u′ = iHu` (a physical `i ψ′ = H_phys ψ` is `h = −h_phys`).

**What it never means:**
- anything about a finite device, an open or periodic box, a measured system, matrix-valued hopping, another datum, or the time at which the amplitude is largest;
- that the code is correct. The code is tested (rung L1/L2), not proved: ASSUMED(L4, a proof of the checkers' arithmetic is not planned, lead).

**Tests** (`src/tests/hop_entry.rs`, `tests/hop_entry.rs`):
- hand-computed exact values: d = 0 with one on-site hop, an empty list, a complex one-dimensional hop with N = 0, 1 and 2 at t = −3/2, 1/2 and 0, and a d = 2 case;
- 240 random small Hermitian stencils against an oracle written in the test from `hopTaylor` and `hopApply`. The oracle applies the coordinate formula densely in exact complex rationals and does not use the code under test;
- orientation and sign controls: a copy of the recurrence with `x + z` or `(−ia)^k` disagrees with the oracle on complex inputs at an odd distance;
- the gate, every REJECTED and UNRESOLVED row, the four disjoint keys, a straddling claim, format 0.1, the statement, the producer and the command line.

Each of 13 mutants of this code fails at least one of these tests.

## Library (experimental, 0.4.0; contract 0.3 in 0.5.0)

Calls:
- `oscint_cert::PinnedRegistry::from_bytes(raw, Some(expected_sha256))`, or `from_reader(source, …)`, reads the statement list.
- `oscint_cert::verify_bytes(certificate_bytes, &registry)`, or `verify_reader(source, &registry)`, returns `Result<CheckResult, TransportError>`.
- `oscint_cert::make(kind, inputs_json, &registry, claim_bits)` writes a certificate.
- `oscint_cert::kinds()` lists the kinds.
- Since 0.5.0 (contract 0.3): `oscint_cert::PinnedAcceptance::from_bytes(raw, expected_sha256, &registry)` reads an acceptance manifest against a pinned registry; `oscint_cert::verify_bytes_with(certificate_bytes, &registry, &VerifyOptions { acceptance, require_format_03 })`, or `verify_reader_with`, check with it; `oscint_cert::make_with_contract(kind, inputs_json, &registry, claim_bits, "0.3")` writes format 0.3.

Results:
- A `CheckResult`'s verdict is byte-identical to the command line's for the same bytes and list (tested in `tests/api.rs`).
- A `TransportError` is never a verdict. It means the certificate is too large or unreadable, or the list is too large, unreadable, unusable or has the wrong hash (the command line's exit code 3).
- `verify_bytes` changed from returning `CheckResult` in 0.2.1, because a transport error must be distinct from every verdict.

The binary uses this interface only. The crate stays `publish = false`.

## Residual evaluator (development only)

`src/residual.rs` and the example target `dev_residual` implement the residual evaluator of `docs/dev/residual-evaluator-spec.md` (specification version 0). It is a development only backend: an exact calculator that issues no verdict, no certificate and no certificate kind. It is not part of the certificate contract, `kinds()` does not list it, and the `oscint-cert` binary has no command for it. No number it prints may be reported as a proved or certified bound.

- Command line, from `rust/oscint-cert/`: `cargo run --quiet --locked --example dev_residual -- [PATH]` (standard input without `PATH` or with `-`; `-h` and `--help` print the usage text). Exit codes: 0 evaluated, 1 input error, 2 over a resource cap, 3 transport or usage, 4 internal failure. These are not the exit codes of `oscint-cert`.
- Library: `oscint_cert::residual::evaluate(bytes)` returns the output line or a `ResidualError` (`non_exhaustive`; `class()`, `exit_code()`, `error_line()`); `read_input(source)` reads at most `MAX_INPUT_BYTES + 1` bytes.
- The module has its own JSON reader, because the lexical rules of the specification (integer tokens only, at most 300 digits, depth at most 32) are not those of the certificate reader; it shares only the pinned big-number dependency with the checker.
- `tests/residual.rs` runs the whole frozen matrix `docs/dev/residual-fixtures-v0` (after checking it against its `SHA256SUMS`) through the library and through the example binary, on standard input and through `PATH`, with the two derived cases at the byte cap, property tests that do not use the fixtures, and hostile inputs.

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
| — | — | new in 0.4.0, public: `HOP_ENTRY_GATE` (the gate's reason, a `&str` constant); `kinds()` lists `hop-entry`; `make` makes it. Module `hop` and the kind's validation are crate-private |
| — | — | new in 0.5.0, public: `PinnedAcceptance` (`from_bytes`, `sha256`, `subject_commit`, `registry_sha256`; private fields, no other constructor), `VerifyOptions` (fields `acceptance`, `require_format_03`), `verify_bytes_with`, `verify_reader_with`, `make_with_contract`, `AcceptanceError` (`non_exhaustive`), `TransportError::Acceptance`, `MAX_ACCEPTANCE_BYTES`. Module `accept`, the activation constant `check::HOP_ENTRY_ACTIVATED` and the build values are crate-private; `api::verify_bytes_activation_test` exists only in the crate's own test build. `tests/trust_boundary_v03.md` holds 8 compile-fail doctests (D1: E0425; D2, three snippets: E0603 each; D3: E0560; E1: E0451 and E0599; E2: E0603) and a control |

The tests that use the private machinery moved from `tests/adversarial.rs` and `tests/audit.rs` to `src/tests/`, as unit tests of the crate.
