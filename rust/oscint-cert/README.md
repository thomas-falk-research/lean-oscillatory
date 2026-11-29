<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# oscint-cert (experimental Rust checker)

Independent Rust implementation of [the OscInt numerical certificate contract](../../docs/contract/certificate-v0.md), not the trust-chain verification tools in `tools/`. Exact BigInt/rational arithmetic, no unsafe code; crate source declares MSRV 1.79 and `publish=false`. Use the intended checkout and pinned dependencies; no crates.io release implied.

```sh
# From rust/oscint-cert/ in the intended checkout:
cargo test --locked --release
cargo build --locked --release
```

Produce an example with the [Python source workflow](../../python/README.md), then inspect the Rust binary's supported CLI before using it. For the existing `check` path use the same raw certificate and registry and independently obtained `--expect-statements-sha256` pin:

```sh
# From rust/oscint-cert/, with CERT_FILE and EXPECTED_SHA set:
./target/release/oscint-cert check "$CERT_FILE" \
  --statements ../../stamps/statements.json --expect-statements-sha256 "$EXPECTED_SHA"
```

If a workspace or CARGO_TARGET_DIR overrides the binary location use the actual build output. Compare status and evidence, not formatted JSON byte identity, across independent Python/Rust checkers. Read the contract for status/exit semantics, assumptions, numerical precision and supported ranges. A producer result, a partial check, or an unresolved result is not certification. A valid verdict is conditional on the verified statement registry, exact model and checker trust; neither implementation is thereby proved correct. No public crate/FFI or arbitrary-stencil kernel support is implied by current source. Report minimal reproducible discrepancies using [support](../../SUPPORT.md) or [security](../../SECURITY.md) as appropriate.

As a library (experimental, 0.2.1): `oscint_cert::PinnedRegistry::from_bytes(raw, Some(expected_sha256))` and
`oscint_cert::verify_bytes(certificate_bytes, &registry)` return a `CheckResult` whose verdict is byte-identical to
the command line's for the same bytes and list (tested in `tests/api.rs`); a registry that is unusable or has the
wrong hash is a `TransportError` (the command line's exit code 3). The crate stays `publish = false`.
