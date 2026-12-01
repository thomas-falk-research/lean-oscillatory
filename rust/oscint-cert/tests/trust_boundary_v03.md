<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Trust-boundary tests of contract 0.3 (compile-fail doctests)

These snippets are compiled by `cargo test --doc` (the crate includes this
file under `#[cfg(doctest)]`), against the library as a dependency sees it:
built without `cfg(test)`. Each `compile_fail` snippet must not compile
against oscint-cert 0.5.0. Stable rustdoc does not check the error code of a
`compile_fail` test; the code each one fails with is recorded after it (each
was compiled on its own against 0.5.0).

## D. The activation of `hop-entry` cannot be reached from outside

D1. The test-only activation path does not exist outside the crate's own
unit-test build (`#[cfg(test)]`), and is crate-private within it (E0425:
not found).

```compile_fail
let _ = oscint_cert::api::verify_bytes_activation_test;
```

D2. The activation constant, the build that carries it and the checking
function that takes a build are in the private module `check` (E0603).

```compile_fail
let _ = oscint_cert::check::HOP_ENTRY_ACTIVATED;
```

```compile_fail
let _ = oscint_cert::check::Build { hop_entry_activated: true, checker: "x" };
```

```compile_fail
let _ = oscint_cert::check::check_guarded_with;
```

D3. `VerifyOptions` has no activation field (E0560).

```compile_fail
let _ = oscint_cert::VerifyOptions { acceptance: None, require_format_03: false, activated: true };
```

## E. An acceptance is made only from bytes, a pin and a pinned registry

E1. `PinnedAcceptance` has private fields (E0451) and no other constructor
(E0599).

```compile_fail
let _ = oscint_cert::PinnedAcceptance { table: unimplemented!() };
```

```compile_fail
let _ = oscint_cert::PinnedAcceptance::from_entries(Vec::new());
```

E2. The manifest reader is in the private module `accept` (E0603).

```compile_fail
let _ = oscint_cert::accept::read_acceptance;
```

## F. The control: the public interface of 0.3 compiles and works

```
use oscint_cert::{verify_bytes_with, PinnedAcceptance, PinnedRegistry, Status, VerifyOptions};
let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../docs/contract/fixtures-v0.3");
let list = std::fs::read(format!("{dir}/statements.json")).unwrap();
let manifest = std::fs::read(format!("{dir}/m-all.json")).unwrap();
let sha = |b: &[u8]| oscint_cert::sha256::sha256_hex(b);
let registry = PinnedRegistry::from_bytes(&list, Some(&sha(&list))).unwrap();
let acceptance = PinnedAcceptance::from_bytes(&manifest, &sha(&manifest), &registry).unwrap();
let options = VerifyOptions { acceptance: Some(&acceptance), require_format_03: true };
let cert = std::fs::read(format!("{dir}/c-le-0.3.json")).unwrap();
let r = verify_bytes_with(&cert, &registry, &options).unwrap();
assert_eq!(r.status(), Status::Certified);
assert_eq!(r.verdict()["accepted"], true);
let hop = std::fs::read(format!("{dir}/c-he-0.3.json")).unwrap();
let r = verify_bytes_with(&hop, &registry, &options).unwrap();
assert_eq!(r.status(), Status::Unresolved);
```
