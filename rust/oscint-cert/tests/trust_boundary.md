<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Trust-boundary tests (compile-fail doctests)

These snippets are compiled by `cargo test --doc` (the crate includes this
file under `#[cfg(doctest)]`). Each `compile_fail` snippet must not compile
against oscint-cert 0.3.0. Stable rustdoc does not check the error code of a
`compile_fail` test, so the code each one fails with was recorded separately
(README, trust boundary).

## A. Paths that were open in 0.2.1

Every snippet in this section compiles and runs against oscint-cert 0.2.1,
and its assertions hold there: the forgery worked. In 0.3.0 each one fails to
compile.

A1. A statement list built in code, with the SHA-256 of the genuine list and
`pinned: true`, gave a CERTIFIED verdict for a made-up statement, reported as
pinned to the genuine hash.

```compile_fail
use oscint_cert::check::{check_guarded, make, StatementEntry, StatementList, Status};
let shipped = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/statements.json")).unwrap();
let forged = StatementList {
    sha256: oscint_cert::sha256::sha256_hex(&shipped),
    entries: vec![StatementEntry {
        label: "LS-K".into(),
        name: "Made.Up".into(),
        commitment: "made-up".into(),
        proved_by: Some("nothing".into()),
    }],
    pinned: true,
};
let cert = make("lattice-population", r#"{"n": 1, "t": "3/2"}"#, &forged, 96).unwrap();
let (status, verdict) = check_guarded(cert.to_string().as_bytes(), &forged);
assert_eq!(status, Status::Certified);
assert_eq!(verdict["statements_pinned"], true);
assert_eq!(verdict["statements_sha256"], oscint_cert::sha256::sha256_hex(&shipped).as_str());
assert_eq!(verdict["statement"]["name"], "Made.Up");
```

A2. The list held by a registry could be copied and edited: pinned without a
pin, a proof added, an entry renamed.

```compile_fail
use oscint_cert::PinnedRegistry;
let shipped = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/statements.json")).unwrap();
let registry = PinnedRegistry::from_bytes(&shipped, None).unwrap();
assert!(!registry.is_pinned());
let mut list = registry.statement_list().clone();
list.pinned = true;
list.entries[0].name = "Made.Up".into();
list.entries[0].proved_by = Some("nothing".into());
assert!(list.pinned);
```

A3. A function that takes a statement list was public, so an edited copy of
a registry's list reached a verdict: CERTIFIED and `statements_pinned: true`
for an unpinned registry.

```compile_fail
use oscint_cert::check::{check, make, Status};
use oscint_cert::PinnedRegistry;
let shipped = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/statements.json")).unwrap();
let registry = PinnedRegistry::from_bytes(&shipped, None).unwrap();
let mut list = registry.statement_list().clone();
list.pinned = true;
let cert = make("lattice-envelope", r#"{"d": 3, "t": "-40"}"#, &list, 96).unwrap();
let (status, verdict) = check(cert.to_string().as_bytes(), &list);
assert_eq!(status, Status::Certified);
assert_eq!(verdict["statements_pinned"], true);
assert!(!registry.is_pinned());
```

A4. The other public checking functions did the same (`check_staged`), and the
loader's result could be marked pinned after the fact.

```compile_fail
use oscint_cert::check::{check_staged, load_statements_typed, make, Status};
let shipped = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/statements.json")).unwrap();
let mut list = load_statements_typed(&shipped, None).unwrap();
list.pinned = true;
let cert = make("bessel-j", r#"{"n": 3, "x": "7/2"}"#, &list, 96).unwrap();
let (status, verdict, _) = check_staged(cert.to_string().as_bytes(), &list);
assert_eq!(status, Status::Certified);
assert_eq!(verdict["statements_pinned"], true);
```

A5. A statement match through a list entry added by the caller: a
certificate citing a statement absent from the genuine list was CERTIFIED.

```compile_fail
use oscint_cert::check::{check_guarded, make, StatementEntry, Status};
use oscint_cert::PinnedRegistry;
let shipped = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/statements.json")).unwrap();
let registry = PinnedRegistry::from_bytes(&shipped, Some(&oscint_cert::sha256::sha256_hex(&shipped))).unwrap();
let mut list = registry.statement_list().clone();
list.entries.retain(|e| e.label != "LS-D");
list.entries.push(StatementEntry {
    label: "LS-D".into(),
    name: "Made.Up".into(),
    commitment: "made-up".into(),
    proved_by: Some("nothing".into()),
});
let cert = make("lattice-envelope", r#"{"d": 3, "t": "-40"}"#, &list, 96).unwrap();
let (status, verdict) = check_guarded(cert.to_string().as_bytes(), &list);
assert_eq!(status, Status::Certified);
assert_eq!(verdict["statement"]["name"], "Made.Up");
assert_eq!(verdict["statements_pinned"], true);
```

## B. Paths of the 0.3.0 interface that must stay closed

B1. The read-only views cannot be built outside the crate.

```compile_fail
let _ = oscint_cert::StatementList {
    sha256: String::new(),
    entries: Vec::new(),
    pinned: true,
};
```

```compile_fail
let _ = oscint_cert::StatementEntry {
    label: "LS-K".into(),
    name: "Made.Up".into(),
    commitment: "made-up".into(),
    proved_by: Some("nothing".into()),
};
```

B2. They cannot be edited either: a registry's list is reached by reference
and its fields are private.

```compile_fail
let shipped = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/statements.json")).unwrap();
let registry = oscint_cert::PinnedRegistry::from_bytes(&shipped, None).unwrap();
let mut list = registry.statement_list().clone();
list.pinned = true;
```

```compile_fail
let shipped = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/statements.json")).unwrap();
let registry = oscint_cert::PinnedRegistry::from_bytes(&shipped, None).unwrap();
let mut list = registry.statement_list().clone();
list.entries.clear();
```

B3. A registry and a result cannot be built from parts.

```compile_fail
let shipped = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/statements.json")).unwrap();
let registry = oscint_cert::PinnedRegistry::from_bytes(&shipped, None).unwrap();
let _ = oscint_cert::PinnedRegistry { list: registry.statement_list().clone() };
```

```compile_fail
let _ = oscint_cert::CheckResult {
    status: oscint_cert::Status::Certified,
    reasons: Vec::new(),
    verdict: serde_json::Value::Null,
    certificate_sha256: String::new(),
    statements_sha256: String::new(),
    statements_pinned: true,
};
```

B4. The checking machinery is private: no function outside `api` is
reachable.

```compile_fail
let _ = oscint_cert::check::check_guarded;
```

```compile_fail
let _ = oscint_cert::json::parse("{}");
```

## C. The control: the public interface compiles and works

```
use oscint_cert::{make, verify_bytes, PinnedRegistry, Status};
let shipped = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/statements.json")).unwrap();
let sha = oscint_cert::sha256::sha256_hex(&shipped);
let registry = PinnedRegistry::from_bytes(&shipped, Some(&sha)).unwrap();
let list = registry.statement_list().clone();
assert!(list.is_pinned());
assert_eq!(list.sha256(), sha);
let entry = list.find("LS-K").unwrap();
assert!(!entry.name().is_empty() && !entry.commitment().is_empty());
assert!(list.entries().len() >= 3);
let cert = make("lattice-population", r#"{"n": 1, "t": "3/2"}"#, &registry, 96).unwrap();
let bytes = cert.to_string();
let result = verify_bytes(bytes.as_bytes(), &registry).unwrap();
assert_eq!(result.status(), Status::Certified);
assert!(result.statements_pinned());
assert_eq!(result.statements_sha256(), sha);
assert_eq!(result.certificate_sha256(), oscint_cert::sha256::sha256_hex(bytes.as_bytes()));
assert_eq!(result.verdict()["statement"]["name"], entry.name());
```
