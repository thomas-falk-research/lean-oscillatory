// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! The typed library interface (`oscint_cert::api`) gives the verdict the
//! command line gives: same status, same exit code, same bytes on standard
//! output, for a corpus with every kind and every status, pinned and not.

use num_rational::BigRational;
use oscint_cert::check::{compute, kind_spec, make, read_inputs, Findings, StatementsError};
use oscint_cert::json;
use oscint_cert::num::fmt_ratio;
use oscint_cert::{kinds, verify_bytes, PinnedRegistry, Status};
use serde_json::{json, Value};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

const BIN: &str = env!("CARGO_BIN_EXE_oscint-cert");
const SHIPPED: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/statements.json");

fn scratch(name: &str, content: &[u8]) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("api");
    std::fs::create_dir_all(&dir).expect("scratch directory");
    let path = dir.join(name);
    std::fs::write(&path, content).expect("scratch file");
    path
}

/// Runs the binary; returns (exit code, stdout, stderr) as bytes.
fn run(args: &[&str], stdin: &[u8]) -> (i32, Vec<u8>, Vec<u8>) {
    let mut child = Command::new(BIN)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn");
    match child.stdin.take().expect("stdin").write_all(stdin) {
        Ok(()) => {}
        Err(e) if e.kind() == std::io::ErrorKind::BrokenPipe => {}
        Err(e) => panic!("write: {e}"),
    }
    let out = child.wait_with_output().expect("wait");
    (out.status.code().expect("exit code"), out.stdout, out.stderr)
}

fn set(cert: &Value, pointer: &str, value: Value) -> Value {
    let mut c = cert.clone();
    *c.pointer_mut(pointer).unwrap_or_else(|| panic!("no {pointer}")) = value;
    c
}

/// A statement list without the proof of one label.
fn without_proof(shipped: &[u8], label: &str) -> Vec<u8> {
    let mut v: Value = serde_json::from_slice(shipped).expect("json");
    for entry in v["statements"].as_array_mut().expect("statements") {
        if entry["label"] == json!(label) {
            entry["proved_by"] = Value::Null;
        }
    }
    serde_json::to_vec_pretty(&v).expect("json")
}

/// (name, certificate bytes, expected status) for every kind and every status.
fn corpus(list: &PinnedRegistry) -> Vec<(String, Vec<u8>, Status)> {
    let stmts = list.statement_list();
    let good = |kind: &str, inputs: &str| make(kind, inputs, stmts, 96).expect("certificate");
    let vdc = r#"{"phase": [{"amp": "1", "freq": 1, "fn": "cos"}, {"amp": "-1/8", "freq": 2, "fn": "sin"}],
                  "order": 2, "a": "0", "b": "1/4", "mu": "0.4", "t": "7"}"#;
    let bases: Vec<(&str, Value, &str, &str, Value)> = vec![
        // kind, certificate, claim slot, an input pointer, an input beyond the supported range
        (
            "bessel-j",
            good("bessel-j", r#"{"n": 3, "x": "7/2"}"#),
            "/claim",
            "/inputs/n",
            json!(10001),
        ),
        (
            "lattice-population",
            good("lattice-population", r#"{"n": -2, "t": "1.25"}"#),
            "/claim",
            "/inputs/t",
            json!("201"),
        ),
        (
            "lattice-envelope",
            good("lattice-envelope", r#"{"d": 3, "t": "-40"}"#),
            "/claim",
            "/inputs/d",
            json!(65),
        ),
        (
            "vdc-hypothesis",
            good("vdc-hypothesis", vdc),
            "/claim/bound",
            "/inputs/order",
            json!(17),
        ),
    ];
    let mut out: Vec<(String, Vec<u8>, Status)> = Vec::new();
    let mut push = |name: String, cert: &Value, st: Status| {
        out.push((name, serde_json::to_vec_pretty(cert).expect("json"), st));
    };
    for (kind, cert, slot, input, beyond) in &bases {
        push(format!("{kind}-certified"), cert, Status::Certified);
        push(
            format!("{kind}-rejected-disjoint"),
            &set(cert, slot, json!({"lo": "1000", "hi": "1001"})),
            Status::Rejected,
        );
        push(
            format!("{kind}-rejected-float"),
            &set(
                cert,
                &format!("{slot}/lo"),
                serde_json::from_str("0.5").expect("float token"),
            ),
            Status::Rejected,
        );
        push(
            format!("{kind}-rejected-assumptions"),
            &set(cert, "/assumptions", json!(["x"])),
            Status::Rejected,
        );
        push(
            format!("{kind}-unresolved-range"),
            &set(cert, input, beyond.clone()),
            Status::Unresolved,
        );
        let wide = set(cert, slot, json!({"lo": "-1000", "hi": "1000"}));
        push(format!("{kind}-certified-wide"), &wide, Status::Certified);
    }
    // a claim ending at the midpoint of the checker's 512-bit enclosure:
    // neither contained nor disjoint at either precision
    let bessel = &bases[0].1;
    let spec = kind_spec("bessel-j").expect("kind");
    let mut f = Findings::default();
    let inputs = read_inputs(
        spec,
        &json::parse(r#"{"n": 3, "x": "7/2"}"#).expect("json"),
        &mut f,
    )
    .expect("inputs");
    let (lo2, hi2) = compute(&inputs, 512)
        .expect("compute")
        .to_ratios()
        .expect("ratios");
    let cut = fmt_ratio(&((&lo2 + &hi2) / BigRational::from_integer(2.into())));
    push(
        "bessel-j-unresolved-straddling".into(),
        &set(bessel, "/claim", json!({"lo": "-1", "hi": cut})),
        Status::Unresolved,
    );
    // the hypothesis: FAIL (REJECTED) and undecided (UNRESOLVED)
    let cos = |mu: &str, b: &str| {
        format!(
            r#"{{"phase": [{{"amp": "-1", "freq": 1, "fn": "cos"}}, {{"amp": "1/8", "freq": 2, "fn": "cos"}}], "order": 2, "a": "-1", "b": "{b}", "mu": "{mu}", "t": "2"}}"#
        )
    };
    let nd = good("vdc-hypothesis", &cos("0.499999999999", "3/2"));
    push("vdc-certified-near".into(), &nd, Status::Certified);
    push(
        "vdc-rejected-hypothesis".into(),
        &set(&nd, "/inputs/mu", json!("0.500000000001")),
        Status::Rejected,
    );
    push(
        "vdc-unresolved-hypothesis".into(),
        &set(&nd, "/inputs/mu", json!("1/2")),
        Status::Unresolved,
    );
    // files that are not certificates
    for (name, bytes) in [
        ("empty", b"".to_vec()),
        ("null", b"null".to_vec()),
        ("bom", b"\xef\xbb\xbf{}".to_vec()),
        ("not-utf8", b"\xff\xfe{}".to_vec()),
        ("nul", b"\x00".to_vec()),
        ("deep", b"[".repeat(100_000)),
        ("lone-surrogate", br#"{"producer": "\ud800"}"#.to_vec()),
    ] {
        out.push((format!("not-a-certificate-{name}"), bytes, Status::Rejected));
    }
    out
}

/// API and command line agree on `bytes` checked against the list at `list_path`.
fn assert_same(name: &str, bytes: &[u8], list_path: &str, registry: &PinnedRegistry, expect: Status) {
    let api = verify_bytes(bytes, registry);
    assert_eq!(api.status(), expect, "{name}: {}", api.verdict());
    let path = scratch(&format!("{name}.json"), bytes);
    let mut args = vec!["check", path.to_str().expect("path"), "--statements", list_path];
    let pin;
    if registry.is_pinned() {
        pin = registry.sha256().to_ascii_uppercase();
        args.extend(["--expect-statements-sha256", pin.as_str()]);
    }
    let (code, stdout, stderr) = run(&args, b"");
    assert!(stderr.is_empty(), "{name}: {}", String::from_utf8_lossy(&stderr));
    assert_eq!(code, i32::from(api.exit_code()), "{name}");
    let mut expected = api.verdict_text().into_bytes();
    expected.push(b'\n');
    assert_eq!(
        String::from_utf8_lossy(&stdout),
        String::from_utf8_lossy(&expected),
        "{name}"
    );
    let cli: Value = serde_json::from_slice(&stdout).expect("verdict");
    assert_eq!(&cli, api.verdict(), "{name}");
    assert_eq!(cli["status"], json!(api.status().as_str()));
    assert_eq!(cli["certificate_sha256"], json!(api.certificate_sha256()));
    assert_eq!(
        cli["certificate_sha256"],
        json!(oscint_cert::sha256::sha256_hex(bytes))
    );
    assert_eq!(cli["statements_sha256"], json!(api.statements_sha256()));
    assert_eq!(cli["statements_sha256"], json!(registry.sha256()));
    assert_eq!(cli["statements_pinned"], json!(api.statements_pinned()));
    assert_eq!(api.statements_pinned(), registry.is_pinned());
    let reasons: Vec<String> = serde_json::from_value(cli["reasons"].clone()).expect("reasons");
    assert_eq!(reasons, api.reasons(), "{name}");
    assert_eq!(
        api.reasons().is_empty(),
        api.status() == Status::Certified,
        "{name}"
    );
    assert_eq!(
        cli["checker"],
        json!(concat!("oscint-cert-rs ", env!("CARGO_PKG_VERSION")))
    );
    // standard input gives the same
    let stdin_args: Vec<&str> = args.iter().map(|a| if *a == args[1] { "-" } else { a }).collect();
    let (code_in, stdout_in, _) = run(&stdin_args, bytes);
    assert_eq!((code_in, stdout_in), (code, stdout), "{name} on standard input");
}

#[test]
fn the_api_verdict_is_the_command_line_verdict() {
    let shipped = std::fs::read(SHIPPED).expect("shipped list");
    let unproved = without_proof(&shipped, "LS-K");
    let unproved_path = scratch("statements-without-ls-k-proof.json", &unproved);
    let unproved_path = unproved_path.to_str().expect("path");
    let mut seen = std::collections::BTreeSet::new();
    for pinned in [false, true] {
        let sha = oscint_cert::sha256::sha256_hex(&shipped);
        let registry =
            PinnedRegistry::from_bytes(&shipped, pinned.then_some(sha.as_str())).expect("registry");
        assert_eq!(registry.is_pinned(), pinned);
        assert_eq!(registry.sha256(), sha);
        for (name, bytes, expect) in corpus(&registry) {
            let kind = serde_json::from_slice::<Value>(&bytes)
                .ok()
                .and_then(|v| v["kind"].as_str().map(str::to_string));
            seen.insert((kind, expect.as_str()));
            assert_same(
                &format!("{name}-pinned-{pinned}"),
                &bytes,
                SHIPPED,
                &registry,
                expect,
            );
        }
        // rule 5: a statement without a proof in the list
        let sha = oscint_cert::sha256::sha256_hex(&unproved);
        let registry =
            PinnedRegistry::from_bytes(&unproved, pinned.then_some(sha.as_str())).expect("registry");
        let cert = make(
            "lattice-population",
            r#"{"n": 1, "t": "3/2"}"#,
            registry.statement_list(),
            96,
        )
        .expect("certificate");
        let bytes = serde_json::to_vec(&cert).expect("json");
        assert_same(
            &format!("population-unproved-pinned-{pinned}"),
            &bytes,
            unproved_path,
            &registry,
            Status::Unresolved,
        );
        assert_eq!(
            verify_bytes(&bytes, &registry).verdict()["statement"]["proved_by"],
            Value::Null
        );
    }
    // every kind with every status
    for kind in kinds() {
        for st in ["CERTIFIED", "REJECTED", "UNRESOLVED"] {
            assert!(
                seen.contains(&(Some(kind.to_string()), st)),
                "the corpus has no {st} for {kind}"
            );
        }
    }
}

#[test]
fn registry_errors_are_the_command_lines_exit_code_3() {
    let shipped = std::fs::read(SHIPPED).expect("shipped list");
    let sha = oscint_cert::sha256::sha256_hex(&shipped);
    let cert = scratch("registry-errors-cert.json", b"{}");
    let cert = cert.to_str().expect("path");
    let wrong = "0".repeat(64);
    let cases: Vec<(&str, Vec<u8>, Option<&str>)> = vec![
        ("wrong-digest", shipped.clone(), Some(wrong.as_str())),
        ("short-digest", shipped.clone(), Some("abc")),
        ("not-json", b"{".to_vec(), None),
        ("bom", [b"\xef\xbb\xbf".as_slice(), &shipped].concat(), None),
        ("not-utf8", b"\xff".to_vec(), None),
        ("bare-array", b"[]".to_vec(), None),
        ("other-format", br#"{"format": "oscint-statements 2", "statements": []}"#.to_vec(), None),
        (
            "label-twice",
            br#"{"format": "oscint-statements 1", "statements": [{"label": "a", "name": "n", "commitment": "c"}, {"label": "a", "name": "m", "commitment": "d"}]}"#.to_vec(),
            None,
        ),
        (
            "empty-name",
            br#"{"format": "oscint-statements 1", "statements": [{"label": "a", "name": "", "commitment": "c"}]}"#.to_vec(),
            None,
        ),
        ("not-utf8-but-pinned-wrong", b"\xff".to_vec(), Some(sha.as_str())),
    ];
    for (name, list, expected) in cases {
        let err = PinnedRegistry::from_bytes(&list, expected).expect_err(name);
        match (name, err.kind()) {
            ("wrong-digest" | "not-utf8-but-pinned-wrong", StatementsError::DigestMismatch { .. })
            | ("short-digest", StatementsError::BadExpectedDigest) => {}
            (n, StatementsError::Unusable(_)) if !n.contains("digest") && !n.contains("pinned") => {}
            (n, k) => panic!("{n}: {k:?}"),
        }
        let path = scratch(&format!("registry-errors-{name}.json"), &list);
        let mut args = vec!["check", cert, "--statements", path.to_str().expect("path")];
        if let Some(e) = expected {
            args.extend(["--expect-statements-sha256", e]);
        }
        let (code, stdout, stderr) = run(&args, b"");
        assert_eq!(code, 3, "{name}");
        assert!(stdout.is_empty(), "{name}");
        assert_eq!(
            String::from_utf8_lossy(&stderr),
            format!("oscint-cert: {err}\n"),
            "{name}"
        );
    }
    // a pin in upper case is accepted, as on the command line
    let registry = PinnedRegistry::from_bytes(&shipped, Some(&sha.to_ascii_uppercase())).expect("pinned");
    assert!(registry.is_pinned());
    assert_eq!(registry.sha256(), sha);
}
