// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! Regression tests of the contract-conformance audit of version 0.2.1:
//! rule 1 before rule 2 across the whole certificate (INT-04), JSON floats
//! and huge integer tokens (INT-07), and inputs that must give a REJECTED
//! verdict, never a crash or a hang.

use crate::check::{check, check_staged, make, Stage, StatementList, Status};
use crate::{verify_bytes, PinnedRegistry};
use serde_json::{json, Value};
use std::time::{Duration, Instant};

const SHIPPED: &[u8] = include_bytes!("../../tests/data/statements.json");

fn stmts() -> StatementList {
    PinnedRegistry::from_bytes(SHIPPED, None)
        .expect("shipped list")
        .statement_list()
        .clone()
}

const VDC: &str = r#"{"phase": [{"amp": "1", "freq": 1, "fn": "cos"}, {"amp": "-1/8", "freq": 2, "fn": "sin"}],
                      "order": 2, "a": "0", "b": "1/4", "mu": "0.4", "t": "7"}"#;

fn good(kind: &str) -> Value {
    let inputs = match kind {
        "bessel-j" => r#"{"n": 3, "x": "7/2"}"#,
        "lattice-population" => r#"{"n": -2, "t": "1.25"}"#,
        "lattice-envelope" => r#"{"d": 3, "t": "-40"}"#,
        _ => VDC,
    };
    make(kind, inputs, &stmts(), 96).expect("certificate")
}

fn set(cert: &Value, pointer: &str, value: Value) -> Value {
    let mut c = cert.clone();
    *c.pointer_mut(pointer).unwrap_or_else(|| panic!("no {pointer}")) = value;
    c
}

/// Replaces the JSON value at `pointer` by the raw token `token` (which
/// need not be valid JSON), so that number spellings reach the checker as
/// written.
fn with_token(cert: &Value, pointer: &str, token: &str) -> String {
    let marker = "\"@@TOKEN@@\"";
    set(cert, pointer, json!("@@TOKEN@@"))
        .to_string()
        .replace(marker, token)
}

fn status_of(text: &str) -> (Status, Value) {
    check(text.as_bytes(), &stmts())
}

fn assert_status(text: &str, expect: Status, what: &str) -> Value {
    let (st, v) = status_of(text);
    assert_eq!(st, expect, "{what}: {}", v["reasons"]);
    assert_eq!(v["recomputed"], Value::Null, "{what}");
    v
}

#[test]
fn the_leads_reproduced_cases_stay_as_they_are() {
    let bessel = good("bessel-j");
    let cases: Vec<(String, Status)> = vec![
        (
            with_token(&bessel, "/inputs/x", &format!("\"{}\"", "x".repeat(101))),
            Status::Rejected,
        ),
        (
            with_token(&bessel, "/inputs/x", &format!("\"1/{}\"", "0".repeat(100))),
            Status::Rejected,
        ),
        (
            with_token(&bessel, "/inputs/n", &format!("1{}", "0".repeat(300))),
            Status::Rejected,
        ),
        (
            with_token(&bessel, "/inputs/n", &format!("-1{}", "0".repeat(300))),
            Status::Rejected,
        ),
        (
            with_token(&set(&bessel, "/inputs/n", json!(10001)), "/claim/lo", "\"bad\""),
            Status::Rejected,
        ),
        (with_token(&bessel, "/inputs/n", "10001"), Status::Unresolved),
        (with_token(&bessel, "/inputs/n", "true"), Status::Rejected),
        (with_token(&bessel, "/inputs/n", "1.0"), Status::Rejected),
    ];
    for (i, (text, expect)) in cases.iter().enumerate() {
        assert_status(text, *expect, &format!("case {i}"));
    }
}

/// A lone surrogate in a string (`"\ud800"`): unspecified in revision 3
/// (Rust 0.2.1 refused it through serde_json); REJECTED by contract 0.2,
/// section 1, now decided by the crate's own JSON reader (see
/// `json::tests::surrogate_escapes_are_decided_by_this_reader`).
#[test]
fn a_lone_surrogate_in_the_producer_is_rejected() {
    let bessel = good("bessel-j");
    for token in [r#""\ud800""#, r#""\udc00""#, r#""a\ud800b""#, r#""\ud800A""#] {
        let text = with_token(&bessel, "/producer", token);
        let v = assert_status(&text, Status::Rejected, token);
        let reason = v["reasons"][0].as_str().expect("reason");
        assert!(reason.contains("not valid JSON"), "{token}: {reason}");
        assert!(reason.contains("surrogate"), "{token}: {reason}");
        assert_eq!(v["kind"], Value::Null);
    }
    // a surrogate pair is an ordinary character
    let text = with_token(&bessel, "/producer", r#""😀""#);
    assert_eq!(status_of(&text).0, Status::Certified);
}

fn small_term() -> Value {
    json!({"amp": "1/1000", "freq": 1, "fn": "cos"})
}

/// INT-04: a malformed field anywhere decides before a limit of the checker
/// found earlier in the certificate (65 terms, |freq| > 1000, order > 16).
#[test]
fn int04_rule_1_decides_across_the_whole_certificate() {
    let cert = good("vdc-hypothesis");
    let phase = cert["inputs"]["phase"].as_array().expect("phase").clone();
    // (name, the malformed term as JSON text)
    let malformed: Vec<(&str, String)> = vec![
        (
            "extra key",
            r#"{"amp": "1", "freq": 1, "fn": "cos", "x": 1}"#.into(),
        ),
        ("missing key", r#"{"amp": "1", "fn": "cos"}"#.into()),
        ("bad numeral", r#"{"amp": "1/0", "freq": 1, "fn": "cos"}"#.into()),
        (
            "bad numeral, long",
            format!(r#"{{"amp": "+{}", "freq": 1, "fn": "cos"}}"#, "1".repeat(5000)),
        ),
        ("other fn", r#"{"amp": "1", "freq": 1, "fn": "tan"}"#.into()),
        ("freq 1.0", r#"{"amp": "1", "freq": 1.0, "fn": "cos"}"#.into()),
        ("freq 1e0", r#"{"amp": "1", "freq": 1e0, "fn": "cos"}"#.into()),
        ("freq string", r#"{"amp": "1", "freq": "1", "fn": "cos"}"#.into()),
        (
            "freq of 301 digits",
            format!(r#"{{"amp": "1", "freq": 1{}, "fn": "cos"}}"#, "0".repeat(300)),
        ),
        ("not an object", "[]".into()),
    ];
    let phase_text = |terms: &[Value], last: &str| {
        let mut items: Vec<String> = terms.iter().map(Value::to_string).collect();
        items.push(last.to_string());
        format!("[{}]", items.join(", "))
    };
    for (name, bad) in &malformed {
        // 65 terms, the 65th malformed
        let mut terms = phase.clone();
        terms.extend(std::iter::repeat(small_term()).take(62));
        assert_eq!(terms.len(), 64);
        let text = with_token(&cert, "/inputs/phase", &phase_text(&terms, bad));
        assert_status(&text, Status::Rejected, &format!("65 terms, last {name}"));
        // 200 terms, the last malformed
        let mut terms = phase.clone();
        terms.extend(std::iter::repeat(small_term()).take(197));
        let text = with_token(&cert, "/inputs/phase", &phase_text(&terms, bad));
        assert_status(&text, Status::Rejected, &format!("200 terms, last {name}"));
        // |freq| > 1000 first, a malformed term after it
        let terms = vec![json!({"amp": "1", "freq": 1001, "fn": "cos"}), phase[0].clone()];
        let text = with_token(&cert, "/inputs/phase", &phase_text(&terms, bad));
        assert_status(&text, Status::Rejected, &format!("freq 1001, then {name}"));
        // order > 16, a malformed term
        let c = set(&cert, "/inputs/order", json!(17));
        let text = with_token(&c, "/inputs/phase", &phase_text(&phase, bad));
        assert_status(&text, Status::Rejected, &format!("order 17, then {name}"));
    }
    // order > 16 with a malformed field elsewhere in the certificate
    let o17 = set(&cert, "/inputs/order", json!(17));
    let elsewhere: Vec<(&str, String)> = vec![
        ("claim.bound.lo float", with_token(&o17, "/claim/bound/lo", "1e5")),
        (
            "claim.bound.hi malformed",
            with_token(&o17, "/claim/bound/hi", "\"1/0\""),
        ),
        ("claim.holds false", with_token(&o17, "/claim/holds", "false")),
        (
            "claim extra key",
            with_token(
                &o17,
                "/claim",
                r#"{"holds": true, "bound": {"lo": "0", "hi": "9"}, "x": 0}"#,
            ),
        ),
        ("assumptions", with_token(&o17, "/assumptions", "[]")),
        ("commitment", with_token(&o17, "/statement/commitment", "\"00\"")),
        ("producer", with_token(&o17, "/producer", "1")),
        (
            "format",
            // contract 0.2, section 6: "oscint-certificate/0.2" is a valid
            // format since 0.3.0, and 0.3 is one since 0.5.0 (contract 0.3,
            // section 9: the authorised edit), so the malformed one is now 0.4
            with_token(&o17, "/format", "\"oscint-certificate/0.4\""),
        ),
        ("mu = 0", with_token(&o17, "/inputs/mu", "\"0\"")),
        ("t malformed", with_token(&o17, "/inputs/t", "\"7.\"")),
        ("a > b", with_token(&o17, "/inputs/a", "\"1\"")),
        ("empty phase", with_token(&o17, "/inputs/phase", "[]")),
        (
            "extra top-level key",
            o17.to_string().replacen('{', r#"{"extra": 0, "#, 1),
        ),
    ];
    for (name, text) in &elsewhere {
        assert_status(text, Status::Rejected, &format!("order 17 and {name}"));
    }
    // each limit alone: UNRESOLVED by rule 2
    let mut terms = phase.clone();
    terms.extend(std::iter::repeat(small_term()).take(63));
    let alone: Vec<(&str, String)> = vec![
        (
            "65 terms",
            set(&cert, "/inputs/phase", Value::Array(terms)).to_string(),
        ),
        ("order 17", o17.to_string()),
        (
            "freq 1001",
            set(&cert, "/inputs/phase/0/freq", json!(1001)).to_string(),
        ),
    ];
    for (name, text) in &alone {
        let (st, v, stage) = check_staged(text.as_bytes(), &stmts());
        assert_eq!((st, stage), (Status::Unresolved, Stage::Range), "{name}: {v}");
    }
}

/// INT-07: a JSON float token anywhere a string or an integer is required
/// is REJECTED; so is an integer token of more than 300 digits, however
/// long, whether or not serde_json could hold it as an f64.
#[test]
fn int07_float_tokens_and_huge_integer_tokens() {
    let floats = [
        "1e400",
        "-1e400",
        "-0.0",
        "0.0",
        "1E5",
        "1e5",
        "1.0",
        "1e0",
        "1E+2",
        "1e-2",
        "0e999999999",
        "-1e-400",
        "2.5",
        "123456789012345678901234567890.5",
    ];
    let slots: Vec<(&str, Vec<&str>)> = vec![
        (
            "bessel-j",
            vec![
                "/inputs/n",
                "/inputs/x",
                "/claim/lo",
                "/claim/hi",
                "/producer",
                "/kind",
                "/format",
            ],
        ),
        (
            "lattice-population",
            vec![
                "/inputs/n",
                "/inputs/t",
                "/statement/commitment",
                "/assumptions/0",
            ],
        ),
        ("lattice-envelope", vec!["/inputs/d", "/inputs/t", "/claim/lo"]),
        (
            "vdc-hypothesis",
            vec![
                "/inputs/order",
                "/inputs/phase/0/freq",
                "/inputs/phase/1/amp",
                "/inputs/a",
                "/inputs/mu",
                "/claim/bound/hi",
                "/claim/holds",
            ],
        ),
    ];
    for (kind, pointers) in &slots {
        let cert = good(kind);
        for pointer in pointers {
            for token in floats {
                let text = with_token(&cert, pointer, token);
                assert_status(&text, Status::Rejected, &format!("{kind} {pointer} = {token}"));
            }
        }
    }
    // integer tokens of 301 digits and more: malformed, never read as f64
    // (serde_json is built without arbitrary_precision: up to 308 digits it
    // holds such a token as an f64, beyond that it refuses the text; the
    // checker decides on the literal digits in both cases)
    let cert = good("bessel-j");
    for digits in [301usize, 305, 308, 309, 310, 400, 5000, 100_000] {
        for sign in ["", "-"] {
            let token = format!("{sign}1{}", "0".repeat(digits - 1));
            let text = with_token(&cert, "/inputs/n", &token);
            let v = assert_status(&text, Status::Rejected, &format!("n of {digits} digits"));
            let reason = v["reasons"][0].as_str().expect("reason");
            assert!(
                reason.contains("digits is malformed") || reason.contains("number out of range"),
                "{digits}: {reason}"
            );
        }
    }
    // 300 digits: an integer, outside the supported range
    let text = with_token(&cert, "/inputs/n", &format!("1{}", "0".repeat(299)));
    assert_status(&text, Status::Unresolved, "n of 300 digits");
    // the same for the other integer fields
    let vdc = good("vdc-hypothesis");
    for pointer in ["/inputs/order", "/inputs/phase/0/freq"] {
        let text = with_token(&vdc, pointer, &format!("1{}", "0".repeat(4999)));
        assert_status(&text, Status::Rejected, pointer);
    }
    let env = good("lattice-envelope");
    let text = with_token(&env, "/inputs/d", &format!("1{}", "0".repeat(4999)));
    assert_status(&text, Status::Rejected, "d of 5000 digits");
}

/// Bad content is a REJECTED verdict: never a panic, an abort or a stack
/// overflow, and in time.
#[test]
fn hostile_texts_are_rejected_verdicts() {
    let good_text = good("bessel-j").to_string();
    let mut cases: Vec<(&str, Vec<u8>)> = vec![
        ("empty", Vec::new()),
        ("whitespace only", b" \n\t ".to_vec()),
        ("null", b"null".to_vec()),
        ("bom", [b"\xef\xbb\xbf".as_slice(), good_text.as_bytes()].concat()),
        ("utf-16 mark", b"\xff\xfe{}".to_vec()),
        ("nul only", b"\x00".to_vec()),
        (
            "nul after the certificate",
            [good_text.as_bytes(), b"\x00"].concat(),
        ),
        (
            "raw nul in a string",
            good_text.replacen("oscint-cert-rs", "\u{0}", 1).into_bytes(),
        ),
        (
            "raw newline in a string",
            good_text.replacen("oscint-cert-rs", "a\nb", 1).into_bytes(),
        ),
        ("not utf-8 in a string", {
            let mut b = good_text.clone().into_bytes();
            let at = good_text.find("oscint-cert-rs").expect("producer");
            b[at] = 0xff;
            b
        }),
        ("deep arrays, open", b"[".repeat(100_000)),
        (
            "deep arrays, closed",
            [b"[".repeat(100_000), b"]".repeat(100_000)].concat(),
        ),
        (
            "deep objects",
            [b"{\"a\":".repeat(100_000), b"1".to_vec(), b"}".repeat(100_000)].concat(),
        ),
        (
            "deep in the producer",
            with_token(
                &good("bessel-j"),
                "/producer",
                &format!("{}{}", "[".repeat(200), "]".repeat(200)),
            )
            .into_bytes(),
        ),
        ("unterminated string", b"{\"a\": \"".to_vec()),
        ("lone backslash", b"\"\\".to_vec()),
    ];
    // overlong encoding of '/' (0xC0 0xAF) inside a string
    let mut overlong = good_text.clone().into_bytes();
    let at = good_text.find("oscint-cert-rs").expect("producer");
    overlong.splice(at..at + 1, [0xC0, 0xAF]);
    cases.push(("overlong utf-8 in a string", overlong));
    for (name, bytes) in cases {
        let start = Instant::now();
        let result = std::panic::catch_unwind(|| check(&bytes, &stmts()));
        let (st, v) = result.unwrap_or_else(|_| panic!("{name}: the checker panicked"));
        assert_eq!(st, Status::Rejected, "{name}: {}", v["reasons"]);
        assert!(!v["reasons"].as_array().expect("reasons").is_empty(), "{name}");
        assert!(
            start.elapsed() < Duration::from_secs(5),
            "{name}: {:?}",
            start.elapsed()
        );
    }
}

/// An object with very many keys is read in time n log n: the duplicate-key
/// test was quadratic before 0.2.1 (a 50 MB object of 4.5 million keys ran
/// for more than ten minutes).
#[test]
fn an_object_with_many_keys_is_read_in_time() {
    let cert = good("bessel-j");
    let keys: Vec<String> = (0..300_000).map(|i| format!("\"k{i}\": 0")).collect();
    let text = with_token(&cert, "/producer", &format!("{{{}}}", keys.join(", ")));
    let start = Instant::now();
    let (st, v) = status_of(&text);
    assert_eq!(st, Status::Rejected, "{}", v["reasons"]);
    assert!(start.elapsed() < Duration::from_secs(10), "{:?}", start.elapsed());
    // a duplicate at the very end of such an object is still found
    let mut with_dup = keys.clone();
    with_dup.push("\"k7\": 1".into());
    let text = format!("{{{}}}", with_dup.join(", "));
    let err = crate::json::parse(&text).expect_err("duplicate");
    assert!(err.contains("duplicate object key \"k7\""), "{err}");
    // and an extra top-level key with many members is REJECTED as well
    let text = cert
        .to_string()
        .replacen('{', &format!("{{\"extra\": {{{}}}, ", keys.join(", ")), 1);
    assert_eq!(status_of(&text).0, Status::Rejected);
}

/// Long strings and numerals are read in linear time and do not change a
/// decision: a producer of almost 1 MiB is ignored, a numeral of almost
/// 1 MiB is beyond the supported range (UNRESOLVED) unless it decides rule
/// 1 by its sign. Up to 0.2.1 this test used 10 MB; contract 0.2, section
/// 5, makes a certificate of more than 1 MiB a transport error, which is
/// tested at 10 MB here too.
#[test]
fn long_strings_and_numerals() {
    let cert = good("bessel-j");
    let registry = PinnedRegistry::from_bytes(SHIPPED, None).expect("list");
    const LONG: usize = 1_040_000;
    let long = "p".repeat(LONG);
    let text = set(&cert, "/producer", json!(long)).to_string();
    assert!(text.len() <= crate::MAX_CERTIFICATE_BYTES);
    assert_eq!(
        verify_bytes(text.as_bytes(), &registry)
            .expect("within the limit")
            .status(),
        Status::Certified
    );
    let ten_mb = set(&cert, "/producer", json!("p".repeat(10_000_000))).to_string();
    assert_eq!(
        verify_bytes(ten_mb.as_bytes(), &registry).expect_err("10 MB"),
        crate::TransportError::CertificateTooLarge {
            limit: crate::MAX_CERTIFICATE_BYTES
        }
    );
    let cases = [
        ("/inputs/x", "1".repeat(LONG), Status::Unresolved),
        ("/inputs/x", format!("1/{}", "3".repeat(LONG)), Status::Unresolved),
        ("/claim/hi", format!("-{}", "1".repeat(LONG)), Status::Rejected),
        ("/claim/lo", format!("{}x", "1".repeat(LONG)), Status::Rejected),
    ];
    for (pointer, numeral, expect) in cases {
        let text = set(&cert, pointer, json!(numeral)).to_string();
        assert!(text.len() <= crate::MAX_CERTIFICATE_BYTES);
        let start = Instant::now();
        let r = verify_bytes(text.as_bytes(), &registry).expect("within the limit");
        assert_eq!(r.status(), expect, "{pointer}: {:?}", r.reasons());
        assert!(
            start.elapsed() < Duration::from_secs(10),
            "{pointer}: {:?}",
            start.elapsed()
        );
    }
}
