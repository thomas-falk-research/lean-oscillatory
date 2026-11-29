// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! The amendments of contract 0.2, revision 1, tested on the crate's
//! machinery (the command-line tests are `tests/contract_v02.rs`).

use crate::check::{
    cap_reasons, check, check_guarded, check_staged, forced, load_statements, make, Stage, StatementList,
    Status, COMPUTATION_NOT_COMPLETED, MAX_REASONS, MAX_REASON_CHARS,
};
use crate::num::{compare_numerals, read_numeral};
use crate::{verify_bytes, verify_reader, PinnedRegistry, StatementsError, TransportError};
use serde_json::{json, Value};
use std::cmp::Ordering;
use std::io::Read;

const SHIPPED: &[u8] = include_bytes!("../../tests/data/statements.json");

fn stmts() -> StatementList {
    load_statements(SHIPPED).expect("shipped list")
}

fn registry() -> PinnedRegistry {
    PinnedRegistry::from_bytes(SHIPPED, None).expect("shipped list")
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

const KINDS: [&str; 4] = ["bessel-j", "lattice-population", "lattice-envelope", "vdc-hypothesis"];

// ---- section 2 ----

fn cmp(a: &str, b: &str) -> Option<Ordering> {
    let (a, b) = (read_numeral(a).expect("a"), read_numeral(b).expect("b"));
    compare_numerals(&a, &b)
}

#[test]
fn numerals_are_compared_as_section_2_says() {
    let z = |n: usize| "0".repeat(n);
    use Ordering::{Equal as E, Greater as G, Less as L};
    let cases: Vec<(String, String, Option<Ordering>)> = vec![
        // step 1: both of at most 4000 characters, exact (also fractions)
        ("1/3".into(), "0.3333".into(), Some(G)),
        (format!("1/{}", "3".repeat(3998)), format!("2/{}", "3".repeat(3998)), Some(L)),
        (format!("1{}", z(3999)), "9".repeat(4000), Some(L)),
        // step 2: signs, then digits
        (format!("1{}", z(4000)), "-1".into(), Some(G)),
        (format!("-1/{}", "7".repeat(3999)), "1/7".into(), Some(L)),
        (format!("-0/{}", "7".repeat(3999)), "0.0".into(), Some(E)),
        (format!("{}5", z(4000)), "5".into(), Some(E)),
        (format!("{}5", z(4000)), "4.9".into(), Some(G)),
        (format!("5.{}", z(3999)), "5".into(), Some(E)),
        (format!("5.{}1", z(3998)), "5".into(), Some(G)),
        (format!("-5.{}1", z(3997)), "-5".into(), Some(L)),
        (format!("0.{}1", z(3998)), format!("0.{}1", z(3997)), Some(L)),
        (format!("12{}", z(3999)), format!("9{}", z(3999)), Some(G)),
        (format!("-12{}", z(3999)), format!("-9{}", z(3999)), Some(L)),
        // step 3 (with the lead's erratum): a fraction is involved, a
        // numeral is long, the signs are equal and nonzero
        (format!("2/{}", "3".repeat(3999)), format!("1/{}", "3".repeat(3999)), None),
        (format!("1{}", z(4000)), "1/3".into(), None),
        ("1/3".into(), format!("1{}", z(4000)), None),
        (format!("-1.{}", z(3999)), "-1/3".into(), None),
        (format!("1/{}", "3".repeat(3999)), "7".into(), None),
    ];
    for (a, b, want) in cases {
        assert_eq!(cmp(&a, &b), want, "{:.20} vs {:.20}", a, b);
        // the comparison is antisymmetric
        assert_eq!(cmp(&b, &a), want.map(Ordering::reverse), "{:.20} vs {:.20}", b, a);
    }
}

// ---- section 4 ----

/// A computation failure after rule 1, forced in the checker's own
/// computation: UNRESOLVED with a reason that says so, never REJECTED,
/// never CERTIFIED; a malformed certificate is REJECTED before any
/// computation starts (the forced failure is then still pending).
#[test]
fn a_computation_that_cannot_complete_is_unresolved() {
    let registry = registry();
    for kind in KINDS {
        let cert = good(kind).to_string();
        for failure in [forced::Failure::Budget, forced::Failure::Internal, forced::Failure::Panic] {
            forced::set(Some(failure));
            let (st, v) = check_guarded(cert.as_bytes(), &stmts());
            assert_eq!(st, Status::Unresolved, "{kind} {failure:?}: {v}");
            let reason = v["reasons"][0].as_str().expect("reason");
            assert!(reason.starts_with(COMPUTATION_NOT_COMPLETED), "{reason}");
            assert_eq!(v["recomputed"], Value::Null);
            assert_eq!(v["kind"], json!(kind));
            // the same through the public interface
            forced::set(Some(failure));
            let r = verify_bytes(cert.as_bytes(), &registry).expect("within the limit");
            assert_eq!(r.status(), Status::Unresolved, "{kind} {failure:?}");
            assert_eq!(r.exit_code(), 2);
            forced::set(None);
        }
        // without a forced failure the certificate is certified
        assert_eq!(check(cert.as_bytes(), &stmts()).0, Status::Certified);
        // the stage: the budget is rule 2, the rest is internal
        forced::set(Some(forced::Failure::Budget));
        assert_eq!(check_staged(cert.as_bytes(), &stmts()).2, Stage::Range);
        forced::set(Some(forced::Failure::Internal));
        assert_eq!(check_staged(cert.as_bytes(), &stmts()).2, Stage::Internal);
        // a malformed certificate: rule 1 decides and nothing is computed
        let malformed = cert.replacen('{', r#"{"extra": 1, "#, 1);
        forced::set(Some(forced::Failure::Budget));
        let (st, _) = check_guarded(malformed.as_bytes(), &stmts());
        assert_eq!(st, Status::Rejected, "{kind}");
        // still pending: the computation was never entered
        assert!(forced::apply().is_err(), "{kind}: a computation was started");
        forced::set(Some(forced::Failure::Panic));
        assert_eq!(check_guarded(malformed.as_bytes(), &stmts()).0, Status::Rejected);
        forced::set(None);
    }
}

// ---- section 5: reasons ----

#[test]
fn reasons_are_capped_at_64_of_512_characters() {
    let n = |k: usize| -> Vec<String> { (0..k).map(|i| format!("reason {i}")).collect() };
    assert_eq!(cap_reasons(n(0)), Vec::<String>::new());
    assert_eq!(cap_reasons(n(63)), n(63));
    assert_eq!(cap_reasons(n(64)), n(64));
    for k in [65, 66, 1000] {
        let capped = cap_reasons(n(k));
        assert_eq!(capped.len(), MAX_REASONS);
        assert_eq!(capped[..63], n(63)[..]);
        assert!(capped[63].starts_with(&format!("{} further reasons", k - 63)), "{}", capped[63]);
    }
    for c in ['a', 'é', '😀'] {
        let exactly = c.to_string().repeat(MAX_REASON_CHARS);
        assert_eq!(cap_reasons(vec![exactly.clone()]), vec![exactly.clone()]);
        let longer = c.to_string().repeat(MAX_REASON_CHARS + 1);
        let cut = &cap_reasons(vec![longer])[0];
        assert_eq!(cut.chars().count(), MAX_REASON_CHARS);
        assert_eq!(*cut, format!("{}…", c.to_string().repeat(MAX_REASON_CHARS - 1)));
    }
    // both rules together, in a verdict
    let cert = good("bessel-j").to_string();
    let keys: Vec<String> = (0..200).map(|i| format!("\"{}{i}\": 0", "k".repeat(600))).collect();
    let text = cert.replacen('{', &format!("{{{}, ", keys.join(", ")), 1);
    let (st, v) = check(text.as_bytes(), &stmts());
    assert_eq!(st, Status::Rejected);
    let reasons = v["reasons"].as_array().expect("reasons");
    assert_eq!(reasons.len(), 64);
    for r in &reasons[..63] {
        assert_eq!(r.as_str().expect("reason").chars().count(), MAX_REASON_CHARS);
    }
    assert!(reasons[63].as_str().expect("reason").starts_with("137 further reasons"));
}

// ---- section 5: transport, in memory and from readers ----

/// A reader that counts what is read from it, of `len` bytes or endless.
struct Counted {
    remaining: Option<usize>,
    read: usize,
    byte: u8,
}

impl Read for Counted {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        let n = match self.remaining {
            Some(r) => r.min(buf.len()),
            None => buf.len(),
        };
        buf[..n].fill(self.byte);
        if let Some(r) = &mut self.remaining {
            *r -= n;
        }
        self.read += n;
        Ok(n)
    }
}

#[test]
fn bounded_reads_stop_at_the_limit_plus_one_byte() {
    let registry = registry();
    let limit = crate::MAX_CERTIFICATE_BYTES;
    // an endless source: exactly limit + 1 bytes are taken
    let mut endless = Counted {
        remaining: None,
        read: 0,
        byte: b' ',
    };
    assert_eq!(
        verify_reader(&mut endless, &registry).expect_err("endless"),
        TransportError::CertificateTooLarge { limit }
    );
    assert_eq!(endless.read, limit + 1);
    // exactly the limit: read in full, and a verdict (white space only: REJECTED)
    let mut at = Counted {
        remaining: Some(limit),
        read: 0,
        byte: b' ',
    };
    let r = verify_reader(&mut at, &registry).expect("at the limit");
    assert_eq!(r.status(), Status::Rejected);
    assert_eq!(r.certificate_sha256(), crate::sha256::sha256_hex(&vec![b' '; limit]));
    // the statement list: 8 MiB + 1 from an endless source
    let mut endless = Counted {
        remaining: None,
        read: 0,
        byte: b'{',
    };
    let err = PinnedRegistry::from_reader(&mut endless, None).expect_err("endless list");
    assert_eq!(
        err,
        TransportError::Statements(StatementsError::TooLarge {
            limit: crate::MAX_STATEMENTS_BYTES
        })
    );
    assert_eq!(endless.read, crate::MAX_STATEMENTS_BYTES + 1);
    // a read that fails is a transport error, not a verdict
    struct Failing;
    impl Read for Failing {
        fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
            Err(std::io::Error::other("the disk is on fire"))
        }
    }
    assert!(matches!(
        verify_reader(Failing, &registry),
        Err(TransportError::CertificateUnreadable(m)) if m.contains("on fire")
    ));
    assert!(matches!(
        PinnedRegistry::from_reader(Failing, None),
        Err(TransportError::Statements(StatementsError::Unreadable(_)))
    ));
}

// ---- sections 1 and 5 in the statement list ----

#[test]
fn statement_lists_with_surrogates_or_deep_nesting_are_unusable() {
    let shipped = std::str::from_utf8(SHIPPED).expect("utf-8");
    let deep = |levels: usize| format!("{}{}", "[".repeat(levels), "]".repeat(levels));
    for (name, list, usable) in [
        ("lone surrogate", shipped.replacen('{', r#"{"x": "\ud800", "#, 1), false),
        ("pair", shipped.replacen('{', r#"{"x": "😀", "#, 1), true),
        ("depth 32", shipped.replacen('{', &format!("{{\"x\": {}, ", deep(31)), 1), true),
        ("depth 33", shipped.replacen('{', &format!("{{\"x\": {}, ", deep(32)), 1), false),
    ] {
        let r = PinnedRegistry::from_bytes(list.as_bytes(), None);
        assert_eq!(r.is_ok(), usable, "{name}");
        if let Err(e) = r {
            assert!(matches!(e, TransportError::Statements(StatementsError::Unusable(_))), "{name}: {e}");
        }
    }
}

// ---- second round: errata of sections 3, 4 and 5 ----

/// Erratum L-1 (section 5, "Statement lists"): unusable unless
/// `statements` is an array of objects and every JSON number anywhere is an
/// integer of at most 300 digits without fraction or exponent; decided by
/// the crate's own rule on the literal token, before serde_json reads the
/// text.
#[test]
fn statement_list_numbers_and_entries_l1() {
    let shipped = std::str::from_utf8(SHIPPED).expect("utf-8");
    let entry = r#"{"label": "A", "name": "n", "commitment": "c", "proved_by": "p"}"#;
    let list = |statements: &str| format!(r#"{{"format": "oscint-statements 1", "statements": {statements}}}"#);
    let extra = |token: &str| shipped.replacen('{', &format!("{{\"extra\": {token}, "), 1);
    let digits = |n: usize| format!("1{}", "0".repeat(n - 1));
    let unusable: Vec<(&str, String)> = vec![
        ("statements empty string", list(r#""""#)),
        ("statements an object", list("{}")),
        ("statements null", list("null")),
        ("statements a number", list("1")),
        ("an entry that is a number", list("[1]")),
        ("an entry that is a string", list(r#"["A"]"#)),
        ("an entry that is an array", list(&format!("[[{entry}]]"))),
        ("an entry that is null, after a good one", list(&format!("[{entry}, null]"))),
        ("a fraction in an unused field", extra("1.5")),
        ("a negative zero with a fraction", extra("-0.0")),
        ("an exponent in an unused field", extra("1e5")),
        ("an exponent with a sign", extra("2E+2")),
        ("1e400", extra("1e400")),
        ("-1e-400", extra("-1e-400")),
        ("an integer of 301 digits", extra(&digits(301))),
        ("an integer of 400 digits", extra(&digits(400))),
        ("a negative integer of 301 digits", extra(&format!("-{}", digits(301)))),
        ("a fraction deep inside", extra(r#"[{"a": [1, 2, {"b": 2.5}]}]"#)),
        (
            "proved_by 1e400",
            list(r#"[{"label": "A", "name": "n", "commitment": "c", "proved_by": 1e400}]"#),
        ),
        (
            "a fraction in an entry",
            list(r#"[{"label": "A", "name": "n", "commitment": "c", "rank": 1.0}]"#),
        ),
    ];
    for (name, text) in &unusable {
        let err = PinnedRegistry::from_bytes(text.as_bytes(), None).expect_err(name);
        assert!(
            matches!(err, TransportError::Statements(StatementsError::Unusable(_))),
            "{name}: {err}"
        );
        // the crate's own rule decides, not serde_json's range of f64
        let msg = err.to_string();
        assert!(!msg.contains("out of range"), "{name}: {msg}");
        let own = crate::json::read_own_for_tests(text).expect("grammatical JSON");
        let by_rule = crate::json::integers_only(&own).is_err();
        let by_entries = name.contains("statements") || name.contains("entry that is");
        assert!(by_rule || by_entries, "{name}: the crate's own rule accepts it");
    }
    let usable: Vec<(&str, String)> = vec![
        ("an integer of 300 digits", extra(&digits(300))),
        ("a negative integer of 300 digits", extra(&format!("-{}", digits(300)))),
        ("zero, negative zero", extra("[0, -0, 12, -7]")),
        ("no entries", list("[]")),
        ("an integer proved_by is no proof", list(r#"[{"label": "A", "name": "n", "commitment": "c", "proved_by": 1}]"#)),
    ];
    for (name, text) in &usable {
        let r = PinnedRegistry::from_bytes(text.as_bytes(), None);
        assert!(r.is_ok(), "{name}: {:?}", r.err());
    }
    let r = PinnedRegistry::from_bytes(usable[4].1.as_bytes(), None).expect("usable");
    assert_eq!(r.statement_list().find("A").and_then(|e| e.proved_by()), None);
}

/// Erratum L-2 (section 3): a text that is not a JSON value under the
/// contract has `kind` null, whatever it contains; a JSON value with a
/// known kind echoes it, also when it is REJECTED.
#[test]
fn kind_is_null_unless_the_text_is_a_json_value_l2() {
    let cert = good("bessel-j").to_string();
    let marked = good("bessel-j");
    let with_producer = |token: &str| {
        let mut c = marked.clone();
        c["producer"] = json!("@@P@@");
        c.to_string().replace("\"@@P@@\"", token)
    };
    let nested = |levels: usize| format!("{}{}", "[".repeat(levels), "]".repeat(levels));
    let mut not_json: Vec<(&str, Vec<u8>)> = vec![
        ("lone surrogate in producer", with_producer(r#""\ud800""#).into_bytes()),
        ("depth 33 in producer", with_producer(&nested(32)).into_bytes()),
        ("depth 33 in an extra key", cert.replacen('{', &format!("{{\"x\": {}, ", nested(32)), 1).into_bytes()),
        ("duplicate key", cert.replacen('{', r#"{"kind": "bessel-j", "#, 1).into_bytes()),
        ("trailing comma", cert.replacen('}', ",}", 1).into_bytes()),
        ("text after the value", format!("{cert} x").into_bytes()),
    ];
    let mut bad_utf8 = cert.clone().into_bytes();
    let at = cert.find("oscint-cert-rs").expect("producer");
    bad_utf8[at] = 0xff;
    not_json.push(("invalid UTF-8 in producer", bad_utf8));
    for (name, bytes) in &not_json {
        assert!(String::from_utf8_lossy(bytes).contains("\"kind\":\"bessel-j\""), "{name}");
        let (st, v) = check(bytes, &stmts());
        assert_eq!(st, Status::Rejected, "{name}");
        assert_eq!(v["kind"], Value::Null, "{name}");
    }
    // depth 32 with a known kind and an extra key: a JSON value, the kind
    // echoed; so is a number of any size (until the round-2 erratum
    // clarification, `1e999` in an extra key was in the list above)
    for (name, text) in [
        ("depth 32 in producer", with_producer(&nested(31))),
        ("depth 32 in an extra key", cert.replacen('{', &format!("{{\"x\": {}, ", nested(31)), 1)),
        ("a float token out of f64 range", cert.replacen('{', r#"{"x": 1e999, "#, 1)),
    ] {
        let (st, v) = check(text.as_bytes(), &stmts());
        assert_eq!(st, Status::Rejected, "{name}");
        assert_eq!(v["kind"], json!("bessel-j"), "{name}");
    }
}

/// Erratum L-7 (section 4): a panic outside the computation (here forced
/// in validation) gives UNRESOLVED with a reason that names an internal
/// failure, never CERTIFIED or REJECTED.
#[test]
fn a_panic_in_validation_is_unresolved_naming_an_internal_failure_l7() {
    let registry = registry();
    for kind in KINDS {
        let cert = good(kind).to_string();
        for bytes in [cert.clone(), cert.replacen('{', r#"{"extra": 1, "#, 1)] {
            forced::panic_in_validation(true);
            let (st, v) = check_guarded(bytes.as_bytes(), &stmts());
            assert_eq!(st, Status::Unresolved, "{kind}: {v}");
            let reasons = v["reasons"].as_array().expect("reasons");
            assert_eq!(reasons.len(), 1);
            let reason = reasons[0].as_str().expect("reason");
            assert!(reason.starts_with(crate::check::INTERNAL_FAILURE), "{reason}");
            assert!(reason.contains("internal failure"), "{reason}");
            assert!(!reason.contains("could not complete the computation"), "{reason}");
            forced::panic_in_validation(true);
            let r = verify_bytes(bytes.as_bytes(), &registry).expect("within the limit");
            assert_eq!(r.status(), Status::Unresolved, "{kind}");
            assert!(r.reasons()[0].contains("internal failure"));
            forced::panic_in_validation(false);
        }
    }
}

/// Erratum L-8 (section 5): the size of `recomputed` and of the
/// hypothesis `detail` is bounded: no numeral printed there has more than
/// 4000 characters (a longer one is a printing limit: UNRESOLVED for
/// `recomputed`, `null` for the informative `value` of a detail).
#[test]
fn printed_numerals_are_bounded_l8() {
    use crate::check::Enclosure;
    use crate::num::{Fl, Iv};
    use num_bigint::BigInt;
    let iv = |lo: Fl, hi: Fl| Iv { lo, hi };
    let big = num_traits::pow(BigInt::from(10), 4000); // 4001 digits
    let cases = [
        iv(Fl::zero(), Fl { m: big.clone(), e: 0 }),
        iv(Fl { m: -big.clone(), e: 0 }, Fl::zero()),
        // a long numerator over a power of two within the grid
        iv(Fl::zero(), Fl { m: big.clone() + 1, e: -10 }),
    ];
    for c in &cases {
        let e = Enclosure::Interval(c.clone()).printed();
        assert!(matches!(e, Err(crate::num::CalcError::Budget(_))), "{e:?}");
        assert_eq!(crate::quant::enclosure_json(c), Value::Null);
    }
    // 4000 characters are printed
    let at = num_traits::pow(BigInt::from(10), 3999);
    let c = iv(Fl::zero(), Fl { m: at, e: 0 });
    let (_, hi) = Enclosure::Interval(c.clone()).printed().expect("4000 characters");
    assert_eq!(crate::num::fmt_ratio(&hi).len(), 4000);
    assert!(crate::quant::enclosure_json(&c).is_object());
    // the grid: an end point finer than 2^-12000 is rounded outward to it
    let tiny = iv(Fl { m: BigInt::from(1), e: -50_000 }, Fl { m: BigInt::from(3), e: -50_000 });
    let (lo, hi) = Enclosure::Interval(tiny).printed().expect("printed");
    assert_eq!(crate::num::fmt_ratio(&lo), "0");
    assert_eq!(crate::num::fmt_ratio(&hi).len(), 2 + 3613);
    // and in verdicts: every numeral of recomputed is at most 4000 characters
    for kind in KINDS {
        let (_, v) = check(good(kind).to_string().as_bytes(), &stmts());
        for end in ["lo", "hi"] {
            let n = v["recomputed"][end].as_str().expect("numeral");
            assert!(n.len() <= 4000, "{kind}: {}", n.len());
        }
    }
}

/// Contract 0.2, section 3 (erratum, round 3): a number of any size or form
/// is JSON, so a certificate with a known kind and a number out of the
/// range of an f64 (or with a fraction, or of 5000 digits) where an
/// integer or a string is required has its kind echoed; the number stays a
/// structural error: REJECTED.
#[test]
fn numbers_of_any_size_keep_the_kind_echoed() {
    let long = "9".repeat(5000);
    let tokens = ["1e400", "-1e-400", "1.0", "1e999", "-0.0", long.as_str(), &format!("-{long}")];
    let slots: [(&str, &[&str]); 4] = [
        ("bessel-j", &["/inputs/n", "/inputs/x", "/claim/lo", "/producer", "/extra"]),
        ("lattice-population", &["/inputs/n", "/inputs/t"]),
        ("lattice-envelope", &["/inputs/d", "/claim/hi"]),
        ("vdc-hypothesis", &["/inputs/order", "/inputs/phase/0/freq", "/inputs/phase/1/amp", "/claim/bound/lo"]),
    ];
    let registry = registry();
    for (kind, pointers) in slots {
        let cert = good(kind);
        for pointer in pointers {
            for token in tokens {
                let mut c = cert.clone();
                if *pointer == "/extra" {
                    c["extra"] = json!("@@T@@");
                } else {
                    *c.pointer_mut(pointer).expect("pointer") = json!("@@T@@");
                }
                let text = c.to_string().replace("\"@@T@@\"", token);
                let (st, v) = check(text.as_bytes(), &stmts());
                assert_eq!(st, Status::Rejected, "{kind} {pointer} = {token:.12}: {}", v["reasons"]);
                assert_eq!(v["kind"], json!(kind), "{kind} {pointer} = {token:.12}");
                let reasons = v["reasons"].to_string();
                assert!(!reasons.contains("not valid JSON"), "{kind} {pointer} = {token:.12}: {reasons}");
                let r = verify_bytes(text.as_bytes(), &registry).expect("within the limit");
                assert_eq!((r.status(), r.verdict()["kind"].clone()), (Status::Rejected, json!(kind)));
            }
        }
    }
    // in an integer field the reason is the field's, read from the literal token
    let cert = good("bessel-j").to_string();
    for (token, reason) in [
        ("1e400", "fraction or an exponent"),
        ("-1e-400", "fraction or an exponent"),
        ("1.0", "fraction or an exponent"),
        (long.as_str(), "an integer of 5000 digits is malformed"),
    ] {
        let text = cert.replacen("\"n\":3", &format!("\"n\":{token}"), 1);
        assert_ne!(text, cert);
        let (st, v) = check(text.as_bytes(), &stmts());
        assert_eq!(st, Status::Rejected);
        assert!(v["reasons"].to_string().contains(reason), "{token:.12}: {}", v["reasons"]);
    }
}
