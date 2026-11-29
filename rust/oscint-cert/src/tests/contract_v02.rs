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
