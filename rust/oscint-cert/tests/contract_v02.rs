// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! The amendments of contract 0.2, revision 1 (`docs/contract/certificate-v0.2.md`),
//! through the command line, with the expected status written from that page.
//!
//! The binary under test is this crate's, unless the environment variable
//! `OSCINT_CERT_BIN` names another one: that is how these tests were run
//! against the 0.2.1 binary, to show which of them it fails. Certificates
//! are made by the binary under test (`make`), so that a 0.2.1 binary is
//! given certificates of the format it writes.

use std::io::{Read, Write};
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

const SHIPPED: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/statements.json");
const MIB: usize = 1 << 20;
const CERT_LIMIT: usize = MIB;
const LIST_LIMIT: usize = 8 * MIB;
/// No case here takes more than a fraction of a second; a binary that has
/// not answered in this time is stopped and the test fails.
const TIMEOUT: Duration = Duration::from_secs(30);

fn bin() -> String {
    std::env::var("OSCINT_CERT_BIN").unwrap_or_else(|_| env!("CARGO_BIN_EXE_oscint-cert").to_string())
}

/// Writes a scratch file under a name no other call uses (the tests run in
/// parallel).
fn scratch(name: &str, content: &[u8]) -> PathBuf {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("contract_v02");
    std::fs::create_dir_all(&dir).expect("scratch directory");
    let path = dir.join(format!("{}-{n}-{name}", std::process::id()));
    std::fs::write(&path, content).expect("scratch file");
    path
}

struct Out {
    code: i32,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

impl Out {
    fn verdict(&self) -> serde_json::Value {
        serde_json::from_slice(&self.stdout)
            .unwrap_or_else(|e| panic!("no verdict ({e}): {}", String::from_utf8_lossy(&self.stderr)))
    }
    fn assert_transport_error(&self, what: &str) {
        assert_eq!(self.code, 3, "{what}: {}", String::from_utf8_lossy(&self.stdout));
        assert!(self.stdout.is_empty(), "{what}: something on standard output");
        assert!(!self.stderr.is_empty(), "{what}: nothing on standard error");
    }
}

/// Waits for `child` at most [`TIMEOUT`]; kills it and fails after that.
fn finish(mut child: Child, what: &str) -> Out {
    let mut stdout = child.stdout.take().expect("stdout");
    let mut stderr = child.stderr.take().expect("stderr");
    let out_reader = std::thread::spawn(move || {
        let mut b = Vec::new();
        let _ = stdout.read_to_end(&mut b);
        b
    });
    let err_reader = std::thread::spawn(move || {
        let mut b = Vec::new();
        let _ = stderr.read_to_end(&mut b);
        b
    });
    let start = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().expect("wait") {
            break status;
        }
        if start.elapsed() > TIMEOUT {
            let _ = child.kill();
            let _ = child.wait();
            panic!("{what}: no answer within {TIMEOUT:?}; the binary was stopped");
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    Out {
        code: status
            .code()
            .unwrap_or_else(|| panic!("{what}: ended by a signal: {status:?}")),
        stdout: out_reader.join().expect("stdout"),
        stderr: err_reader.join().expect("stderr"),
    }
}

/// Runs the binary with `stdin` on standard input.
fn run(args: &[&str], stdin: &[u8]) -> Out {
    let mut child = Command::new(bin())
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn");
    let mut input = child.stdin.take().expect("stdin");
    let data = stdin.to_vec();
    let writer = std::thread::spawn(move || {
        // a binary that stops reading closes the pipe: that is not an error here
        let _ = input.write_all(&data);
    });
    let out = finish(child, &format!("{args:?}"));
    writer.join().expect("writer");
    out
}

/// Runs the binary with a standard input that never ends (spaces, in 64 KiB
/// writes, for as long as the binary reads); returns the result and the
/// number of bytes written into the pipe.
fn run_endless(args: &[&str]) -> (Out, u64) {
    let mut child = Command::new(bin())
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn");
    let mut input = child.stdin.take().expect("stdin");
    let writer = std::thread::spawn(move || {
        let chunk = vec![b' '; 64 * 1024];
        let mut written = 0u64;
        while input.write_all(&chunk).is_ok() {
            written += chunk.len() as u64;
        }
        written
    });
    let out = finish(child, &format!("endless {args:?}"));
    (out, writer.join().expect("writer"))
}

fn check_text(cert: &[u8]) -> Out {
    let path = scratch("check.json", cert);
    run(&["check", path.to_str().expect("path"), "--statements", SHIPPED], b"")
}

fn make(kind: &str, inputs: &str) -> serde_json::Value {
    let out = run(&["make", kind, "--inputs", inputs, "--statements", SHIPPED], b"");
    assert_eq!(out.code, 0, "{}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).expect("certificate")
}

fn set(cert: &serde_json::Value, pointer: &str, value: serde_json::Value) -> serde_json::Value {
    let mut c = cert.clone();
    *c.pointer_mut(pointer).unwrap_or_else(|| panic!("no {pointer}")) = value;
    c
}

fn status_of(cert: &serde_json::Value) -> String {
    let out = check_text(cert.to_string().as_bytes());
    out.verdict()["status"].as_str().expect("status").to_string()
}

const BESSEL: &str = r#"{"n": 3, "x": "7/2"}"#;
const VDC: &str = r#"{"phase": [{"amp": "1", "freq": 1, "fn": "cos"}, {"amp": "-1/8", "freq": 2, "fn": "sin"}],
                      "order": 2, "a": "0", "b": "0.25", "mu": "0.4", "t": "7"}"#;

/// A certificate padded with trailing white space (valid JSON) to exactly `len` bytes.
fn padded(cert: &serde_json::Value, len: usize) -> Vec<u8> {
    let mut b = cert.to_string().into_bytes();
    assert!(b.len() <= len);
    b.resize(len, b' ');
    b
}

/// A statement list padded with trailing white space to exactly `len` bytes.
fn padded_list(len: usize) -> Vec<u8> {
    let mut b = std::fs::read(SHIPPED).expect("shipped list");
    assert!(b.len() <= len);
    b.resize(len, b'\n');
    b
}

// ---------------------------------------------------------------------------
// Section 1: Unicode scalar values
// ---------------------------------------------------------------------------

#[test]
fn s1_lone_surrogates_in_a_certificate_are_rejected() {
    let cert = make("bessel-j", BESSEL);
    let text = cert.to_string();
    let marked = set(&cert, "/producer", serde_json::json!("@@P@@")).to_string();
    let mut cases: Vec<(String, String)> = Vec::new();
    for esc in [r"\ud800", r"\udbff", r"\udc00", r"\udfff", r"\udc00\ud800", r"\ud800A", r"\ud800x"] {
        cases.push((format!("producer {esc}"), marked.replace("@@P@@", esc)));
    }
    // in a key: an extra key at the top level and inside the inputs
    cases.push(("top-level key".into(), text.replacen('{', r#"{"\ud800": 1, "#, 1)));
    cases.push((
        "key in the inputs".into(),
        text.replacen(r#""inputs":{"#, r#""inputs":{"\udfff":1,"#, 1),
    ));
    // a key that would be a known key but for the surrogate
    cases.push((
        "the key producer with a surrogate".into(),
        text.replacen(r#""producer""#, r#""producer\ud800""#, 1),
    ));
    for (name, cert_text) in &cases {
        assert_ne!(cert_text, &text, "{name}: not applied");
        let out = check_text(cert_text.as_bytes());
        assert_eq!(out.code, 1, "{name}: {}", String::from_utf8_lossy(&out.stdout));
        assert_eq!(out.verdict()["status"], "REJECTED", "{name}");
    }
    // a surrogate pair is one scalar value: the certificate stands
    let out = check_text(marked.replace("@@P@@", r"😀").as_bytes());
    assert_eq!(out.code, 0, "{}", String::from_utf8_lossy(&out.stdout));
}

#[test]
fn s1_lone_surrogates_make_a_statement_list_unusable() {
    let shipped = std::fs::read_to_string(SHIPPED).expect("shipped list");
    let cert = scratch("s1-cert.json", make("bessel-j", BESSEL).to_string().as_bytes());
    let cert = cert.to_str().expect("path");
    let cases = [
        ("an extra key's value", shipped.replacen('{', r#"{"note": "\ud800", "#, 1)),
        ("a key", shipped.replacen('{', r#"{"\udc00": 1, "#, 1)),
        ("a label", shipped.replacen(r#""label": "LS-K""#, r#""label": "LS-K\ud800""#, 1)),
    ];
    for (name, list) in &cases {
        assert_ne!(list, &shipped, "{name}: not applied");
        let path = scratch("s1-list.json", list.as_bytes());
        let out = run(&["check", cert, "--statements", path.to_str().expect("path")], b"");
        out.assert_transport_error(name);
        let out = run(
            &["make", "bessel-j", "--inputs", BESSEL, "--statements", path.to_str().expect("path")],
            b"",
        );
        out.assert_transport_error(name);
    }
}

// ---------------------------------------------------------------------------
// Section 2: conditions between two numerals
// ---------------------------------------------------------------------------

fn rep(c: char, n: usize) -> String {
    std::iter::repeat(c).take(n).collect()
}

/// (a, b, expected status) for a vdc-hypothesis certificate whose `a` and
/// `b` are replaced; and the same for the claim's `lo` and `hi`.
fn two_numeral_cases() -> Vec<(String, String, &'static str, &'static str)> {
    let (rej, unr) = ("REJECTED", "UNRESOLVED");
    let big = |lead: &str, zeros: usize| format!("{lead}{}", rep('0', zeros));
    vec![
        // integers, 4001 characters each: by the digits
        (big("2", 4000), big("1", 4000), rej, "integers, a > b"),
        (big("1", 4000), big("2", 4000), unr, "integers, a < b"),
        (big("1", 4000), big("1", 4000), unr, "integers, a = b"),
        // 4001 against 4000 characters, both integers
        (big("1", 4000), rep('9', 4000), rej, "10^4000 > 10^4000 - 1"),
        (rep('9', 4000), big("1", 4000), unr, "10^4000 - 1 < 10^4000"),
        // exactly 4000 characters each: exact comparison
        (rep('9', 4000), big("1", 3999), rej, "4000 characters each, a > b"),
        (big("1", 3999), rep('9', 4000), unr, "4000 characters each, a < b"),
        // leading zeros do not count
        (format!("{}12", rep('0', 3999)), "11".into(), rej, "leading zeros, 12 > 11"),
        (format!("{}11", rep('0', 3999)), "12".into(), unr, "leading zeros, 11 < 12"),
        (format!("{}12", rep('0', 3999)), "12".into(), unr, "leading zeros, 12 = 12"),
        (format!("-{}12", rep('0', 3998)), "-13".into(), rej, "leading zeros, -12 > -13"),
        // decimals; trailing zeros do not count
        (format!("1.{}1", rep('0', 3998)), "1".into(), rej, "1.0...01 > 1"),
        (format!("1.5{}", rep('0', 3998)), "1.5".into(), unr, "trailing zeros, 1.5 = 1.5"),
        (format!("1.5{}", rep('0', 3998)), "1.49".into(), rej, "trailing zeros, 1.5 > 1.49"),
        (format!("1.5{}", rep('0', 3998)), "1.51".into(), unr, "trailing zeros, 1.5 < 1.51"),
        (format!("0.{}2", rep('0', 3998)), format!("0.{}1", rep('0', 3998)), rej, "two long decimals"),
        (format!("0.{}1", rep('0', 3998)), format!("0.{}2", rep('0', 3998)), unr, "two long decimals, a < b"),
        ("-0.5".into(), format!("-0.6{}", rep('0', 3997)), rej, "negative decimals, -0.5 > -0.6"),
        (format!("-0.6{}", rep('0', 3997)), "-0.5".into(), unr, "negative decimals, -0.6 < -0.5"),
        (format!("{}.5", rep('0', 3999)), "0.4".into(), rej, "an integer part of zeros"),
        // a decimal against an integer
        (format!("2.{}", rep('0', 3999)), "1".into(), rej, "2.000... > 1"),
        (big("3", 4000), "2.5".into(), rej, "3 * 10^4000 > 2.5"),
        // mixed signs: by the signs, also for fractions
        (format!("1/{}", rep('3', 3999)), format!("-1/{}", rep('3', 3998)), rej, "fractions, + > -"),
        (format!("-1/{}", rep('3', 3998)), format!("1/{}", rep('3', 3999)), unr, "fractions, - < +"),
        (format!("-{}", rep('1', 4000)), "1/3".into(), unr, "a long negative integer, a < b"),
        ("1/3".into(), format!("-{}", rep('1', 4000)), rej, "a long negative integer, a > b"),
        // zero, whatever the sign character
        (format!("-0.{}", rep('0', 3998)), "0".into(), unr, "-0.000... = 0"),
        (format!("0/{}", rep('1', 3999)), "-1".into(), rej, "a zero fraction > -1"),
        (format!("-0/{}", rep('1', 3998)), "-0".into(), unr, "a zero fraction = -0"),
        // a long fraction with equal nonzero signs: undecided (step 3)
        (format!("2/{}", rep('1', 3999)), format!("1/{}", rep('1', 3999)), unr, "two long fractions"),
        (format!("1/{}", rep('1', 3999)), "1".into(), unr, "a long fraction against an integer"),
        // a long integer or decimal against a short fraction, equal nonzero
        // signs: undecided (step 3 as corrected by the lead's erratum to
        // revision 1: "at least one of the two numerals is a fraction")
        (big("1", 4000), "1/3".into(), unr, "a long integer against a short fraction, a > b"),
        ("1/3".into(), big("1", 4000), unr, "a short fraction against a long integer, a < b"),
        (format!("5.{}", rep('0', 3999)), "1/3".into(), unr, "a long decimal against a short fraction, a > b"),
        (format!("-5.{}", rep('0', 3998)), "-1/3".into(), unr, "negative, a long decimal against a short fraction, a < b"),
        ("-1/3".into(), format!("-5.{}", rep('0', 3998)), unr, "negative, a short fraction against a long decimal, a > b"),
        // with different signs a short fraction is decided by the signs
        ("-1/3".into(), format!("5.{}", rep('0', 3999)), unr, "a short negative fraction, a < b"),
        ("1/3".into(), format!("-5.{}", rep('0', 3998)), rej, "a short positive fraction, a > b"),
        // two fractions of exactly 4000 characters: exact comparison
        (format!("2/{}", rep('1', 3998)), format!("1/{}", rep('1', 3998)), rej, "fractions of 4000, a > b"),
        (format!("1/{}", rep('1', 3998)), format!("2/{}", rep('1', 3998)), unr, "fractions of 4000, a < b"),
    ]
}

#[test]
fn s2_a_and_b_between_two_numerals() {
    let cert = make("vdc-hypothesis", VDC);
    for (a, b, expect, name) in two_numeral_cases() {
        assert!(a.len() >= 4000 || b.len() >= 4000, "{name}");
        let c = set(&set(&cert, "/inputs/a", a.into()), "/inputs/b", b.into());
        assert_eq!(status_of(&c), expect, "a, b: {name}");
    }
}

#[test]
fn s2_lo_and_hi_between_two_numerals() {
    let cert = make("bessel-j", BESSEL);
    for (lo, hi, expect, name) in two_numeral_cases() {
        let short = lo.len() <= 4000 && hi.len() <= 4000;
        let c = set(&set(&cert, "/claim/lo", lo.into()), "/claim/hi", hi.into());
        // a claim decided lo <= hi with a numeral of more than 4000
        // characters goes to rule 2 (UNRESOLVED); one of two numerals of at
        // most 4000 characters is compared with the checker's enclosure,
        // which none of these contains
        let expect = if expect == "UNRESOLVED" && short {
            "REJECTED"
        } else {
            expect
        };
        assert_eq!(status_of(&c), expect, "lo, hi: {name}");
    }
    // the same in the bound of a vdc-hypothesis claim
    let cert = make("vdc-hypothesis", VDC);
    let long = |lead: &str| format!("{lead}{}", rep('0', 4000));
    let c = set(&set(&cert, "/claim/bound/lo", long("2").into()), "/claim/bound/hi", long("1").into());
    assert_eq!(status_of(&c), "REJECTED");
    let c = set(&set(&cert, "/claim/bound/lo", long("1").into()), "/claim/bound/hi", long("2").into());
    assert_eq!(status_of(&c), "UNRESOLVED");
}

// ---------------------------------------------------------------------------
// Section 3: the echoed kind
// ---------------------------------------------------------------------------

#[test]
fn s3_an_unknown_kind_is_echoed_as_null() {
    let cert = make("bessel-j", BESSEL);
    for kind in ["bessel", "BESSEL-J", "", "bessel-j ", "lattice", &rep('k', 100_000)] {
        let out = check_text(set(&cert, "/kind", kind.into()).to_string().as_bytes());
        assert_eq!(out.code, 1, "{kind:.20}");
        let v = out.verdict();
        assert_eq!(v["status"], "REJECTED");
        assert_eq!(v["kind"], serde_json::Value::Null, "{kind:.20}");
    }
    // a known kind is echoed, also when the certificate is rejected
    let other = set(&cert, "/kind", "lattice-envelope".into());
    let v = check_text(other.to_string().as_bytes()).verdict();
    assert_eq!((v["status"].as_str(), v["kind"].as_str()), (Some("REJECTED"), Some("lattice-envelope")));
}

// ---------------------------------------------------------------------------
// Section 5: transport limits, depth, reasons
// ---------------------------------------------------------------------------

#[test]
fn s5_a_certificate_at_the_limit_and_one_byte_beyond_from_a_file() {
    let cert = make("bessel-j", BESSEL);
    let at = padded(&cert, CERT_LIMIT);
    let out = check_text(&at);
    assert_eq!(out.code, 0, "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(
        out.verdict()["certificate_sha256"],
        oscint_cert::sha256::sha256_hex(&at).as_str()
    );
    let beyond = padded(&cert, CERT_LIMIT + 1);
    check_text(&beyond).assert_transport_error("1 MiB + 1 from a file");
    // far beyond, and content that is not a certificate at all
    check_text(&vec![b'x'; 3 * CERT_LIMIT]).assert_transport_error("3 MiB of x");
    // a device that never ends
    let out = run(&["check", "/dev/zero", "--statements", SHIPPED], b"");
    out.assert_transport_error("/dev/zero");
}

#[test]
fn s5_a_certificate_at_the_limit_and_one_byte_beyond_from_standard_input() {
    let cert = make("lattice-envelope", r#"{"d": 3, "t": "-40"}"#);
    let at = padded(&cert, CERT_LIMIT);
    let out = run(&["check", "-", "--statements", SHIPPED], &at);
    assert_eq!(out.code, 0, "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(
        out.verdict()["certificate_sha256"],
        oscint_cert::sha256::sha256_hex(&at).as_str()
    );
    let out = run(&["check", "-", "--statements", SHIPPED], &padded(&cert, CERT_LIMIT + 1));
    out.assert_transport_error("1 MiB + 1 on standard input");
}

#[test]
fn s5_an_endless_pipe_on_standard_input() {
    let (out, written) = run_endless(&["check", "-", "--statements", SHIPPED]);
    out.assert_transport_error("an endless pipe");
    assert!(written >= CERT_LIMIT as u64 - 256 * 1024, "only {written} bytes written");
    // the binary stopped reading after about the limit: what was written
    // beyond it fits in the pipe's buffer and the last write
    assert!(written < 16 * CERT_LIMIT as u64, "{written} bytes were taken in");
    // the same through a path that is a pipe
    let (out, _) = run_endless(&["check", "/dev/stdin", "--statements", SHIPPED]);
    out.assert_transport_error("an endless pipe as /dev/stdin");
}

#[test]
fn s5_a_statement_list_at_the_limit_and_one_byte_beyond() {
    let cert = scratch("s5-cert.json", make("bessel-j", BESSEL).to_string().as_bytes());
    let cert = cert.to_str().expect("path");
    let at = scratch("s5-list-at.json", &padded_list(LIST_LIMIT));
    let at = at.to_str().expect("path");
    let out = run(&["check", cert, "--statements", at], b"");
    assert_eq!(out.code, 0, "{}", String::from_utf8_lossy(&out.stderr));
    let sha = oscint_cert::sha256::sha256_hex(&padded_list(LIST_LIMIT));
    assert_eq!(out.verdict()["statements_sha256"], sha.as_str());
    let out = run(&["check", cert, "--statements", at, "--expect-statements-sha256", &sha], b"");
    assert_eq!(out.code, 0);
    let beyond_bytes = padded_list(LIST_LIMIT + 1);
    let beyond = scratch("s5-list-beyond.json", &beyond_bytes);
    let beyond = beyond.to_str().expect("path");
    run(&["check", cert, "--statements", beyond], b"").assert_transport_error("8 MiB + 1");
    // the pin of the oversized list does not make it readable
    let sha = oscint_cert::sha256::sha256_hex(&beyond_bytes);
    run(&["check", cert, "--statements", beyond, "--expect-statements-sha256", &sha], b"")
        .assert_transport_error("8 MiB + 1, pinned");
    run(&["make", "bessel-j", "--inputs", BESSEL, "--statements", beyond], b"")
        .assert_transport_error("make, 8 MiB + 1");
    let out = run(&["make", "bessel-j", "--inputs", BESSEL, "--statements", at], b"");
    assert_eq!(out.code, 0, "make, 8 MiB");
    // endless sources
    run(&["check", cert, "--statements", "/dev/zero"], b"").assert_transport_error("/dev/zero");
    let (out, _) = run_endless(&["check", cert, "--statements", "/dev/stdin"]);
    out.assert_transport_error("an endless pipe as the statement list");
    let (out, _) = run_endless(&["make", "bessel-j", "--inputs", BESSEL, "--statements", "/dev/stdin"]);
    out.assert_transport_error("make, an endless pipe as the statement list");
}

#[test]
fn s5_nesting_depth() {
    let cert = make("bessel-j", BESSEL);
    // the producer is at depth 2: arrays inside it reach depth 32 or 33
    let nested = |levels: usize| format!("{}{}", rep('[', levels), rep(']', levels));
    let text = cert.to_string();
    let marked = set(&cert, "/producer", "@@P@@".into()).to_string();
    for levels in [31, 32, 1000] {
        let t = marked.replace("\"@@P@@\"", &nested(levels));
        assert_ne!(t, text);
        let out = check_text(t.as_bytes());
        assert_eq!(out.code, 1, "{levels}");
        let reasons = out.verdict()["reasons"].to_string();
        if levels <= 31 {
            assert!(reasons.contains("producer must be a string"), "{levels}: {reasons}");
        } else {
            assert!(reasons.contains("nesting"), "{levels}: {reasons}");
        }
    }
    // a statement list: an extra key nested to depth 32 is read, to 33 is unusable
    let shipped = std::fs::read_to_string(SHIPPED).expect("shipped list");
    let cert_path = scratch("s5-depth-cert.json", text.as_bytes());
    let cert_path = cert_path.to_str().expect("path");
    for (levels, usable) in [(31, true), (32, false), (100, false)] {
        let list = shipped.replacen('{', &format!("{{\"deep\": {}, ", nested(levels)), 1);
        let path = scratch("s5-depth-list.json", list.as_bytes());
        let out = run(&["check", cert_path, "--statements", path.to_str().expect("path")], b"");
        if usable {
            assert_eq!(out.code, 0, "depth {}: {}", levels + 1, String::from_utf8_lossy(&out.stderr));
        } else {
            out.assert_transport_error(&format!("a statement list of depth {}", levels + 1));
        }
    }
}

#[test]
fn s5_reasons_are_capped() {
    let cert = make("bessel-j", BESSEL);
    let text = cert.to_string();
    let with_extra = |n: usize| {
        let keys: Vec<String> = (0..n).map(|i| format!("\"x{i}\": 0")).collect();
        text.replacen('{', &format!("{{{}, ", keys.join(", ")), 1)
    };
    for (n, listed) in [(63, 63), (64, 64), (65, 64), (100, 64), (5000, 64)] {
        let v = check_text(with_extra(n).as_bytes()).verdict();
        let reasons = v["reasons"].as_array().expect("reasons");
        assert_eq!(reasons.len(), listed, "{n} extra keys");
        if n > 64 {
            let last = reasons[63].as_str().expect("reason");
            assert!(last.starts_with(&format!("{} further reasons", n - 63)), "{last}");
            for (i, r) in reasons[..63].iter().enumerate() {
                assert!(r.as_str().expect("reason").contains(&format!("\"x{i}\"")), "{r}");
            }
        }
    }
    // a reason longer than 512 characters is cut to 511 and an ellipsis,
    // counted in Unicode scalar values
    for c in ['k', 'é', '😀'] {
        let key = rep(c, 2000);
        let t = text.replacen('{', &format!("{{\"{key}\": 0, "), 1);
        let v = check_text(t.as_bytes()).verdict();
        let r = v["reasons"][0].as_str().expect("reason");
        assert_eq!(r.chars().count(), 512, "{c}");
        assert!(r.ends_with('…'));
        assert!(r.contains(&rep(c, 100)), "{r}");
    }
}

// ---------------------------------------------------------------------------
// Section 6: formats
// ---------------------------------------------------------------------------

#[test]
fn s6_formats() {
    let cert = make("lattice-population", r#"{"n": -2, "t": "1.25"}"#);
    assert_eq!(cert["format"], "oscint-certificate/0.2", "make writes 0.2");
    let mut verdicts = Vec::new();
    for format in ["oscint-certificate/0.1", "oscint-certificate/0.2"] {
        let out = check_text(set(&cert, "/format", format.into()).to_string().as_bytes());
        assert_eq!(out.code, 0, "{format}");
        let mut v = out.verdict();
        assert_eq!(v["format"], "oscint-verdict/0.2");
        v["certificate_sha256"] = serde_json::Value::Null;
        verdicts.push(v);
    }
    assert_eq!(verdicts[0], verdicts[1], "identical verdicts for 0.1 and 0.2");
    for format in ["oscint-certificate/0.4", "oscint-certificate/1", "oscint-verdict/0.2"] {
        let out = check_text(set(&cert, "/format", format.into()).to_string().as_bytes());
        assert_eq!(out.code, 1, "{format}");
        assert_eq!(out.verdict()["format"], "oscint-verdict/0.2");
    }
}

/// Erratum L-1 (section 5, "Statement lists"), on the command line: exit
/// code 3 unless `statements` is an array of objects and every number is
/// an integer of at most 300 digits without fraction or exponent.
#[test]
fn s5_statement_list_entries_and_numbers() {
    let shipped = std::fs::read_to_string(SHIPPED).expect("shipped list");
    let cert = scratch("l1-cert.json", make("bessel-j", BESSEL).to_string().as_bytes());
    let cert = cert.to_str().expect("path");
    let list = |statements: &str| format!(r#"{{"format": "oscint-statements 1", "statements": {statements}}}"#);
    let extra = |token: &str| shipped.replacen('{', &format!("{{\"extra\": {token}, "), 1);
    let unusable = [
        list(r#""""#),
        list("{}"),
        list("[1]"),
        list(r#"["LS-K"]"#),
        extra("1.5"),
        extra("1e5"),
        extra("1e400"),
        extra(&format!("1{}", rep('0', 300))),
        extra(&format!("1{}", rep('0', 399))),
        list(r#"[{"label": "A", "name": "n", "commitment": "c", "proved_by": 1e400}]"#),
    ];
    for (i, text) in unusable.iter().enumerate() {
        let path = scratch("l1-list.json", text.as_bytes());
        let path = path.to_str().expect("path");
        run(&["check", cert, "--statements", path], b"").assert_transport_error(&format!("case {i}"));
        run(&["make", "bessel-j", "--inputs", BESSEL, "--statements", path], b"")
            .assert_transport_error(&format!("make, case {i}"));
    }
    for text in [extra(&format!("1{}", rep('0', 299))), extra("[0, -0, -12]")] {
        let path = scratch("l1-list-ok.json", text.as_bytes());
        let out = run(&["check", cert, "--statements", path.to_str().expect("path")], b"");
        assert_eq!(out.code, 0, "{}", String::from_utf8_lossy(&out.stderr));
    }
}

/// Section 3 (erratum, round 3), on the command line: a number out of the
/// range of an f64 in an integer field is REJECTED with the kind echoed.
#[test]
fn s3_numbers_of_any_size_keep_the_kind_echoed() {
    let cert = make("bessel-j", BESSEL).to_string();
    let long = rep('9', 5000);
    for token in ["1e400", "-1e-400", "1.0", long.as_str()] {
        let text = cert.replacen("\"n\":3", &format!("\"n\":{token}"), 1);
        assert_ne!(text, cert);
        let out = check_text(text.as_bytes());
        assert_eq!(out.code, 1, "{token:.12}");
        let v = out.verdict();
        assert_eq!(v["status"], "REJECTED", "{token:.12}");
        assert_eq!(v["kind"], "bessel-j", "{token:.12}");
    }
}
