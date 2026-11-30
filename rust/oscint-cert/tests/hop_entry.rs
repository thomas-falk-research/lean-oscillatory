// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! The kind `hop-entry` (contract 0.2, section 8) through the public
//! interface and the command line: every row of the input table, the
//! format, the statement, the claim, the gate and the producer. The
//! arithmetic against an independent oracle is in `src/tests/hop_entry.rs`.
//!
//! The statement list is `tests/data/statements-hop.json`: a copy of
//! `stamps/statements.json` as it was before the proofs commit of batch PRP,
//! so the five PRP entries (HOP-E among them) have `proved_by` null and rule
//! 5 answers UNRESOLVED there. It is not the shipped list, in which HOP-E has
//! a proof. The gate is tested with a copy whose HOP-E entry has a
//! `proved_by` set by this test (it is not a proof); the shipped list itself
//! is exercised against this checker by `python/tests/differential.py`.

use num_bigint::BigInt;
use num_rational::BigRational;
use oscint_cert::{kinds, make, verify_bytes, PinnedRegistry, Status, HOP_ENTRY_GATE};
use serde_json::{json, Value};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

const LIST: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/statements-hop.json");

fn bin() -> String {
    std::env::var("OSCINT_CERT_BIN").unwrap_or_else(|_| env!("CARGO_BIN_EXE_oscint-cert").to_string())
}

fn scratch(name: &str, content: &[u8]) -> PathBuf {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("hop_entry");
    std::fs::create_dir_all(&dir).expect("scratch directory");
    let path = dir.join(format!("{}-{n}-{name}", std::process::id()));
    std::fs::write(&path, content).expect("scratch file");
    path
}

fn run(args: &[&str]) -> (i32, Vec<u8>, String) {
    let mut child = Command::new(bin())
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn");
    drop(child.stdin.take().map(|mut s| s.flush()));
    let out = child.wait_with_output().expect("wait");
    (
        out.status.code().expect("exit code"),
        out.stdout,
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// The shipped list (HOP-E unproved).
fn registry() -> PinnedRegistry {
    PinnedRegistry::from_bytes(&std::fs::read(LIST).expect("list"), None).expect("usable list")
}

/// The test list with a `proved_by` set on HOP-E by this test, so that
/// rules 1 to 5 can pass and the gate is reached. Not a proof of anything.
fn gate_list() -> Vec<u8> {
    let mut v: Value = serde_json::from_slice(&std::fs::read(LIST).expect("list")).expect("json");
    for e in v["statements"].as_array_mut().expect("statements") {
        if e["label"] == "HOP-E" {
            assert!(e["proved_by"].is_null(), "HOP-E must be unproved in the test list");
            e["proved_by"] = json!("a value set by tests/hop_entry.rs to reach the gate; not a proof");
        }
    }
    serde_json::to_vec_pretty(&v).expect("json")
}

fn gate_registry() -> PinnedRegistry {
    PinnedRegistry::from_bytes(&gate_list(), None).expect("usable list")
}

/// A one-dimensional complex Hermitian hopping with an on-site term.
fn inputs() -> Value {
    json!({
        "d": 1,
        "hops": [
            {"z": [1], "re": "1/3", "im": "1/2"},
            {"z": [-1], "re": "1/3", "im": "-1/2"},
            {"z": [0], "re": "-2/3", "im": "0"}
        ],
        "t": "-5/4",
        "degree": 14,
        "source": [0],
        "target": [2],
        "domain": {"type": "infinite"},
        "digits": 25
    })
}

fn cert_for(inputs: &Value, reg: &PinnedRegistry) -> Value {
    make("hop-entry", &inputs.to_string(), reg, 96).expect("certificate")
}

fn set(v: &Value, pointer: &str, value: Value) -> Value {
    let mut c = v.clone();
    *c.pointer_mut(pointer).unwrap_or_else(|| panic!("no {pointer}")) = value;
    c
}

/// A numeral of the contract (integer, `p/q` or finite decimal) as a rational.
fn rat(s: &str) -> BigRational {
    let (neg, body) = match s.strip_prefix('-') {
        Some(b) => (true, b),
        None => (false, s),
    };
    let v = if let Some((p, q)) = body.split_once('/') {
        BigRational::new(p.parse::<BigInt>().expect("p"), q.parse::<BigInt>().expect("q"))
    } else if let Some((i, f)) = body.split_once('.') {
        BigRational::new(
            format!("{i}{f}").parse::<BigInt>().expect("digits"),
            num_traits::pow(BigInt::from(10), f.len()),
        )
    } else {
        BigRational::from_integer(body.parse::<BigInt>().expect("integer"))
    };
    if neg {
        -v
    } else {
        v
    }
}

/// Revision 2 of section 8, item 5: the claim `make` writes is the
/// checker's enclosure `recomputed` with each lower end rounded down and
/// each upper end rounded up to a multiple of 10^(-digits), written as an
/// integer or a finite decimal of at most `digits` places.
fn assert_rounded_outward(claim: &Value, recomputed: &Value, digits: usize) {
    let scale = BigRational::from_integer(num_traits::pow(BigInt::from(10), digits));
    for key in ["re", "im", "amplitude", "probability"] {
        for (end, up) in [("lo", false), ("hi", true)] {
            let written = claim[key][end].as_str().expect("numeral");
            assert!(!written.contains('/') && !written.contains('e'), "{key}.{end} = {written}");
            if let Some((_, frac)) = written.split_once('.') {
                assert!(!frac.is_empty() && frac.len() <= digits && !frac.ends_with('0'), "{key}.{end} = {written}");
            }
            let exact = rat(recomputed[key][end].as_str().expect("recomputed"));
            let scaled = &exact * &scale;
            let want = if up { scaled.ceil() } else { scaled.floor() } / &scale;
            assert_eq!(rat(written), want, "{key}.{end}");
        }
    }
}

fn insert(v: &Value, pointer: &str, key: &str, value: Value) -> Value {
    let mut c = v.clone();
    c.pointer_mut(pointer)
        .and_then(Value::as_object_mut)
        .unwrap_or_else(|| panic!("no object {pointer}"))
        .insert(key.to_string(), value);
    c
}

fn verdict(cert: &Value, reg: &PinnedRegistry) -> (Status, Value) {
    let r = verify_bytes(cert.to_string().as_bytes(), reg).expect("within the limit");
    (r.status(), r.verdict().clone())
}

#[test]
fn the_kind_is_listed_and_its_certificate_is_written() {
    assert!(kinds().contains(&"hop-entry"));
    let reg = registry();
    let cert = cert_for(&inputs(), &reg);
    assert_eq!(cert["format"], "oscint-certificate/0.2");
    assert_eq!(cert["kind"], "hop-entry");
    assert_eq!(cert["assumptions"], json!(["single-site-datum-zd", "sign-convention"]));
    assert_eq!(cert["statement"]["label"], "HOP-E");
    assert_eq!(cert["statement"]["name"], "OscInt.Statements.HopEntryStatement");
    assert_eq!(
        cert["statement"]["commitment"],
        "bc0876fe4c3feae609036f028263079ba8b9fbdb64e5babc62b2a1268ee22d75"
    );
    assert_eq!(cert["inputs"], inputs());
    // the claim is exactly the checker's own enclosure at the given digits
    let (st, v) = verdict(&cert, &gate_registry());
    assert_eq!(st, Status::Unresolved);
    assert_eq!(v["reasons"], json!([HOP_ENTRY_GATE]));
    // the claim is the checker's own enclosure at the given digits, rounded
    // outward to `digits` decimal places (revision 2, item 5)
    assert_rounded_outward(&cert["claim"], &v["recomputed"], 25);
    assert_ne!(v["recomputed"], cert["claim"]);
    // with the shipped list (HOP-E unproved), rule 5 decides first
    let (st, v) = verdict(&cert, &reg);
    assert_eq!(st, Status::Unresolved);
    assert!(v["reasons"][0].as_str().expect("reason").contains("no machine-checked proof"));
    assert_eq!(v["statement"]["proved_by"], Value::Null);
    assert_eq!(v["kind"], "hop-entry");
}

/// The gate: a correct claim is UNRESOLVED with the gate's reason, never
/// CERTIFIED, for every input of a small family, also for exact point
/// claims and for wide claims.
#[test]
fn the_gate_never_certifies() {
    assert_eq!(
        HOP_ENTRY_GATE,
        "hop-entry is gated (contract 0.2, section 8): the owner has not lifted the gate"
    );
    let reg = gate_registry();
    let mut seen = 0;
    for degree in [0, 1, 3, 8] {
        for t in ["0", "1/2", "-7/3", "3"] {
            for target in [[-1], [0], [2]] {
                let i = set(&set(&set(&inputs(), "/degree", json!(degree)), "/t", json!(t)), "/target", json!(target));
                let cert = cert_for(&i, &reg);
                let (st, v) = verdict(&cert, &reg);
                assert_eq!(st, Status::Unresolved, "{degree} {t} {target:?}: {v}");
                assert_eq!(v["reasons"], json!([HOP_ENTRY_GATE]));
                // wider claims are gated as well
                let wide = json!({"lo": "-10", "hi": "10"});
                let mut w = cert.clone();
                for k in ["re", "im", "amplitude", "probability"] {
                    w["claim"][k] = wide.clone();
                }
                assert_eq!(verdict(&w, &reg).0, Status::Unresolved);
                seen += 1;
            }
        }
    }
    assert_eq!(seen, 48);
    // an exact point: no hops, target = source
    let point = json!({"d": 2, "hops": [], "t": "9/7", "degree": 5, "source": [3, -4], "target": [3, -4],
                       "domain": {"type": "infinite"}, "digits": 1});
    let cert = cert_for(&point, &reg);
    let p = json!({"lo": "1", "hi": "1"});
    let z = json!({"lo": "0", "hi": "0"});
    assert_eq!(cert["claim"], json!({"re": p, "im": z, "amplitude": p, "probability": p}));
    let (st, v) = verdict(&cert, &reg);
    assert_eq!((st, v["reasons"].clone()), (Status::Unresolved, json!([HOP_ENTRY_GATE])));
    // a point claim where the checker's enclosure is not that point is not accepted
    let cert = cert_for(&inputs(), &reg);
    let re_lo = cert["claim"]["re"]["lo"].clone();
    let pinched = set(&cert, "/claim/re", json!({"lo": re_lo, "hi": re_lo}));
    assert_ne!(verdict(&pinched, &reg).0, Status::Certified);
    assert_ne!(verdict(&pinched, &reg).1["reasons"], json!([HOP_ENTRY_GATE]));
}

/// Rule 4: a claim disjoint from the checker's enclosure in any one of the
/// four keys is REJECTED; a claim straddling an end is UNRESOLVED after
/// the second comparison.
#[test]
fn disjoint_claims_are_rejected_and_straddling_ones_unresolved() {
    let reg = gate_registry();
    let cert = cert_for(&inputs(), &reg);
    for (key, far) in [
        ("re", json!({"lo": "5", "hi": "6"})),
        ("im", json!({"lo": "-6", "hi": "-5"})),
        ("amplitude", json!({"lo": "2", "hi": "3"})),
        ("probability", json!({"lo": "-1", "hi": "-1/2"})),
    ] {
        let c = set(&cert, &format!("/claim/{key}"), far);
        let (st, v) = verdict(&c, &reg);
        assert_eq!(st, Status::Rejected, "{key}: {v}");
        assert!(v["reasons"][0].as_str().expect("reason").contains(key), "{key}: {}", v["reasons"]);
    }
    // straddling: the claim ends inside the checker's enclosure
    let exact = verdict(&cert, &reg).1["recomputed"].clone();
    let hi = exact["re"]["hi"].as_str().expect("hi").to_string();
    let c = set(&cert, "/claim/re", json!({"lo": hi, "hi": "10"}));
    let (st, v) = verdict(&c, &reg);
    assert_eq!(st, Status::Unresolved, "{v}");
    assert!(v["reasons"][0].as_str().expect("reason").contains("at 25 and at 60 digits"), "{}", v["reasons"]);
    // a claim that misses only the first modulus enclosure is contained at
    // the second: the amplitude claim is the first enclosure narrowed to its
    // second-pass end points, which the checker finds at 2*digits + 10
    let one_digit = set(&inputs(), "/digits", json!(1));
    let coarse = cert_for(&one_digit, &reg);
    let fine = cert_for(&set(&inputs(), "/digits", json!(12)), &reg);
    let c = set(&coarse, "/claim/amplitude", fine["claim"]["amplitude"].clone());
    let c = set(&c, "/claim/probability", fine["claim"]["probability"].clone());
    let (st, v) = verdict(&c, &reg);
    assert_eq!((st, v["reasons"].clone()), (Status::Unresolved, json!([HOP_ENTRY_GATE])), "{v}");
}

/// Every REJECTED row of the input table, the format, the statement, the
/// assumptions and the claim's shape.
#[test]
fn every_rejected_row() {
    let reg = gate_registry();
    let cert = cert_for(&inputs(), &reg);
    let base = inputs();
    let hops = |h: Value| set(&base, "/hops", h);
    let with = |pointer: &str, value: Value| set(&cert, &format!("/inputs{pointer}"), value);
    let cases: Vec<(&str, Value)> = vec![
        ("d < 0", with("/d", json!(-1))),
        ("z of the wrong length", set(&cert, "/inputs", hops(json!([{"z": [1, 0], "re": "1", "im": "0"}, {"z": [-1], "re": "1", "im": "0"}])))),
        ("z of length 0 for d = 1", set(&cert, "/inputs", hops(json!([{"z": [], "re": "1", "im": "0"}])))),
        ("two entries with one z", set(&cert, "/inputs", hops(json!([
            {"z": [1], "re": "1", "im": "0"}, {"z": [-1], "re": "1", "im": "0"}, {"z": [1], "re": "1", "im": "0"}])))),
        ("two entries with z = 0", set(&cert, "/inputs", hops(json!([{"z": [0], "re": "1", "im": "0"}, {"z": [0], "re": "2", "im": "0"}])))),
        ("no partner -z", set(&cert, "/inputs", hops(json!([{"z": [1], "re": "1", "im": "0"}])))),
        ("re not conjugate", set(&cert, "/inputs", hops(json!([{"z": [1], "re": "1", "im": "0"}, {"z": [-1], "re": "2", "im": "0"}])))),
        ("im not conjugate (equal instead of opposite)", set(&cert, "/inputs", hops(json!([
            {"z": [1], "re": "0", "im": "1/2"}, {"z": [-1], "re": "0", "im": "1/2"}])))),
        ("z = 0 with im != 0", set(&cert, "/inputs", hops(json!([{"z": [0], "re": "1", "im": "1/1000"}])))),
        ("N < 0", with("/degree", json!(-1))),
        ("source of the wrong length", with("/source", json!([0, 0]))),
        ("target of the wrong length", with("/target", json!([]))),
        ("domain periodic", with("/domain", json!({"type": "periodic"}))),
        ("domain open box", with("/domain", json!({"type": "open", "box": [[-5], [5]]}))),
        ("domain with an extra key", with("/domain", json!({"type": "infinite", "size": 3}))),
        ("domain as a string", with("/domain", json!("infinite"))),
        ("domain null", with("/domain", Value::Null)),
        ("digits 0", with("/digits", json!(0))),
        ("digits 101", with("/digits", json!(101))),
        ("digits -3", with("/digits", json!(-3))),
        ("digits as a string", with("/digits", json!("25"))),
        ("d as a string", with("/d", json!("1"))),
        ("t a float", with("/t", serde_json::from_str("1.5").expect("float"))),
        ("t malformed", with("/t", json!("1/0"))),
        ("re malformed", with("/hops/0/re", json!("+1"))),
        ("a z coordinate not an integer", with("/hops/0/z", json!(["1"]))),
        ("hops not an array", with("/hops", json!({}))),
        ("an entry with an extra key", insert(&cert, "/inputs/hops/2", "x", json!(1))),
        ("an extra input", insert(&cert, "/inputs", "extra", json!(0))),
        ("format 0.1", set(&cert, "/format", json!("oscint-certificate/0.1"))),
        ("wrong commitment", set(&cert, "/statement/commitment", json!("00"))),
        ("wrong name", set(&cert, "/statement/name", json!("OscInt.Statements.HopEntry"))),
        ("statement null", set(&cert, "/statement", Value::Null)),
        ("assumptions reversed", set(&cert, "/assumptions", json!(["sign-convention", "single-site-datum-zd"]))),
        ("assumptions of another kind", set(&cert, "/assumptions", json!(["unit-l1-datum"]))),
        ("claim without probability", set(&cert, "/claim", json!({"re": cert["claim"]["re"], "im": cert["claim"]["im"], "amplitude": cert["claim"]["amplitude"]}))),
        ("claim lo > hi", set(&cert, "/claim/im", json!({"lo": "1", "hi": "0"}))),
        ("claim a bare enclosure", set(&cert, "/claim", cert["claim"]["re"].clone())),
    ];
    for (name, c) in &cases {
        let (st, v) = verdict(c, &reg);
        assert_eq!(st, Status::Rejected, "{name}: {}", v["reasons"]);
        assert_eq!(v["kind"], "hop-entry", "{name}");
        assert_eq!(v["recomputed"], Value::Null, "{name}");
    }
    // rule 1 before rule 2: d > 4 with a malformed field elsewhere
    let c = set(&with("/d", json!(5)), "/inputs/digits", json!(0));
    assert_eq!(verdict(&c, &reg).0, Status::Rejected);
    // make refuses every REJECTED input
    for (name, c) in cases.iter().take(29) {
        assert!(make("hop-entry", &c["inputs"].to_string(), &reg, 96).is_err(), "make, {name}");
    }
}

/// Every UNRESOLVED row of the input table, and the budget.
#[test]
fn every_unresolved_row() {
    let reg = gate_registry();
    let cert = cert_for(&inputs(), &reg);
    let with = |pointer: &str, value: Value| set(&cert, &format!("/inputs{pointer}"), value);
    let many: Vec<Value> = (1..=33)
        .flat_map(|k| [json!({"z": [k], "re": "1", "im": "0"}), json!({"z": [-k], "re": "1", "im": "0"})])
        .collect();
    assert_eq!(many.len(), 66);
    let long = format!("1/{}", "3".repeat(99));
    assert_eq!(long.len(), 101);
    let five = json!({"d": 5, "hops": [{"z": [0, 0, 0, 0, 1], "re": "1", "im": "0"}, {"z": [0, 0, 0, 0, -1], "re": "1", "im": "0"}],
                      "t": "1", "degree": 2, "source": [0, 0, 0, 0, 0], "target": [0, 0, 0, 0, 0],
                      "domain": {"type": "infinite"}, "digits": 5});
    let cases: Vec<(&str, Value)> = vec![
        ("d > 4", set(&cert, "/inputs", five)),
        ("more than 64 entries", with("/hops", Value::Array(many))),
        ("a z coordinate above 1000", with("/hops", json!([{"z": [1001], "re": "1", "im": "0"}, {"z": [-1001], "re": "1", "im": "0"}]))),
        ("N > 256", with("/degree", json!(257))),
        ("a source coordinate above 10^6", with("/source", json!([1_000_001]))),
        ("a target coordinate above 10^6", with("/target", json!([-1_000_001]))),
        ("t of 101 characters", with("/t", json!(long))),
        ("re of 101 characters", with("/hops", json!([{"z": [0], "re": long, "im": "0"}]))),
        ("im of 101 characters", with("/hops", json!([{"z": [1], "re": "0", "im": long}, {"z": [-1], "re": "0", "im": format!("-{long}")}]))),
        // the budget: 8 hops in d = 4 and N = 256 reach far more sites than it allows
        ("the budget of sites times hops times N", set(&cert, "/inputs", json!({
            "d": 4, "t": "1/10", "degree": 256, "source": [0, 0, 0, 0], "target": [0, 0, 0, 0],
            "domain": {"type": "infinite"}, "digits": 5,
            "hops": [{"z": [1, 0, 0, 0], "re": "1", "im": "0"}, {"z": [-1, 0, 0, 0], "re": "1", "im": "0"},
                     {"z": [0, 1, 0, 0], "re": "1", "im": "0"}, {"z": [0, -1, 0, 0], "re": "1", "im": "0"},
                     {"z": [0, 0, 1, 0], "re": "1", "im": "0"}, {"z": [0, 0, -1, 0], "re": "1", "im": "0"},
                     {"z": [0, 0, 0, 1], "re": "1", "im": "0"}, {"z": [0, 0, 0, -1], "re": "1", "im": "0"}]}))),
    ];
    for (name, c) in &cases {
        let start = std::time::Instant::now();
        let (st, v) = verdict(c, &reg);
        assert_eq!(st, Status::Unresolved, "{name}: {}", v["reasons"]);
        assert_ne!(v["reasons"], json!([HOP_ENTRY_GATE]), "{name}");
        assert!(start.elapsed() < std::time::Duration::from_secs(10), "{name}: {:?}", start.elapsed());
        assert!(make("hop-entry", &c["inputs"].to_string(), &reg, 96).is_err(), "make, {name}");
    }
    // the boundaries themselves are inside the range
    let edge = json!({"d": 4, "hops": [{"z": [1000, 0, 0, -1000], "re": "1/2", "im": "1/3"}, {"z": [-1000, 0, 0, 1000], "re": "1/2", "im": "-1/3"}],
                      "t": "-1", "degree": 3, "source": [1_000_000, 0, 0, -1_000_000], "target": [999_000, 0, 0, -999_000],
                      "domain": {"type": "infinite"}, "digits": 100});
    let c = cert_for(&edge, &reg);
    assert_eq!(verdict(&c, &reg).1["reasons"], json!([HOP_ENTRY_GATE]));
}

/// Two inputs beyond the conformance envelope of item 4' (N = 64; 64
/// entries) that this checker's budgets still admit: decided, and the claim
/// `make` writes (rounded outward, item 5) is short although the exact
/// enclosure has an end point of 4214 characters.
#[test]
fn beyond_the_envelope_within_the_budgets() {
    let reg = gate_registry();
    // d = 2, the four nearest neighbours with complex coefficients, N = 64:
    // (2N+1)^2/2 + ... = 8321 reachable sites
    let square = json!({"d": 2, "t": "3/5", "degree": 64, "source": [0, 0], "target": [3, -2],
        "domain": {"type": "infinite"}, "digits": 30,
        "hops": [{"z": [1, 0], "re": "1/2", "im": "1/4"}, {"z": [-1, 0], "re": "1/2", "im": "-1/4"},
                 {"z": [0, 1], "re": "-1", "im": "0"}, {"z": [0, -1], "re": "-1", "im": "0"}]});
    // d = 1, 64 entries (offsets +-1..+-32), N = 64: 4097 reachable sites
    let wide: Vec<Value> = (1..=32)
        .flat_map(|k| [json!({"z": [k], "re": format!("1/{k}"), "im": "1/7"}), json!({"z": [-k], "re": format!("1/{k}"), "im": "-1/7"})])
        .collect();
    let line = json!({"d": 1, "t": "1/9", "degree": 64, "source": [0], "target": [5],
        "domain": {"type": "infinite"}, "digits": 30, "hops": wide});
    let start = std::time::Instant::now();
    let cert = cert_for(&square, &reg);
    let (st, v) = verdict(&cert, &reg);
    assert_eq!((st, v["reasons"].clone()), (Status::Unresolved, json!([HOP_ENTRY_GATE])), "square");
    eprintln!("square: made and checked in {:?}", start.elapsed());
    // the line: the checker's exact enclosure has an end point of more than
    // 4000 characters (4214); revision 2, item 5: `make` writes it rounded
    // outward to `digits` places, and the checker decides it
    let start = std::time::Instant::now();
    let cert = cert_for(&line, &reg);
    let (st, v) = verdict(&cert, &reg);
    assert_eq!((st, v["reasons"].clone()), (Status::Unresolved, json!([HOP_ENTRY_GATE])), "line");
    assert!(v["recomputed"]["probability"].is_null(), "an exact end point above 4000 characters is not printed");
    for key in ["re", "im", "amplitude", "probability"] {
        for end in ["lo", "hi"] {
            // a sign, one integer digit, the point and 30 places
            assert!(cert["claim"][key][end].as_str().expect("numeral").len() <= 34, "{key}.{end}");
        }
    }
    eprintln!("line: made and checked in {:?}", start.elapsed());
}

/// Revision 2 of section 8, item 4' (the lead's correction of item 4):
/// the corners of the conformance envelope (at most 16 entries, N <= 32, at
/// most 2000 sites in R_N(y), D, the reduced time's numerator and
/// denominator and every reduced coefficient numerator at most 10^6 in
/// modulus) are decided by exact arithmetic, and item 5: the claim `make`
/// writes stays far within 4000 characters per numeral.
#[test]
fn the_corners_of_the_envelope_are_decided() {
    let reg = gate_registry();
    let entry = |z: Value, re: &str, im: &str| json!({"z": z, "re": re, "im": im});
    let conj = |im: &str| if let Some(p) = im.strip_prefix('-') { p.to_string() } else if im == "0" { "0".into() } else { format!("-{im}") };
    let pairs = |zs: &[Value], coef: &dyn Fn(usize) -> (String, String)| -> Vec<Value> {
        zs.iter()
            .enumerate()
            .flat_map(|(j, z)| {
                let (re, im) = coef(j);
                let minus: Vec<i64> = z.as_array().expect("z").iter().map(|c| -c.as_i64().expect("int")).collect();
                [entry(z.clone(), &re, &im), entry(json!(minus), &re, &conj(&im))]
            })
            .collect()
    };
    let line: Vec<Value> = [1, 2, 3, 4, 5, 6, 7, 31].iter().map(|k| json!([k])).collect();
    let e = |j: usize, d: usize| -> Value { let mut z = vec![0i64; d]; z[j] = 1; json!(z) };
    let corners: Vec<(&str, Value)> = vec![
        (
            "d = 1: 16 entries, 1921 sites, D = 999999, numerators 10^6, t = -10^6/999999",
            json!({"d": 1, "t": "-1000000/999999", "degree": 32, "source": [0], "target": [3],
                   "domain": {"type": "infinite"}, "digits": 100,
                   "hops": pairs(&line, &|j| (format!("{}/999", 1_000_000 - 7 * j), format!("-{}/1001", 1_000_000 - 11 * j)))}),
        ),
        (
            "d = 1: the largest radius (D = 1, numerators 10^6, t = 10^6)",
            json!({"d": 1, "t": "1000000", "degree": 32, "source": [0], "target": [0],
                   "domain": {"type": "infinite"}, "digits": 100,
                   "hops": pairs(&line, &|_| ("1000000".into(), "-1000000".into()))}),
        ),
        (
            "d = 2: the four nearest neighbours, N = 31 (1985 sites), D = 999999",
            json!({"d": 2, "t": "999999/1000000", "degree": 31, "source": [0, 0], "target": [5, -4],
                   "domain": {"type": "infinite"}, "digits": 50,
                   "hops": pairs(&[e(0, 2), e(1, 2)], &|j| if j == 0 { ("1000000/999".into(), "-999999/1001".into()) } else { ("-1/1001".into(), "0".into()) })}),
        ),
        (
            "d = 4: the eight nearest neighbours, N = 5 (1201 sites)",
            json!({"d": 4, "t": "-3/7", "degree": 5, "source": [0, 0, 0, 0], "target": [1, 1, 0, -1],
                   "domain": {"type": "infinite"}, "digits": 30,
                   "hops": pairs(&[e(0, 4), e(1, 4), e(2, 4), e(3, 4)], &|j| (format!("{}/{}", j + 1, 999 - j), format!("{}/1000", j + 2)))}),
        ),
    ];
    for (name, i) in corners {
        let entries = i["hops"].as_array().expect("hops").len();
        assert!(entries <= 16, "{name}");
        let start = std::time::Instant::now();
        let cert = cert_for(&i, &reg);
        let made = start.elapsed();
        let (st, v) = verdict(&cert, &reg);
        assert_eq!((st, v["reasons"].clone()), (Status::Unresolved, json!([HOP_ENTRY_GATE])), "{name}: {v}");
        let longest = ["re", "im", "amplitude", "probability"]
            .iter()
            .flat_map(|k| ["lo", "hi"].map(|e| cert["claim"][k][e].as_str().expect("numeral").len()))
            .max()
            .expect("ends");
        assert!(longest <= 4000, "{name}: {longest}");
        eprintln!("{name}: made in {made:?}, made and checked in {:?}; longest claim numeral {longest} characters", start.elapsed());
    }
}

/// The command line: `make hop-entry` writes the certificate, says on
/// standard error that the checker will not certify it, exits 0; `check`
/// gives the library's verdict, byte for byte; make's failures exit 3.
#[test]
fn the_command_line() {
    let gate = scratch("gate-list.json", &gate_list());
    let gate = gate.to_str().expect("path");
    let (code, stdout, stderr) = run(&["make", "hop-entry", "--inputs", &inputs().to_string(), "--statements", gate]);
    assert_eq!(code, 0, "{stderr}");
    assert!(stderr.contains(HOP_ENTRY_GATE), "{stderr}");
    let cert: Value = serde_json::from_slice(&stdout).expect("certificate");
    assert_eq!(cert, cert_for(&inputs(), &gate_registry()));
    let path = scratch("cert.json", &stdout);
    for (list, reg) in [(gate, gate_registry()), (LIST, registry())] {
        let (code, out, err) = run(&["check", path.to_str().expect("path"), "--statements", list]);
        assert_eq!(code, 2, "{err}");
        let api = verify_bytes(&stdout, &reg).expect("within the limit");
        assert_eq!(String::from_utf8_lossy(&out), format!("{}\n", api.verdict_text()));
    }
    // rejected inputs: exit 3, nothing on standard output
    let bad = set(&inputs(), "/digits", json!(0));
    let (code, out, err) = run(&["make", "hop-entry", "--inputs", &bad.to_string(), "--statements", gate]);
    assert_eq!((code, out.is_empty()), (3, true), "{err}");
    // the statement must be in the list
    let old = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/statements.json");
    let (code, out, err) = run(&["make", "hop-entry", "--inputs", &inputs().to_string(), "--statements", old]);
    assert_eq!((code, out.is_empty()), (3, true), "{err}");
    assert!(err.contains("HOP-E"), "{err}");
    // the other kinds still write nothing on standard error
    let (code, _, err) = run(&["make", "bessel-j", "--inputs", r#"{"n": 1, "x": "1"}"#, "--statements", gate]);
    assert_eq!((code, err.as_str()), (0, ""));
}

/// Revision 2 of section 8, item 3: the Hermitian condition between two
/// numerals is a section-2 condition: exact when both have at most 4000
/// characters, otherwise from the text where it suffices, otherwise
/// UNRESOLVED by the length limit.
#[test]
fn the_hermitian_condition_between_long_numerals() {
    let reg = gate_registry();
    let cert = cert_for(&inputs(), &reg);
    let pair = |re1: &str, im1: &str, re2: &str, im2: &str| {
        set(&cert, "/inputs/hops", json!([{"z": [1], "re": re1, "im": im1}, {"z": [-1], "re": re2, "im": im2}]))
    };
    let zeros = |n: usize| "0".repeat(n);
    let long_int = format!("1{}", zeros(4000)); // 4001 characters
    let cases: Vec<(&str, Value, Status)> = vec![
        // decided from the digits: conjugate, so the length limit decides (UNRESOLVED)
        ("long integers, conjugate", pair("0", &long_int, "0", &format!("-{long_int}")), Status::Unresolved),
        ("long decimals with trailing zeros, equal re", pair(&format!("1.5{}", zeros(3998)), "0", "1.5", "0"), Status::Unresolved),
        // decided from the digits: not conjugate (REJECTED, rule 1)
        ("long integers, im equal instead of opposite", pair("0", &long_int, "0", &long_int), Status::Rejected),
        ("long decimals, re differ", pair(&format!("1.5{}1", zeros(3997)), "0", "1.5", "0"), Status::Rejected),
        ("by the signs", pair(&format!("-{long_int}"), "0", &long_int, "0"), Status::Rejected),
        // a long fraction with equal signs: undecided by the text, so the
        // length limit decides (UNRESOLVED), even though the values differ
        ("long fractions", pair(&format!("1/{}", "3".repeat(3999)), "0", &format!("2/{}", "3".repeat(3999)), "0"), Status::Unresolved),
        // both at most 4000 characters: exact
        ("4000 characters, exact, differ", pair(&format!("1/{}", "3".repeat(3998)), "0", &format!("2/{}", "3".repeat(3998)), "0"), Status::Rejected),
        ("4000 characters, exact, equal", pair(&format!("1/{}", "3".repeat(3998)), "0", &format!("2/{}6", "6".repeat(3997)), "0"), Status::Unresolved),
    ];
    for (name, c, want) in cases {
        let (st, v) = verdict(&c, &reg);
        assert_eq!(st, want, "{name}: {}", v["reasons"]);
    }
}

/// Revision 2 of section 8, item 6: the `re` and `im` enclosures do not
/// depend on `digits`; only amplitude and probability do.
#[test]
fn re_and_im_do_not_depend_on_digits() {
    let reg = gate_registry();
    let at = |g: u64| {
        let c = cert_for(&set(&inputs(), "/digits", json!(g)), &reg);
        verdict(&c, &reg).1["recomputed"].clone()
    };
    let (one, many) = (at(1), at(90));
    assert_eq!(one["re"], many["re"]);
    assert_eq!(one["im"], many["im"]);
    assert_ne!(one["amplitude"], many["amplitude"]);
    assert_ne!(one["probability"], many["probability"]);
}

/// Beyond the envelope of item 4' (64 entries whose numerals have pairwise
/// distinct 17-digit denominators, so that D has about 3500 bits; N = 12)
/// this checker's budget answers UNRESOLVED, at once, before the
/// recurrence (0.4.0 before revision 2 spent 12 s before its limb budget
/// stopped it; an exact computation of the full N = 64 case did not finish
/// in 30 minutes).
#[test]
fn distinct_denominators_beyond_the_envelope_meet_the_budget() {
    let reg = gate_registry();
    let hops: Vec<Value> = (1..=32u64)
        .flat_map(|k| {
            let re = format!("1/{}", 10_000_000_000_000_001u64 + 4 * k);
            let im = format!("1/{}", 10_000_000_000_000_003u64 + 4 * k);
            [json!({"z": [k], "re": re, "im": im}), json!({"z": [-(k as i64)], "re": re, "im": format!("-{im}")})]
        })
        .collect();
    for h in &hops {
        assert!(h["re"].as_str().expect("re").len() <= 20 && h["im"].as_str().expect("im").len() <= 20);
    }
    // ADOPT-R22 proposal: the limb estimate counts the target cone's sets
    // (rho_{min(k-1, N-k+1)} sites at step k), so at N = 12 (about 2.2e9 limb
    // products; 5.1e9 with the full reach of 0.5.0) the input is now decided,
    // and the budget is exercised at N = 16 (about 5.2e9; 1.25e10 before)
    let wide = json!({"re": {"lo": "-2", "hi": "2"}, "im": {"lo": "-2", "hi": "2"},
                      "amplitude": {"lo": "0", "hi": "1"}, "probability": {"lo": "0", "hi": "1"}});
    let base = cert_for(&inputs(), &reg);
    for (degree, decided) in [(12, true), (16, false)] {
        let i = json!({"d": 1, "t": "-12345678901/9876543", "degree": degree, "source": [0], "target": [0],
                       "domain": {"type": "infinite"}, "digits": 30, "hops": hops});
        let c = set(&set(&base, "/inputs", i), "/claim", wide.clone());
        let start = std::time::Instant::now();
        let (st, v) = verdict(&c, &reg);
        assert_eq!(st, Status::Unresolved, "{v}");
        let reason = v["reasons"][0].as_str().expect("reason");
        if decided {
            assert_eq!(reason, HOP_ENTRY_GATE, "{degree}");
        } else {
            assert!(reason.contains("limb products") && reason.contains("outside the conformance envelope"), "{reason}");
            assert!(start.elapsed() < std::time::Duration::from_secs(2), "{:?}", start.elapsed());
        }
    }
}
