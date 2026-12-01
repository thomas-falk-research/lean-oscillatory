// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! Contract 0.3, revision 1, inside the crate: every row of the fixture
//! matrix through the API (the `both` rows through the public
//! `verify_bytes_with`, `verify_reader_with` and, without options,
//! `verify_bytes`; the rows with `act` `on` through the test-only
//! activation path of section 8, `api::verify_bytes_activation_test`, which
//! exists only in this test build), the activation constant, the control
//! that turns it on in a test-local copy, and the parts of the 0.3 verdict
//! the matrix does not reach (internal failure, rule order, reasons).
//! `tests/contract_v03.rs` runs every `both` row through the public API and
//! the built binary.

use crate as the_crate;

#[path = "../../tests/support/matrix_v03.rs"]
mod matrix;

use crate::accept::read_acceptance;
use crate::api::verify_bytes_activation_test;
use crate::check::{
    check_guarded, check_guarded_with, check_staged_with, forced, load_statements_expecting, Build, Rules,
    Stage, Status, CHECKER, HOP_ENTRY_ACTIVATED, HOP_ENTRY_NOT_ACTIVATED, SHIPPED,
};
use crate::sha256::sha256_hex;
use crate::{verify_bytes, verify_bytes_with, verify_reader_with, PinnedRegistry, VerifyOptions};
use matrix::{check_error, check_verdict, fixtures, rows, run_api, ApiOutcome, Fixtures, Row};
use serde_json::Value;

/// One row through the API: the verdict or the transport error against the
/// row's expectations, and for `both` rows the same answer from
/// `verify_reader_with` and (without options) `verify_bytes`. Returns the
/// result column of the table.
fn api_row(row: &Row, fx: &Fixtures) -> Result<String, String> {
    let verify: matrix::Verify = if row.act == "on" {
        verify_bytes_activation_test
    } else {
        verify_bytes_with
    };
    match run_api(row, fx, verify) {
        ApiOutcome::Verdict(r) => {
            check_verdict(row, fx, i32::from(r.exit_code()), r.verdict())
                .map_err(|e| format!("{}: {e}", row.id))?;
            if row.iface == "both" {
                // the reader and, without options, the entry point of 0.2
                // give the same verdict
                let registry =
                    PinnedRegistry::from_bytes(fx.get(&row.list), matrix::statements_pin(row, fx).as_deref())
                        .expect("the registry was built once");
                let acceptance = row.pair().then(|| {
                    crate::PinnedAcceptance::from_bytes(
                        fx.get(&row.acc),
                        &matrix::acceptance_pin(row, fx).expect("a pin"),
                        &registry,
                    )
                    .expect("the acceptance was built once")
                });
                let options = VerifyOptions {
                    acceptance: acceptance.as_ref(),
                    require_format_03: row.reqfmt == "0.3",
                };
                let read = verify_reader_with(fx.get(&row.cert), &registry, &options)
                    .map_err(|e| format!("{}: the reader: {e}", row.id))?;
                if read.verdict() != r.verdict() {
                    return Err(format!("{}: the reader gives another verdict", row.id));
                }
                if !row.pair() && row.reqfmt == "none" {
                    let plain = verify_bytes(fx.get(&row.cert), &registry)
                        .map_err(|e| format!("{}: verify_bytes: {e}", row.id))?;
                    if plain.verdict() != r.verdict() {
                        return Err(format!("{}: verify_bytes gives another verdict", row.id));
                    }
                }
            }
            Ok(format!(
                "exit {} {} {} accepted={}",
                r.exit_code(),
                r.status().as_str(),
                r.verdict()["format"].as_str().unwrap_or_default(),
                r.verdict()
                    .get("accepted")
                    .map_or("absent".into(), Value::to_string)
            ))
        }
        ApiOutcome::Transport(e) => {
            if row.exit != 3 {
                return Err(format!("{}: a transport error ({e}), expected a verdict", row.id));
            }
            check_error(row, &e)?;
            Ok(format!("exit 3 NONE {}", matrix::variant(&e)))
        }
    }
}

/// Contract 0.3, section 9: every row of the matrix through the API, the
/// rows with `act` `on` through the test-only path of section 8.
#[test]
fn every_row_of_the_matrix_through_the_api() {
    let fx = fixtures();
    let rows = rows();
    let mut failures = Vec::new();
    println!("id\tiface\tact\texpected\tapi");
    for row in &rows {
        let expected = format!("exit {} {} {}", row.exit, row.status, row.vformat);
        match api_row(row, &fx) {
            Ok(got) => println!("{}\t{}\t{}\t{expected}\t{got}", row.id, row.iface, row.act),
            Err(e) => {
                println!("{}\t{}\t{}\t{expected}\tFAILED {e}", row.id, row.iface, row.act);
                failures.push(e);
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{} rows failed:\n{}",
        failures.len(),
        failures.join("\n")
    );
    assert_eq!(
        rows.iter().filter(|r| r.act == "on").count(),
        10,
        "ten rows with act on"
    );
}

/// Contract 0.3, section 8: the activation constant is `false` in version
/// 0.5.0, and the shipped build carries it.
#[test]
fn the_activation_constant_is_false() {
    // read at run time (black_box), so that the test, not the build, fails
    assert!(!std::hint::black_box(HOP_ENTRY_ACTIVATED));
    assert!(!std::hint::black_box(SHIPPED).hop_entry_activated);
    assert_eq!(SHIPPED.checker, CHECKER);
    assert_eq!(CHECKER, concat!("oscint-cert-rs ", env!("CARGO_PKG_VERSION")));
    assert_eq!(env!("CARGO_PKG_VERSION"), "0.5.0");
}

/// The inputs of row N18 (c-he-0.3.json, the pinned statements.json and the
/// pinned m-all.json), as the crate's checking function takes them.
fn n18(
    fx: &Fixtures,
) -> (
    Vec<u8>,
    crate::check::StatementList,
    crate::accept::AcceptanceTable,
) {
    let list = load_statements_expecting(fx.get("statements.json"), Some(&fx.sha256("statements.json")))
        .expect("statements.json");
    let table = read_acceptance(fx.get("m-all.json"), &fx.sha256("m-all.json"), &list).expect("m-all.json");
    (fx.get("c-he-0.3.json").to_vec(), list, table)
}

/// Contract 0.3, sections 8 and 9: the shipped build answers UNRESOLVED by
/// the gate on row N18's inputs, and the activation constant set to `true`
/// in a test-local copy turns that row into CERTIFIED: the gate test is
/// live. (The brief named row N12 for this; in the frozen matrix that row
/// is `lattice-population` with m-lsd.json, UNRESOLVED by rule 7, and the
/// page names N18.)
#[test]
fn the_gate_is_live_on_row_n18() {
    let fx = fixtures();
    let (cert, list, table) = n18(&fx);
    let rules = Rules::V03 {
        acceptance: Some(&table),
    };
    // the shipped build
    let (st, v, stage) = check_staged_with(&cert, &list, rules, &SHIPPED);
    assert_eq!((st, stage), (Status::Unresolved, Stage::Activation));
    assert_eq!(v["reasons"], serde_json::json!([HOP_ENTRY_NOT_ACTIVATED]));
    assert!(HOP_ENTRY_NOT_ACTIVATED.contains("activation gate"));
    assert_eq!(v["accepted"], true);
    // the public API of the shipped build
    let registry = PinnedRegistry::from_bytes(fx.get("statements.json"), Some(&fx.sha256("statements.json")))
        .expect("registry");
    let acceptance =
        crate::PinnedAcceptance::from_bytes(fx.get("m-all.json"), &fx.sha256("m-all.json"), &registry)
            .expect("acceptance");
    let options = VerifyOptions {
        acceptance: Some(&acceptance),
        require_format_03: false,
    };
    let r = verify_bytes_with(&cert, &registry, &options).expect("a verdict");
    assert_eq!(r.status(), Status::Unresolved);
    assert_eq!(r.reasons(), [HOP_ENTRY_NOT_ACTIVATED]);
    // the control: a test-local copy of the constant, set to true
    const HOP_ENTRY_ACTIVATED_LOCAL_COPY: bool = true;
    let copy = Build {
        hop_entry_activated: HOP_ENTRY_ACTIVATED_LOCAL_COPY,
        checker: CHECKER,
    };
    let (st, v, stage) = check_staged_with(&cert, &list, rules, &copy);
    assert_eq!((st, stage), (Status::Certified, Stage::Certified), "{v}");
    // and the test-only path of section 8 does the same, marked
    let r = verify_bytes_activation_test(&cert, &registry, &options).expect("a verdict");
    assert_eq!(r.status(), Status::Certified);
    assert!(r.verdict()["checker"]
        .as_str()
        .is_some_and(|c| c.ends_with("+activation-test")));
    // row N12's inputs, which the brief named: UNRESOLVED (rule 7)
    let m_lsd =
        crate::PinnedAcceptance::from_bytes(fx.get("m-lsd.json"), &fx.sha256("m-lsd.json"), &registry)
            .expect("m-lsd");
    let options = VerifyOptions {
        acceptance: Some(&m_lsd),
        require_format_03: false,
    };
    let r = verify_bytes_with(fx.get("c-lp-0.3.json"), &registry, &options).expect("a verdict");
    assert_eq!(r.status(), Status::Unresolved);
    assert_eq!(r.verdict()["accepted"], false);
}

/// Section 6: the activation path leaves legacy certificates alone: the
/// gate of contract 0.2 holds whatever the activation (rows L05 and L06
/// run it; here the stage is checked as well).
#[test]
fn legacy_hop_entry_keeps_the_gate_of_0_2_when_activated() {
    let fx = fixtures();
    let (_, list, _) = n18(&fx);
    for build in [&SHIPPED, &crate::check::ACTIVATION_TEST] {
        let (st, v, stage) = check_staged_with(fx.get("c-he-0.2.json"), &list, Rules::V02, build);
        assert_eq!((st, stage), (Status::Unresolved, Stage::Gate));
        assert_eq!(v["format"], "oscint-verdict/0.2");
        assert!(v.get("accepted").is_none());
    }
    // a 0.2 certificate never reaches the rules of 0.3 through the API
    let registry = PinnedRegistry::from_bytes(fx.get("statements.json"), Some(&fx.sha256("statements.json")))
        .expect("registry");
    let r = verify_bytes_activation_test(fx.get("c-he-0.2.json"), &registry, &VerifyOptions::default())
        .expect("a verdict");
    assert_eq!(r.status(), Status::Unresolved);
    assert_eq!(r.reasons(), [crate::HOP_ENTRY_GATE]);
}

/// Section 5: the rules in their order, each with its stage and reason.
#[test]
fn rules_6_to_9_in_order() {
    let fx = fixtures();
    let sha = fx.sha256("statements.json");
    let pinned = load_statements_expecting(fx.get("statements.json"), Some(&sha)).expect("pinned");
    let unpinned = load_statements_expecting(fx.get("statements.json"), None).expect("unpinned");
    let all = read_acceptance(fx.get("m-all.json"), &fx.sha256("m-all.json"), &pinned).expect("m-all");
    let hope = read_acceptance(fx.get("m-hope.json"), &fx.sha256("m-hope.json"), &pinned).expect("m-hope");
    let le = fx.get("c-le-0.3.json");
    let stage = |cert: &[u8], list, acceptance| {
        let (st, v, stage) = check_staged_with(cert, list, Rules::V03 { acceptance }, &SHIPPED);
        (st, stage, v)
    };
    // rule 6 before rule 7 (no list pin, no manifest)
    let (st, sg, v) = stage(le, &unpinned, None);
    assert_eq!((st, sg), (Status::Unresolved, Stage::Pin));
    assert!(
        v["reasons"][0].as_str().is_some_and(|r| r.contains("rule 6")),
        "{v}"
    );
    // rule 7: no manifest, then a manifest that does not list LS-D
    let (st, sg, v) = stage(le, &pinned, None);
    assert_eq!((st, sg), (Status::Unresolved, Stage::Acceptance));
    assert!(
        v["reasons"][0]
            .as_str()
            .is_some_and(|r| r.contains("no acceptance manifest")),
        "{v}"
    );
    assert!(v["accepted"].is_null());
    let (st, sg, v) = stage(le, &pinned, Some(&hope));
    assert_eq!((st, sg), (Status::Unresolved, Stage::Acceptance));
    assert!(
        v["reasons"][0]
            .as_str()
            .is_some_and(|r| r.contains("is not listed")),
        "{v}"
    );
    assert_eq!(v["accepted"], false);
    // rule 9
    let (st, sg, v) = stage(le, &pinned, Some(&all));
    assert_eq!((st, sg), (Status::Certified, Stage::Certified));
    assert_eq!(v["reasons"], serde_json::json!([]));
    // rule 5 before rules 6 and 7: a pinned list where LS-D has no proof
    let text = std::str::from_utf8(fx.get("statements.json")).expect("text");
    let unproved = text.replacen(
        "\"proved_by\": \"OscInt.API.latticeSchrodingerDispersive\"",
        "\"proved_by\": null",
        1,
    );
    assert_ne!(unproved, text);
    let list =
        load_statements_expecting(unproved.as_bytes(), Some(&sha256_hex(unproved.as_bytes()))).expect("list");
    let (st, sg, _) = stage(le, &list, None);
    assert_eq!((st, sg), (Status::Unresolved, Stage::Proof));
    let unpinned_unproved = load_statements_expecting(unproved.as_bytes(), None).expect("list");
    let (st, sg, _) = stage(le, &unpinned_unproved, None);
    assert_eq!((st, sg), (Status::Unresolved, Stage::Proof));
    // a theorem-free kind: rule 7 does not apply; accepted is null even with a manifest
    let (st, sg, v) = stage(fx.get("c-bj-0.3.json"), &pinned, Some(&hope));
    assert_eq!((st, sg), (Status::Certified, Stage::Certified));
    assert!(v["accepted"].is_null());
    assert_eq!(v["acceptance_pinned"], true);
    // the rules of 0.3 refuse a format other than 0.3 (rule 1), should one
    // ever reach them: no reinterpretation between formats
    for legacy in ["c-le-0.2.json", "c-le-0.1.json", "c-le-0.4.json"] {
        let (st, sg, v) = stage(fx.get(legacy), &pinned, Some(&all));
        assert_eq!((st, sg), (Status::Rejected, Stage::Structure), "{legacy}");
        assert!(v["accepted"].is_null());
    }
}

/// Section 4: an internal failure gives UNRESOLVED with `accepted` null, in
/// the verdict format already chosen. A budget the computation exhausts is
/// rule 2 (contract 0.2, section 4) and keeps `accepted` (see the README:
/// the page's "internal failure" is read as the checker's own failure).
#[test]
fn an_internal_failure_gives_accepted_null_in_format_0_3() {
    let fx = fixtures();
    let sha = fx.sha256("statements.json");
    let list = load_statements_expecting(fx.get("statements.json"), Some(&sha)).expect("pinned");
    let all = read_acceptance(fx.get("m-all.json"), &fx.sha256("m-all.json"), &list).expect("m-all");
    let le = fx.get("c-le-0.3.json");
    let rules = Rules::V03 {
        acceptance: Some(&all),
    };
    // a panic during validation, caught as the last resort
    forced::panic_in_validation(true);
    let (st, v) = check_guarded_with(le, &list, rules, &SHIPPED);
    assert_eq!(st, Status::Unresolved);
    assert_eq!(v["format"], "oscint-verdict/0.3");
    assert!(v["kind"].is_null());
    assert!(v["accepted"].is_null());
    assert_eq!(v["acceptance_pinned"], true);
    assert_eq!(v["acceptance_sha256"], fx.sha256("m-all.json").as_str());
    // a fault inside the computation
    for failure in [forced::Failure::Internal, forced::Failure::Panic] {
        forced::set(Some(failure));
        let (st, v, stage) = check_staged_with(le, &list, rules, &SHIPPED);
        assert_eq!((st, stage), (Status::Unresolved, Stage::Internal), "{failure:?}");
        assert_eq!(v["format"], "oscint-verdict/0.3");
        assert!(v["accepted"].is_null(), "{failure:?}");
    }
    // the budget: rule 2
    forced::set(Some(forced::Failure::Budget));
    let (st, v, stage) = check_staged_with(le, &list, rules, &SHIPPED);
    assert_eq!((st, stage), (Status::Unresolved, Stage::Range));
    assert_eq!(v["accepted"], true);
    forced::set(None);
}

/// Section 6, on every certificate fixture: a certificate that does not
/// parse to format 0.3 gets, through the dispatching API, exactly the
/// verdict of the rules of contract 0.2; one that does gets a 0.3 verdict.
#[test]
fn the_dispatch_leaves_legacy_verdicts_unchanged() {
    let fx = fixtures();
    for pinned in [true, false] {
        let sha = fx.sha256("statements.json");
        let expect = pinned.then_some(sha.as_str());
        let registry = PinnedRegistry::from_bytes(fx.get("statements.json"), expect).expect("registry");
        let list = load_statements_expecting(fx.get("statements.json"), expect).expect("list");
        for name in fx.names().filter(|n| n.starts_with("c-")) {
            let raw = fx.get(name);
            if raw.len() > crate::MAX_CERTIFICATE_BYTES {
                continue;
            }
            let r = verify_bytes(raw, &registry).expect("a verdict");
            let v03 = crate::check::parses_to_format_03(raw);
            if v03 {
                assert_eq!(r.verdict()["format"], "oscint-verdict/0.3", "{name}");
            } else {
                let (st, v) = check_guarded(raw, &list);
                assert_eq!((r.status(), r.verdict()), (st, &v), "{name}");
                assert_eq!(v["format"], "oscint-verdict/0.2", "{name}");
            }
        }
    }
}

/// Section 5: `make` writes format 0.3 on request, checks it by rules 1 to
/// 5 only, and the checker certifies it with the pins (and, for hop-entry,
/// only on the test-only path).
#[test]
fn make_with_contract_0_3_and_the_activation_path() {
    let fx = fixtures();
    let registry = PinnedRegistry::from_bytes(fx.get("statements.json"), Some(&fx.sha256("statements.json")))
        .expect("registry");
    let acceptance =
        crate::PinnedAcceptance::from_bytes(fx.get("m-all.json"), &fx.sha256("m-all.json"), &registry)
            .expect("acceptance");
    let options = VerifyOptions {
        acceptance: Some(&acceptance),
        require_format_03: true,
    };
    let inputs = r#"{"d": 1, "hops": [{"z": [1], "re": "1/2", "im": "0"}, {"z": [-1], "re": "1/2", "im": "0"}],
        "t": "1/2", "degree": 12, "source": [0], "target": [1], "domain": {"type": "infinite"}, "digits": 20}"#;
    let cert = crate::make_with_contract("hop-entry", inputs, &registry, 96, "0.3").expect("made");
    assert_eq!(cert["format"], "oscint-certificate/0.3");
    let text = cert.to_string();
    let shipped = verify_bytes_with(text.as_bytes(), &registry, &options).expect("a verdict");
    assert_eq!(shipped.status(), Status::Unresolved);
    assert_eq!(shipped.reasons(), [HOP_ENTRY_NOT_ACTIVATED]);
    let activated = verify_bytes_activation_test(text.as_bytes(), &registry, &options).expect("a verdict");
    assert_eq!(
        activated.status(),
        Status::Certified,
        "{}",
        activated.verdict_text()
    );
    // the certificate of format 0.2 from the same inputs differs in format only
    let cert02 = crate::make_with_contract("hop-entry", inputs, &registry, 96, "0.2").expect("made");
    let mut same = cert.clone();
    same["format"] = "oscint-certificate/0.2".into();
    assert_eq!(same, cert02);
    assert_eq!(
        cert02,
        crate::make("hop-entry", inputs, &registry, 96).expect("made")
    );
}
