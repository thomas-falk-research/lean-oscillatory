// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! Contract 0.3, revision 1, from outside the crate: every `both` row of
//! the fixture matrix through the public API and through the built binary,
//! which must agree (the same verdict, byte for byte, or the same transport
//! error); the shipped build on the rows with `act` `on`; and the cases of
//! section 9 that are not rows (API only, `make`, the command-line
//! grammar), the order of the trust inputs of section 2, and a SYNTHETIC
//! manifest made from the repository's statement list. The rows with `act`
//! `on` run through the test-only activation path in
//! `src/tests/contract_v03.rs`, which this crate cannot reach.

use oscint_cert as the_crate;

#[path = "support/matrix_v03.rs"]
mod matrix;

use matrix::{check_error, check_verdict, fixtures, rows, run_api, ApiOutcome, Fixtures, Row};
use oscint_cert::sha256::sha256_hex;
use oscint_cert::{
    make_with_contract, verify_bytes_with, AcceptanceError, PinnedAcceptance, PinnedRegistry, Status,
    TransportError, VerifyOptions,
};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const BIN: &str = env!("CARGO_BIN_EXE_oscint-cert");

/// Runs the binary; returns (exit code, stdout, stderr).
fn run(args: &[&str], stdin: Option<&[u8]>) -> (i32, String, String) {
    let mut child = Command::new(BIN)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn");
    let input = child.stdin.take().expect("stdin");
    if let Some(bytes) = stdin {
        let mut input = input;
        match input.write_all(bytes) {
            Ok(()) => {}
            // a command that fails before it reads standard input closes the pipe
            Err(e) if e.kind() == std::io::ErrorKind::BrokenPipe => {}
            Err(e) => panic!("write: {e}"),
        }
    } else {
        drop(input);
    }
    let out = child.wait_with_output().expect("wait");
    (
        out.status.code().expect("exit code"),
        String::from_utf8(out.stdout).expect("utf-8"),
        String::from_utf8(out.stderr).expect("utf-8"),
    )
}

/// Every fixture, its SHA-256 checked or derived (`DERIVED.txt`), written to
/// a temporary directory: the binary reads exactly the bytes the API checks.
struct Files {
    fx: Fixtures,
    dir: PathBuf,
}

impl Files {
    fn new(sub: &str) -> Files {
        let fx = fixtures();
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(sub);
        std::fs::create_dir_all(&dir).expect("temporary directory");
        for name in fx.names() {
            std::fs::write(dir.join(name), fx.get(name)).expect("write a fixture");
        }
        Files { fx, dir }
    }

    fn path(&self, name: &str) -> String {
        self.dir.join(name).to_str().expect("path").to_string()
    }
}

/// The command line of a row (section 2): the certificate, the list and
/// its pin, the manifest and its pin (each when given), the requirement.
fn row_args(row: &Row, files: &Files) -> Vec<String> {
    let fx = &files.fx;
    let mut args = vec![
        "check".to_string(),
        files.path(&row.cert),
        "--statements".into(),
        files.path(&row.list),
    ];
    if let Some(pin) = matrix::statements_pin(row, fx) {
        args.extend(["--expect-statements-sha256".into(), pin]);
    }
    if row.acc != "none" {
        args.extend(["--acceptance".into(), files.path(&row.acc)]);
    }
    if let Some(pin) = matrix::acceptance_pin(row, fx) {
        args.extend(["--expect-acceptance-sha256".into(), pin]);
    }
    if row.reqfmt != "none" {
        args.extend(["--require-format".into(), row.reqfmt.clone()]);
    }
    args
}

fn run_row(row: &Row, files: &Files) -> (i32, String, String) {
    let args = row_args(row, files);
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    run(&args, None)
}

/// One `both` row through the public API and the binary: each against the
/// row, and the two against each other. Returns the table's two columns.
fn both_row(row: &Row, files: &Files) -> Result<(String, String), String> {
    let fx = &files.fx;
    let (code, out, err) = run_row(row, files);
    match run_api(row, fx, verify_bytes_with) {
        ApiOutcome::Verdict(r) => {
            check_verdict(row, fx, i32::from(r.exit_code()), r.verdict())
                .map_err(|e| format!("{} api: {e}", row.id))?;
            let v: serde_json::Value =
                serde_json::from_str(&out).map_err(|e| format!("{} cli: no verdict ({e}): {err}", row.id))?;
            check_verdict(row, fx, code, &v).map_err(|e| format!("{} cli: {e}", row.id))?;
            if out != format!("{}\n", r.verdict_text()) {
                return Err(format!(
                    "{}: the command line and the API give different verdicts",
                    row.id
                ));
            }
            let summary = format!("exit {code} {}", v["status"].as_str().unwrap_or_default());
            Ok((summary.clone(), summary))
        }
        ApiOutcome::Transport(e) => {
            if row.exit != 3 {
                return Err(format!(
                    "{} api: a transport error ({e}), expected a verdict",
                    row.id
                ));
            }
            check_error(row, &e).map_err(|m| format!("api: {m}"))?;
            if code != 3 || !out.is_empty() || err.trim().is_empty() {
                return Err(format!(
                    "{} cli: exit {code}, stdout {out:?}, stderr {err:?}",
                    row.id
                ));
            }
            if !err.contains(&e.to_string()) {
                return Err(format!("{}: the command line says {err:?}, the API {e}", row.id));
            }
            Ok((
                format!("exit 3 {}", matrix::variant(&e)),
                "exit 3 (stderr: same error)".into(),
            ))
        }
    }
}

/// Contract 0.3, section 9: every `both` row through the public API and the
/// command line, which agree on every row.
#[test]
fn every_both_row_through_the_public_api_and_the_binary() {
    let files = Files::new("contract-v03-rows");
    let rows = rows();
    let mut failures = Vec::new();
    let mut count = 0;
    println!("id\texpected\tapi\tcli");
    for row in rows.iter().filter(|r| r.iface == "both") {
        count += 1;
        let expected = format!("exit {} {} {}", row.exit, row.status, row.vformat);
        match both_row(row, &files) {
            Ok((api, cli)) => println!("{}\t{expected}\t{api}\t{cli}", row.id),
            Err(e) => {
                println!("{}\t{expected}\tFAILED {e}", row.id);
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
    assert_eq!(count, 126, "126 rows with iface both");
}

/// Section 8: the rows with `act` `on` are not run with activation here;
/// the shipped build (public API and command line) answers them as the
/// matrix says, except that no `hop-entry` certificate of format 0.3 is
/// CERTIFIED: those are UNRESOLVED by the activation gate (rule 8).
#[test]
fn the_shipped_build_on_the_rows_with_activation_on() {
    let files = Files::new("contract-v03-shipped");
    let fx = &files.fx;
    for row in rows().iter().filter(|r| r.act == "on") {
        let ApiOutcome::Verdict(r) = run_api(row, fx, verify_bytes_with) else {
            panic!("{}: a verdict", row.id);
        };
        let (code, out, _) = run_row(row, &files);
        assert_eq!(out, format!("{}\n", r.verdict_text()), "{}", row.id);
        assert_eq!(i32::from(r.exit_code()), code, "{}", row.id);
        let v = r.verdict();
        assert!(
            !v["checker"].as_str().unwrap_or_default().contains("activation"),
            "{}",
            row.id
        );
        if row.status == "CERTIFIED" && row.vformat == "0.3" {
            assert_eq!(r.status(), Status::Unresolved, "{}", row.id);
            assert!(
                r.reasons()[0].contains("activation gate"),
                "{}: {:?}",
                row.id,
                r.reasons()
            );
        } else {
            assert_eq!(v["status"], row.status.as_str(), "{}", row.id);
        }
    }
}

/// Section 8: the shipped build answers UNRESOLVED (the gate) on row N18's
/// inputs, through the command line and the public API.
#[test]
fn row_n18_is_unresolved_by_the_gate_in_the_shipped_build() {
    let files = Files::new("contract-v03-n18");
    let row = rows().into_iter().find(|r| r.id == "N18").expect("N18");
    let (code, out, _) = run_row(&row, &files);
    assert_eq!(code, 2);
    let v: serde_json::Value = serde_json::from_str(&out).expect("a verdict");
    assert_eq!(v["status"], "UNRESOLVED");
    assert_eq!(v["accepted"], true);
    let reasons = v["reasons"].as_array().expect("reasons");
    assert_eq!(reasons.len(), 1);
    assert!(reasons[0]
        .as_str()
        .is_some_and(|r| r.contains("not activated") && r.contains("rule 8")));
    let ApiOutcome::Verdict(r) = run_api(&row, &files.fx, verify_bytes_with) else {
        panic!("a verdict");
    };
    assert_eq!(r.status(), Status::Unresolved);
    assert_eq!(r.verdict(), &v);
}

fn registry(fx: &Fixtures, name: &str, pinned: bool) -> PinnedRegistry {
    let sha = fx.sha256(name);
    PinnedRegistry::from_bytes(fx.get(name), pinned.then_some(sha.as_str())).expect("a registry")
}

fn acceptance(fx: &Fixtures, name: &str, registry: &PinnedRegistry) -> PinnedAcceptance {
    PinnedAcceptance::from_bytes(fx.get(name), &fx.sha256(name), registry).expect("an acceptance")
}

/// Section 9, API only: an acceptance used with another registry, or with
/// an unpinned one of the same bytes, is refused (no verdict), and
/// `PinnedAcceptance::from_bytes` refuses an unpinned registry.
#[test]
fn an_acceptance_is_refused_with_another_or_an_unpinned_registry() {
    let fx = fixtures();
    let pinned = registry(&fx, "statements.json", true);
    let accepted = acceptance(&fx, "m-all.json", &pinned);
    assert_eq!(accepted.registry_sha256(), pinned.sha256());
    assert_eq!(accepted.sha256(), fx.sha256("m-all.json"));
    assert_eq!(accepted.subject_commit(), fx.subject("m-all.json"));
    let other = registry(&fx, "statements-B.json", true);
    let unpinned = registry(&fx, "statements.json", false);
    assert_eq!(unpinned.sha256(), pinned.sha256());
    let cert = fx.get("c-le-0.3.json");
    for require_format_03 in [false, true] {
        let options = VerifyOptions {
            acceptance: Some(&accepted),
            require_format_03,
        };
        let e = verify_bytes_with(cert, &other, &options).expect_err("another registry");
        assert!(
            matches!(
                e,
                TransportError::Acceptance(AcceptanceError::RegistryMismatch { .. })
            ),
            "{e}"
        );
        let e = verify_bytes_with(cert, &unpinned, &options).expect_err("an unpinned registry");
        assert!(
            matches!(e, TransportError::Acceptance(AcceptanceError::RegistryNotPinned)),
            "{e}"
        );
        // the reader refuses before it reads: a reader that fails is not read
        let e = oscint_cert::verify_reader_with(Failing, &other, &options).expect_err("refused");
        assert!(
            matches!(
                e,
                TransportError::Acceptance(AcceptanceError::RegistryMismatch { .. })
            ),
            "{e}"
        );
        // with the right registry: a verdict
        let r = verify_bytes_with(cert, &pinned, &options).expect("a verdict");
        assert_eq!(r.status(), Status::Certified);
    }
    let e = PinnedAcceptance::from_bytes(fx.get("m-all.json"), &fx.sha256("m-all.json"), &unpinned)
        .expect_err("an unpinned registry");
    assert!(
        matches!(e, TransportError::Acceptance(AcceptanceError::RegistryNotPinned)),
        "{e}"
    );
    // statements-B.json is not the list m-all.json is for: step 7
    let e = PinnedAcceptance::from_bytes(fx.get("m-all.json"), &fx.sha256("m-all.json"), &other)
        .expect_err("another list");
    assert!(
        matches!(e, TransportError::Acceptance(AcceptanceError::Registry { .. })),
        "{e}"
    );
}

/// A reader that always fails.
struct Failing;

impl std::io::Read for Failing {
    fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
        Err(std::io::Error::other("must not be read"))
    }
}

/// Section 9, `make`: each spelling of `--contract`, through the command
/// line and the API.
#[test]
fn make_takes_exactly_contract_0_2_or_0_3() {
    let files = Files::new("contract-v03-make");
    let fx = &files.fx;
    let list = files.path("statements.json");
    let inputs = r#"{"d": 1, "t": "2"}"#;
    let base = [
        "make",
        "lattice-envelope",
        "--inputs",
        inputs,
        "--statements",
        list.as_str(),
    ];
    let (code, plain, err) = run(&base, None);
    assert_eq!(code, 0, "{err}");
    assert!(err.is_empty(), "{err}");
    let plain: serde_json::Value = serde_json::from_str(&plain).expect("a certificate");
    assert_eq!(plain["format"], "oscint-certificate/0.2");
    for (value, format) in [
        ("0.2", "oscint-certificate/0.2"),
        ("0.3", "oscint-certificate/0.3"),
    ] {
        for args in [
            [&base[..], &["--contract", value]].concat(),
            [&base[..], &[format!("--contract={value}").as_str()]].concat(),
        ] {
            let (code, out, err) = run(&args, None);
            assert_eq!(code, 0, "{args:?}: {err}");
            assert!(err.is_empty(), "{err}");
            let cert: serde_json::Value = serde_json::from_str(&out).expect("a certificate");
            assert_eq!(cert["format"], format);
            let mut same = cert.clone();
            same["format"] = plain["format"].clone();
            assert_eq!(same, plain, "only the format differs");
        }
    }
    let refused = ["0.1", "0.4", "0.30", " 0.3", "oscint-certificate/0.3", ""];
    for value in refused {
        let args = [&base[..], &["--contract", value]].concat();
        let (code, out, err) = run(&args, None);
        assert_eq!((code, out.as_str()), (3, ""), "{value:?}");
        assert!(!err.is_empty());
        let inline = format!("--contract={value}");
        let args = [&base[..], &[inline.as_str()]].concat();
        let (code, out, _) = run(&args, None);
        assert_eq!((code, out.as_str()), (3, ""), "={value:?}");
    }
    for twice in [
        [&base[..], &["--contract", "0.3", "--contract", "0.3"]].concat(),
        [&base[..], &["--contract", "0.2", "--contract=0.3"]].concat(),
    ] {
        let (code, out, _) = run(&twice, None);
        assert_eq!((code, out.as_str()), (3, ""), "{twice:?}");
    }
    // the API
    let reg = registry(fx, "statements.json", false);
    for (value, format) in [
        ("0.2", "oscint-certificate/0.2"),
        ("0.3", "oscint-certificate/0.3"),
    ] {
        let cert = make_with_contract("lattice-envelope", inputs, &reg, 96, value).expect("made");
        assert_eq!(cert["format"], format);
    }
    assert_eq!(
        make_with_contract("lattice-envelope", inputs, &reg, 96, "0.2").expect("made"),
        oscint_cert::make("lattice-envelope", inputs, &reg, 96).expect("made")
    );
    for value in refused {
        let e = make_with_contract("lattice-envelope", inputs, &reg, 96, value).expect_err(value);
        assert!(e.contains("0.2") && e.contains("0.3"), "{e}");
    }
}

/// Section 5: a certificate written with `--contract 0.3` is CERTIFIED by
/// `check` only with a pinned list and, for a kind that cites a theorem, a
/// pinned manifest that lists its statement; `hop-entry` stays UNRESOLVED
/// in this build (rule 8).
#[test]
fn certificates_made_in_format_0_3_through_the_binary() {
    let files = Files::new("contract-v03-made");
    let fx = &files.fx;
    let list = files.path("statements.json");
    let list_sha = fx.sha256("statements.json");
    let m_all = files.path("m-all.json");
    let m_all_sha = fx.sha256("m-all.json");
    let kinds = [
        ("bessel-j", r#"{"n": 1, "x": "3"}"#, 0),
        ("lattice-population", r#"{"n": 1, "t": "3/2"}"#, 0),
        ("lattice-envelope", r#"{"d": 2, "t": "25"}"#, 0),
        (
            "vdc-hypothesis",
            r#"{"phase": [{"amp": "1", "freq": 1, "fn": "cos"}], "order": 2, "a": "-1/2", "b": "1/2", "mu": "4/5", "t": "100"}"#,
            0,
        ),
        (
            "hop-entry",
            r#"{"d": 1, "hops": [{"z": [1], "re": "1/2", "im": "0"}, {"z": [-1], "re": "1/2", "im": "0"}], "t": "1/2", "degree": 12, "source": [0], "target": [1], "domain": {"type": "infinite"}, "digits": 20}"#,
            2,
        ),
    ];
    for (kind, inputs, want) in kinds {
        let (code, cert, err) = run(
            &[
                "make",
                kind,
                "--inputs",
                inputs,
                "--statements",
                &list,
                "--contract",
                "0.3",
            ],
            None,
        );
        assert_eq!(code, 0, "{kind}: {err}");
        assert_eq!(kind == "hop-entry", !err.is_empty(), "{kind}: {err}");
        let path = files.dir.join(format!("made-{kind}.json"));
        std::fs::write(&path, &cert).expect("write");
        let path = path.to_str().expect("path");
        let pins = [
            "--expect-statements-sha256",
            &list_sha,
            "--acceptance",
            &m_all,
            "--expect-acceptance-sha256",
            &m_all_sha,
        ];
        let (code, out, _) = run(
            &[&["check", path, "--statements", &list][..], &pins[..]].concat(),
            None,
        );
        assert_eq!(code, want, "{kind}: {out}");
        let v: serde_json::Value = serde_json::from_str(&out).expect("a verdict");
        assert_eq!(v["format"], "oscint-verdict/0.3");
        // without the pins: UNRESOLVED (rule 6)
        let (code, out, _) = run(&["check", path, "--statements", &list], None);
        assert_eq!(code, 2, "{kind}: {out}");
        // as format 0.2 the same inputs give the legacy verdict
        let (_, cert02, _) = run(&["make", kind, "--inputs", inputs, "--statements", &list], None);
        let (code, out, _) = run(&["check", "-", "--statements", &list], Some(cert02.as_bytes()));
        assert_eq!(code, want, "{kind}: {out}");
        let v: serde_json::Value = serde_json::from_str(&out).expect("a verdict");
        assert_eq!(v["format"], "oscint-verdict/0.2");
    }
}

/// Section 7 and section 9 ("Command line"): `check --contract 0.3`, an
/// abbreviated option, a repeated `--acceptance`, a missing value: exit 3;
/// `--acceptance=FILE` and `--acceptance FILE` give row N03's answer; an
/// empty value counts as given; `-` is standard input only for the
/// certificate.
#[test]
fn the_command_line_grammar() {
    let files = Files::new("contract-v03-grammar");
    let fx = &files.fx;
    let cert = files.path("c-le-0.3.json");
    let list = files.path("statements.json");
    let list_sha = fx.sha256("statements.json");
    let m_all = files.path("m-all.json");
    let m_all_sha = fx.sha256("m-all.json");
    let n03 = rows().into_iter().find(|r| r.id == "N03").expect("N03");
    let (code, expected, _) = run_row(&n03, &files);
    assert_eq!(code, 0);
    let forms: Vec<Vec<String>> = vec![
        vec![
            "check".into(),
            cert.clone(),
            "--statements".into(),
            list.clone(),
            "--expect-statements-sha256".into(),
            list_sha.clone(),
            "--acceptance".into(),
            m_all.clone(),
            "--expect-acceptance-sha256".into(),
            m_all_sha.clone(),
        ],
        vec![
            "check".into(),
            cert.clone(),
            format!("--statements={list}"),
            format!("--expect-statements-sha256={list_sha}"),
            format!("--acceptance={m_all}"),
            format!("--expect-acceptance-sha256={m_all_sha}"),
        ],
        // options first, mixed forms, the requirement given too
        vec![
            "check".into(),
            format!("--acceptance={m_all}"),
            "--expect-acceptance-sha256".into(),
            m_all_sha.clone(),
            "--require-format=0.3".into(),
            "--statements".into(),
            list.clone(),
            format!("--expect-statements-sha256={list_sha}"),
            cert.clone(),
        ],
    ];
    for args in &forms {
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        let (code, out, _) = run(&args, None);
        assert_eq!((code, &out), (0, &expected), "{args:?}");
    }
    // the certificate from standard input
    let (code, out, _) = run(
        &[
            "check",
            "-",
            "--statements",
            &list,
            "--expect-statements-sha256",
            &list_sha,
            "--acceptance",
            &m_all,
            "--expect-acceptance-sha256",
            &m_all_sha,
        ],
        Some(fx.get("c-le-0.3.json")),
    );
    assert_eq!((code, &out), (0, &expected));
    let pins = |extra: &[&str]| -> Vec<String> {
        let mut v: Vec<String> = [
            "check",
            cert.as_str(),
            "--statements",
            list.as_str(),
            "--expect-statements-sha256",
            list_sha.as_str(),
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        v.extend(extra.iter().map(|s| s.to_string()));
        v
    };
    let usage: Vec<Vec<String>> = vec![
        pins(&["--contract", "0.3"]),
        pins(&["--contract=0.3"]),
        pins(&["--accept", &m_all, "--expect-acceptance-sha256", &m_all_sha]),
        pins(&["--acceptance", &m_all, "--expect-acceptance", &m_all_sha]),
        pins(&[
            "--acceptance",
            &m_all,
            "--expect-acceptance-sha256",
            &m_all_sha,
            "--acceptance",
            &m_all,
        ]),
        pins(&[
            &format!("--acceptance={m_all}"),
            "--expect-acceptance-sha256",
            &m_all_sha,
            "--acceptance",
            &m_all,
        ]),
        pins(&["--require", "0.3"]),
        pins(&["--require-format", "0.3", "--require-format", "0.3"]),
        pins(&["--require-format", "0.2"]),
        pins(&["--require-format", ""]),
        pins(&["--require-format=0.30"]),
        pins(&["--require-format"]),
        pins(&["--acceptance"]),
        pins(&["--statements", &list]),
        pins(&["--expect-statements-sha256", &list_sha]),
        pins(&["--"]),
        pins(&["--=x"]),
    ];
    for args in &usage {
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        let (code, out, err) = run(&args, Some(fx.get("c-le-0.3.json")));
        assert_eq!((code, out.as_str()), (3, ""), "{args:?}");
        assert!(err.contains("usage"), "{args:?}: {err}");
    }
    // an empty value counts as given: a file that cannot be read
    for extra in [
        vec![
            "--acceptance",
            "",
            "--expect-acceptance-sha256",
            m_all_sha.as_str(),
        ],
        vec!["--acceptance=", "--expect-acceptance-sha256", m_all_sha.as_str()],
    ] {
        let args = pins(&extra);
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        let (code, out, err) = run(&args, None);
        assert_eq!((code, out.as_str()), (3, ""), "{args:?}");
        assert!(err.contains("cannot read the acceptance manifest"), "{err}");
    }
    let args = pins(&["--acceptance", &m_all, "--expect-acceptance-sha256="]);
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let (code, out, err) = run(&args, None);
    assert_eq!((code, out.as_str()), (3, ""));
    assert!(err.contains("exactly 64 hexadecimal digits"), "{err}");
    // `--acceptance -` names a file called `-`, never standard input
    let args = pins(&["--acceptance", "-", "--expect-acceptance-sha256", &m_all_sha]);
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let (code, out, err) = run(&args, Some(fx.get("m-all.json")));
    assert_eq!((code, out.as_str()), (3, ""));
    assert!(err.contains("cannot read the acceptance manifest: -:"), "{err}");
    let dash = files.dir.join("dash");
    std::fs::create_dir_all(&dash).expect("dir");
    std::fs::write(dash.join("-"), fx.get("m-all.json")).expect("write");
    let (code, out, _) = Command::new(BIN)
        .current_dir(&dash)
        .args(&args)
        .output()
        .map(|o| {
            (
                o.status.code().expect("code"),
                String::from_utf8(o.stdout).expect("utf-8"),
                String::from_utf8(o.stderr).expect("utf-8"),
            )
        })
        .expect("run");
    assert_eq!((code, &out), (0, &expected));
    // and `--statements -` a file called `-` (here: none)
    let (code, out, err) = run(
        &["check", &cert, "--statements", "-"],
        Some(fx.get("statements.json")),
    );
    assert_eq!((code, out.as_str()), (3, ""));
    assert!(err.contains("cannot read -"), "{err}");
}

/// Section 2: the trust inputs are checked in their order, before the
/// certificate is read; the first that fails is the error.
#[test]
fn the_trust_inputs_are_checked_in_order() {
    let files = Files::new("contract-v03-order");
    let fx = &files.fx;
    let list = files.path("statements.json");
    let list_sha = fx.sha256("statements.json");
    let unusable = files.path("statements-unusable.json");
    let missing = files.path("no-such-file.json");
    let m_all = files.path("m-all.json");
    let m_all_sha = fx.sha256("m-all.json");
    let bad_manifest = files.path("m-x-extrakey.json");
    let bad_sha = fx.sha256("m-x-extrakey.json");
    let cases: Vec<(Vec<&str>, &str)> = vec![
        // step 1 before step 2
        (
            vec![
                "check",
                &missing,
                "--statements",
                &unusable,
                "--acceptance",
                &m_all,
            ],
            "the statement list",
        ),
        // step 2 before step 3 (the list is not pinned either)
        (
            vec!["check", &missing, "--statements", &list, "--acceptance", &m_all],
            "must be given together",
        ),
        // step 3 before step 4 (the manifest cannot be read either)
        (
            vec![
                "check",
                &missing,
                "--statements",
                &list,
                "--acceptance",
                &missing,
                "--expect-acceptance-sha256",
                &m_all_sha,
            ],
            "needs a pinned statement list",
        ),
        // step 5 before step 6 (the manifest is defective too)
        (
            vec![
                "check",
                &missing,
                "--statements",
                &list,
                "--expect-statements-sha256",
                &list_sha,
                "--acceptance",
                &bad_manifest,
                "--expect-acceptance-sha256",
                &m_all_sha,
            ],
            "not the expected",
        ),
        // step 6 before the certificate is read (it does not exist)
        (
            vec![
                "check",
                &missing,
                "--statements",
                &list,
                "--expect-statements-sha256",
                &list_sha,
                "--acceptance",
                &bad_manifest,
                "--expect-acceptance-sha256",
                &bad_sha,
            ],
            "unexpected member \"x\"",
        ),
        // all trust inputs good: then the certificate is read
        (
            vec![
                "check",
                &missing,
                "--statements",
                &list,
                "--expect-statements-sha256",
                &list_sha,
                "--acceptance",
                &m_all,
                "--expect-acceptance-sha256",
                &m_all_sha,
            ],
            "cannot read",
        ),
    ];
    for (args, says) in cases {
        let (code, out, err) = run(&args, None);
        assert_eq!((code, out.as_str()), (3, ""), "{args:?}");
        assert!(err.contains(says), "{args:?}: {err}");
    }
}

/// The repository's statement list (`stamps/statements.json`), from which
/// the next test makes a SYNTHETIC manifest.
const REPOSITORY_LIST: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../stamps/statements.json");

/// A SYNTHETIC manifest made by this test from the repository's statement
/// list: one entry per statement a kind cites, with that row's label, name,
/// commitment and `proved_by`, and evidence fields that are placeholders.
/// It is a test input, never an acceptance record.
fn synthetic_manifest(raw: &[u8], labels: &[&str]) -> Vec<u8> {
    let list: serde_json::Value = serde_json::from_slice(raw).expect("the list");
    let rows = list["statements"].as_array().expect("statements");
    let entries: Vec<serde_json::Value> = labels
        .iter()
        .map(|label| {
            let row = rows
                .iter()
                .find(|r| r["label"] == *label)
                .expect("a cited statement");
            serde_json::json!({
                "label": row["label"],
                "name": row["name"],
                "commitment": row["commitment"],
                "proved_by": row["proved_by"],
                "record_sha256": "a".repeat(64),
                "log_sha256": "b".repeat(64),
                "replay_commit": "5".repeat(40),
                "record_path": "docs/replay/SYNTHETIC-generated-by-a-test.txt",
                "reviews": [{
                    "path": "review/SYNTHETIC-generated-by-a-test.md",
                    "sha256": "c".repeat(64),
                    "stamp": "stamps/SYNTHETIC-generated-by-a-test",
                }],
            })
        })
        .collect();
    serde_json::to_vec_pretty(&serde_json::json!({
        "format": "oscint-acceptance/1",
        "subject_commit": "5".repeat(40),
        "registry_sha256": sha256_hex(raw),
        "entries": entries,
    }))
    .expect("JSON")
}

/// The brief's requirement of a SYNTHETIC manifest generated from the
/// statement list under test (the repository's `stamps/statements.json`):
/// the certificates of format 0.3 certified against it with that list
/// pinned, and refused against another list.
#[test]
fn a_synthetic_manifest_from_the_repository_list() {
    let fx = fixtures();
    let raw = std::fs::read(REPOSITORY_LIST).expect("stamps/statements.json");
    let sha = sha256_hex(&raw);
    let manifest = synthetic_manifest(&raw, &["HOP-E", "LS-D", "LS-K", "S1.k"]);
    assert!(String::from_utf8_lossy(&manifest).contains("SYNTHETIC"));
    let reg = PinnedRegistry::from_bytes(&raw, Some(&sha)).expect("the repository's list");
    let acc = PinnedAcceptance::from_bytes(&manifest, &sha256_hex(&manifest), &reg).expect("the manifest");
    let options = VerifyOptions {
        acceptance: Some(&acc),
        require_format_03: false,
    };
    for (cert, status) in [
        ("c-le-0.3.json", Status::Certified),
        ("c-lp-0.3.json", Status::Certified),
        ("c-vdc-0.3.json", Status::Certified),
        ("c-bj-0.3.json", Status::Certified),
        ("c-he-0.3.json", Status::Unresolved),
    ] {
        let r = verify_bytes_with(fx.get(cert), &reg, &options).expect("a verdict");
        assert_eq!(r.status(), status, "{cert}: {}", r.verdict_text());
        assert_eq!(r.verdict()["acceptance_sha256"], sha256_hex(&manifest).as_str());
    }
    // the same manifest against the fixtures' other list: step 7 or a mismatch
    let b = registry(&fx, "statements-B.json", true);
    let e = PinnedAcceptance::from_bytes(&manifest, &sha256_hex(&manifest), &b).expect_err("another list");
    assert!(
        matches!(e, TransportError::Acceptance(AcceptanceError::Registry { .. })),
        "{e}"
    );
}
