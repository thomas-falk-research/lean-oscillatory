// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! The fixture matrix of certificate contract 0.3, revision 1
//! (`docs/contract/certificate-v0.3-fixtures.tsv`) and its SYNTHETIC
//! fixtures (`docs/contract/fixtures-v0.3`), shared by two test modules:
//! `src/tests/contract_v03.rs` (every row through the API; the rows with
//! `act` `on` through the crate's test-only activation path) and
//! `tests/contract_v03.rs` (every `both` row through the public API and the
//! built binary). Each includes this file with `#[path]` and names the
//! crate `the_crate`. The fixtures are test inputs, never acceptance
//! records.

// each includer uses a part of this module
#![allow(dead_code)]

use super::the_crate::sha256::sha256_hex;
use super::the_crate::{
    AcceptanceError, CheckResult, PinnedAcceptance, PinnedRegistry, StatementsError, TransportError,
    VerifyOptions,
};
use serde_json::Value;
use std::collections::BTreeMap;

/// The contract's directory, reached from the crate through `CARGO_MANIFEST_DIR`.
pub const CONTRACT_DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../docs/contract");
/// The fixtures.
pub const FIXTURES_DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../docs/contract/fixtures-v0.3");

/// The matrix's columns (contract 0.3, section 9).
pub const HEADER: [&str; 16] = [
    "id", "iface", "cert", "list", "spin", "acc", "apin", "reqfmt", "act", "exit", "status", "vformat",
    "accepted", "apinned", "subject", "asha",
];

/// The keys of a 0.2 verdict (contract 0.2, section 6; rev 3, section 5).
pub const KEYS_02: [&str; 13] = [
    "assumptions",
    "certificate_sha256",
    "checker",
    "format",
    "hypothesis",
    "kind",
    "numeric_rung",
    "reasons",
    "recomputed",
    "statement",
    "statements_pinned",
    "statements_sha256",
    "status",
];

/// The four keys a 0.3 verdict adds (contract 0.3, section 4).
pub const KEYS_03_ADDED: [&str; 4] = [
    "accepted",
    "acceptance_pinned",
    "acceptance_sha256",
    "acceptance_subject",
];

/// One row of the matrix.
#[derive(Debug, Clone)]
pub struct Row {
    pub id: String,
    pub iface: String,
    pub cert: String,
    pub list: String,
    pub spin: String,
    pub acc: String,
    pub apin: String,
    pub reqfmt: String,
    pub act: String,
    pub exit: i32,
    pub status: String,
    pub vformat: String,
    pub accepted: String,
    pub apinned: String,
    pub subject: String,
    pub asha: String,
}

impl Row {
    /// A pair is given exactly when `acc` is not `none` and `apin` is not
    /// `none`; one of the two alone is the option-pair case (section 9).
    pub fn pair(&self) -> bool {
        self.acc != "none" && self.apin != "none"
    }

    pub fn half_pair(&self) -> bool {
        (self.acc != "none") != (self.apin != "none")
    }
}

/// The matrix's rows, in its order. The header must be exactly
/// [`HEADER`], there are 136 rows, and no id is repeated.
pub fn rows() -> Vec<Row> {
    let path = format!("{CONTRACT_DIR}/certificate-v0.3-fixtures.tsv");
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let mut lines = text.lines().filter(|l| !l.starts_with('#') && !l.is_empty());
    let header: Vec<&str> = lines.next().expect("a header").split('\t').collect();
    assert_eq!(header, HEADER, "the matrix's columns");
    let rows: Vec<Row> = lines
        .map(|line| {
            let c: Vec<&str> = line.split('\t').collect();
            assert_eq!(c.len(), HEADER.len(), "{line}");
            let s = |i: usize| c[i].to_string();
            Row {
                id: s(0),
                iface: s(1),
                cert: s(2),
                list: s(3),
                spin: s(4),
                acc: s(5),
                apin: s(6),
                reqfmt: s(7),
                act: s(8),
                exit: c[9].parse().expect("exit code"),
                status: s(10),
                vformat: s(11),
                accepted: s(12),
                apinned: s(13),
                subject: s(14),
                asha: s(15),
            }
        })
        .collect();
    assert_eq!(rows.len(), 136, "the matrix has 136 rows");
    let mut ids: Vec<&str> = rows.iter().map(|r| r.id.as_str()).collect();
    ids.sort_unstable();
    ids.dedup();
    assert_eq!(ids.len(), rows.len(), "row ids are unique");
    for r in &rows {
        assert!(matches!(r.iface.as_str(), "both" | "internal"), "{}", r.id);
        assert!(matches!(r.act.as_str(), "on" | "off"), "{}", r.id);
        // section 8: the rows with act on are internal, and only those
        assert_eq!(r.iface == "internal", r.act == "on", "{}", r.id);
    }
    rows
}

/// The fixtures' bytes, each checked against `SHA256SUMS` before use, and
/// the five files of `DERIVED.txt`, derived here by its rules and checked
/// against its sizes and digests.
pub struct Fixtures {
    bytes: BTreeMap<String, Vec<u8>>,
}

impl Fixtures {
    pub fn get(&self, name: &str) -> &[u8] {
        self.bytes
            .get(name)
            .unwrap_or_else(|| panic!("no fixture {name}"))
    }

    pub fn sha256(&self, name: &str) -> String {
        sha256_hex(self.get(name))
    }

    pub fn names(&self) -> impl Iterator<Item = &String> {
        self.bytes.keys()
    }

    /// The manifest's `subject_commit`, as this test reads it (serde_json).
    pub fn subject(&self, name: &str) -> String {
        let v: Value = serde_json::from_slice(self.get(name)).expect("a manifest");
        v["subject_commit"].as_str().expect("subject_commit").to_string()
    }
}

/// Reads and checks every fixture, and derives the five large ones.
pub fn fixtures() -> Fixtures {
    let read = |name: &str| -> Vec<u8> {
        let path = format!("{FIXTURES_DIR}/{name}");
        std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e}"))
    };
    let mut bytes = BTreeMap::new();
    let sums = String::from_utf8(read("SHA256SUMS")).expect("SHA256SUMS is text");
    for line in sums.lines() {
        let (sha, name) = line.split_once("  ").expect("<sha256>  <name>");
        let content = read(name);
        assert_eq!(sha256_hex(&content), sha, "SHA-256 of fixture {name}");
        bytes.insert(name.to_string(), content);
    }
    assert_eq!(bytes.len(), 84, "SHA256SUMS lists 84 fixtures");
    // DERIVED.txt: name, size, digest, rule
    let derived = String::from_utf8(read("DERIVED.txt")).expect("DERIVED.txt is text");
    let mut seen = Vec::new();
    for line in derived.lines().filter(|l| !l.starts_with('#')) {
        let c: Vec<&str> = line.split('\t').collect();
        assert_eq!(c.len(), 4, "{line}");
        let size: usize = c[1].strip_suffix(" bytes").expect("size").parse().expect("size");
        let sha = c[2].strip_prefix("sha256 ").expect("digest");
        let content = derive(c[0], size, &bytes);
        assert_eq!(content.len(), size, "size of derived fixture {}", c[0]);
        assert_eq!(sha256_hex(&content), sha, "SHA-256 of derived fixture {}", c[0]);
        bytes.insert(c[0].to_string(), content);
        seen.push(c[0]);
    }
    assert_eq!(
        seen,
        [
            "c-1mib.json",
            "c-1mib1.json",
            "m-8mib.json",
            "m-8mib1.json",
            "m-x-entries4097.json"
        ],
        "DERIVED.txt lists the five derived fixtures"
    );
    Fixtures { bytes }
}

/// One derived fixture, by the rule of `DERIVED.txt`.
fn derive(name: &str, size: usize, committed: &BTreeMap<String, Vec<u8>>) -> Vec<u8> {
    let padded = |base: &str| {
        let mut out = committed[base].clone();
        assert!(out.len() <= size);
        out.resize(size, b' ');
        out
    };
    match name {
        "c-1mib.json" | "c-1mib1.json" => padded("c-le-0.3.json"),
        "m-8mib.json" | "m-8mib1.json" => padded("m-all.json"),
        "m-x-entries4097.json" => {
            // m-all.json with its entries replaced by 4097 copies of its
            // HOP-E entry, labelled X-0 to X-4096 (in the order of the
            // labels as strings, which gives the bytes of DERIVED.txt)
            let text = std::str::from_utf8(&committed["m-all.json"]).expect("text");
            let open = "  \"entries\": [\n";
            let close = "\n  ],\n";
            let start = text.find(open).expect("entries") + open.len();
            let end = text.find(close).expect("end of entries");
            let label = text.find("\"label\": \"HOP-E\"").expect("HOP-E");
            let entry_start = text[..label].rfind("    {\n").expect("entry start");
            let entry_end = label + text[label..].find("\n    }").expect("entry end") + "\n    }".len();
            assert!(start <= entry_start && entry_end <= end);
            let entry = &text[entry_start..entry_end];
            let mut labels: Vec<String> = (0..=4096).map(|i| format!("X-{i}")).collect();
            labels.sort();
            let entries: Vec<String> = labels
                .iter()
                .map(|l| entry.replace("\"label\": \"HOP-E\"", &format!("\"label\": \"{l}\"")))
                .collect();
            format!("{}{}{}", &text[..start], entries.join(",\n"), &text[end..]).into_bytes()
        }
        other => panic!("DERIVED.txt names an unknown fixture {other}"),
    }
}

/// The expected digest a row gives for a file whose SHA-256 is `right`
/// (columns `spin` and `apin`; `None` for `absent` and `none`).
pub fn pin(kind: &str, right: &str) -> Option<String> {
    match kind {
        "absent" | "none" => None,
        "right" => Some(right.to_string()),
        "upper" => Some(right.to_ascii_uppercase()),
        // one hexadecimal digit changed: the last
        "wrong" => {
            let (head, last) = right.split_at(63);
            Some(format!("{head}{}", if last == "0" { "1" } else { "0" }))
        }
        "len63" => Some(right[..63].to_string()),
        "len65" => Some(format!("{right}0")),
        "nonhex" => Some("g".repeat(64)),
        "empty" => Some(String::new()),
        other => panic!("unknown pin {other}"),
    }
}

/// The statement list's expected digest of a row.
pub fn statements_pin(row: &Row, fx: &Fixtures) -> Option<String> {
    pin(&row.spin, &fx.sha256(&row.list))
}

/// The manifest's expected digest of a row. A row with `acc` `none` and an
/// `apin` (the option-pair case T02) gives the digest of `m-all.json`: the
/// value does not matter there.
pub fn acceptance_pin(row: &Row, fx: &Fixtures) -> Option<String> {
    let file = if row.acc == "none" {
        "m-all.json"
    } else {
        row.acc.as_str()
    };
    pin(&row.apin, &fx.sha256(file))
}

/// A verification function: the public `verify_bytes_with`, or the crate's
/// test-only activation path.
pub type Verify = fn(&[u8], &PinnedRegistry, &VerifyOptions<'_>) -> Result<CheckResult, TransportError>;

/// What the API gives for a row: a verdict, or a transport error.
pub enum ApiOutcome {
    Verdict(Box<CheckResult>),
    Transport(TransportError),
}

/// Runs a row through the API: the registry from the list's bytes and its
/// pin; the acceptance from the manifest's bytes, its pin and the registry
/// (`PinnedAcceptance::from_bytes`); then `verify` on the certificate's
/// bytes. The API has no way to pass one half of the acceptance pair
/// (`VerifyOptions` takes a `PinnedAcceptance` or nothing), so for the
/// option-pair rows this function returns the error the command line
/// gives, `AcceptanceError::OptionPair`, after step 1 as section 2 orders.
pub fn run_api(row: &Row, fx: &Fixtures, verify: Verify) -> ApiOutcome {
    let registry = match PinnedRegistry::from_bytes(fx.get(&row.list), statements_pin(row, fx).as_deref()) {
        Ok(r) => r,
        Err(e) => return ApiOutcome::Transport(e),
    };
    if row.half_pair() {
        return ApiOutcome::Transport(TransportError::Acceptance(AcceptanceError::OptionPair));
    }
    let acceptance = if row.pair() {
        let expected = acceptance_pin(row, fx).expect("a pin");
        match PinnedAcceptance::from_bytes(fx.get(&row.acc), &expected, &registry) {
            Ok(a) => Some(a),
            Err(e) => return ApiOutcome::Transport(e),
        }
    } else {
        None
    };
    let options = VerifyOptions {
        acceptance: acceptance.as_ref(),
        require_format_03: row.reqfmt == "0.3",
    };
    match verify(fx.get(&row.cert), &registry, &options) {
        Ok(r) => ApiOutcome::Verdict(Box::new(r)),
        Err(e) => ApiOutcome::Transport(e),
    }
}

/// A verdict against a row's expectations: status, exit code, format and
/// keys, the four acceptance columns, and the `checker` of the test-only
/// path (contract 0.3, section 8).
pub fn check_verdict(row: &Row, fx: &Fixtures, exit: i32, v: &Value) -> Result<(), String> {
    if row.status == "NONE" {
        return Err(format!(
            "a verdict (exit {exit}, {}), expected a transport error and no verdict",
            v["status"]
        ));
    }
    let mut wrong = Vec::new();
    let mut expect = |what: &str, ok: bool, got: &dyn std::fmt::Display| {
        if !ok {
            wrong.push(format!("{what}: got {got}"));
        }
    };
    expect("exit", exit == row.exit, &exit);
    expect("status", v["status"] == row.status.as_str(), &v["status"]);
    let format = format!("oscint-verdict/{}", row.vformat);
    expect("vformat", v["format"] == format.as_str(), &v["format"]);
    let keys: Vec<&str> = v
        .as_object()
        .map(|o| o.keys().map(String::as_str).collect())
        .unwrap_or_default();
    let mut want: Vec<&str> = KEYS_02.to_vec();
    if row.vformat == "0.3" {
        want.extend(KEYS_03_ADDED);
    }
    want.sort_unstable();
    expect("keys", keys == want, &format!("{keys:?}"));
    let manifest = (row.acc != "none").then_some(row.acc.as_str());
    let present = |key: &str| v.as_object().is_some_and(|o| o.contains_key(key));
    let column = |key: &str, spec: &str, set: Option<String>| -> bool {
        match spec {
            "absent" => !present(key),
            "null" => present(key) && v[key].is_null(),
            "true" => v[key] == true,
            "false" => v[key] == false,
            "set" => present(key) && set.is_some_and(|s| v[key] == s.as_str()),
            other => panic!("unknown expectation {other}"),
        }
    };
    expect(
        "accepted",
        column("accepted", &row.accepted, None),
        &v.get("accepted").map_or("absent".into(), Value::to_string),
    );
    expect(
        "apinned",
        column("acceptance_pinned", &row.apinned, None),
        &v.get("acceptance_pinned")
            .map_or("absent".into(), Value::to_string),
    );
    expect(
        "subject",
        column(
            "acceptance_subject",
            &row.subject,
            manifest.map(|m| fx.subject(m)),
        ),
        &v.get("acceptance_subject")
            .map_or("absent".into(), Value::to_string),
    );
    expect(
        "asha",
        column("acceptance_sha256", &row.asha, manifest.map(|m| fx.sha256(m))),
        &v.get("acceptance_sha256")
            .map_or("absent".into(), Value::to_string),
    );
    let checker = v["checker"].as_str().unwrap_or_default();
    expect(
        "checker",
        checker.ends_with("+activation-test") == (row.act == "on"),
        &checker,
    );
    expect(
        "statements_sha256",
        v["statements_sha256"] == fx.sha256(&row.list).as_str(),
        &v["statements_sha256"],
    );
    expect(
        "certificate_sha256",
        v["certificate_sha256"] == fx.sha256(&row.cert).as_str(),
        &v["certificate_sha256"],
    );
    if wrong.is_empty() {
        Ok(())
    } else {
        Err(wrong.join("; "))
    }
}

/// The variant of a transport error, as a name. (The wildcards are needed
/// outside the crate, where the enums are `non_exhaustive`.)
#[allow(unreachable_patterns)]
pub fn variant(e: &TransportError) -> &'static str {
    match e {
        TransportError::CertificateTooLarge { .. } => "CertificateTooLarge",
        TransportError::CertificateUnreadable(_) => "CertificateUnreadable",
        TransportError::Statements(s) => match s {
            StatementsError::TooLarge { .. } => "Statements::TooLarge",
            StatementsError::Unreadable(_) => "Statements::Unreadable",
            StatementsError::BadExpectedDigest => "Statements::BadExpectedDigest",
            StatementsError::DigestMismatch { .. } => "Statements::DigestMismatch",
            StatementsError::Unusable(_) => "Statements::Unusable",
            _ => "Statements::?",
        },
        TransportError::Acceptance(a) => match a {
            AcceptanceError::OptionPair => "Acceptance::OptionPair",
            AcceptanceError::RegistryNotPinned => "Acceptance::RegistryNotPinned",
            AcceptanceError::Read(_) => "Acceptance::Read",
            AcceptanceError::TooLarge { .. } => "Acceptance::TooLarge",
            AcceptanceError::Digest(_) => "Acceptance::Digest",
            AcceptanceError::Schema(_) => "Acceptance::Schema",
            AcceptanceError::Registry { .. } => "Acceptance::Registry",
            AcceptanceError::Entry(_) => "Acceptance::Entry",
            AcceptanceError::Format => "Acceptance::Format",
            AcceptanceError::RegistryMismatch { .. } => "Acceptance::RegistryMismatch",
            _ => "Acceptance::?",
        },
        _ => "?",
    }
}

/// The intended reason of every row without a verdict: the transport
/// error's variant and a fragment of its message. These are the mutation
/// controls of section 9, one per defect class of section 3 (the `m-x-*`
/// rows T10 to T50), each failing for its intended reason, and the
/// controls of the other trust inputs.
pub fn intended_error(id: &str) -> (&'static str, &'static str) {
    let digest_form = ("Acceptance::Digest", "exactly 64 hexadecimal digits");
    let unusable = ("Statements::Unusable", "the statement list");
    let record_path = "record_path is not a path under docs/replay";
    match id {
        "L11" | "L12" | "L13" | "L14" | "V22" | "V23" | "V24" | "V25" => {
            ("Acceptance::Format", "not of format oscint-certificate/0.3")
        }
        "L15" | "T01" | "T02" => ("Acceptance::OptionPair", "must be given together"),
        "L16" | "T03" => ("Acceptance::RegistryNotPinned", "needs a pinned statement list"),
        "L17" | "T52" | "T53" => unusable,
        "L18" | "T05" => ("Acceptance::Digest", "not the expected"),
        "T04" => ("Statements::DigestMismatch", "not the expected"),
        "T06" | "T07" | "T08" | "T09" => digest_form,
        "T10" => (
            "Acceptance::Schema",
            "the manifest has the unexpected member \"x\"",
        ),
        "T11" => ("Acceptance::Schema", "the manifest has no member \"entries\""),
        "T12" => ("Acceptance::Schema", "the manifest is an array, not an object"),
        "T13" | "T14" => ("Acceptance::Schema", "duplicate object key \"format\""),
        "T15" => ("Acceptance::Schema", "is a JSON number; a manifest holds only"),
        "T16" => ("Acceptance::Schema", "is a boolean; a manifest holds only"),
        "T17" => ("Acceptance::Schema", "is null; a manifest holds only"),
        "T18" => ("Acceptance::Schema", "lone high surrogate"),
        "T19" => ("Acceptance::Schema", "byte-order mark"),
        "T20" => ("Acceptance::Schema", "not UTF-8"),
        "T21" => ("Acceptance::Schema", "nesting deeper than 32"),
        "T22" => ("Acceptance::Schema", "entries has 0 entries"),
        "T23" => ("Acceptance::Schema", "entries has 4097 entries"),
        "T24" => ("Acceptance::Schema", "reviews has 0 reviews"),
        "T25" => ("Acceptance::Schema", "reviews has 33 reviews"),
        "T26" => ("Acceptance::Schema", "the label \"HOP-E\" is listed twice"),
        "T27" => ("Acceptance::Schema", "is listed twice"),
        "T28" => (
            "Acceptance::Schema",
            "record_sha256 is not 64 lower-case hexadecimal digits",
        ),
        "T29" | "T30" | "T31" | "T32" | "T33" | "T34" | "T35" | "T36" | "T37" | "T38" => {
            ("Acceptance::Schema", record_path)
        }
        "T39" => ("Acceptance::Schema", "stamps/roots is not a stamp"),
        "T40" => (
            "Acceptance::Schema",
            "3 components (a stamp path has exactly two)",
        ),
        "T41" => ("Acceptance::Schema", "stamps/pins.txt is not a stamp"),
        "T42" => ("Acceptance::Schema", "format is \"oscint-acceptance/0\""),
        "T43" => ("Acceptance::Schema", "format is \"oscint-acceptance/2\""),
        "T44" => (
            "Acceptance::Registry",
            "1e5fa2fedecdfe9ff78fcae74e0f13998a1011de92e2a81915ab7c8cc2131478",
        ),
        "T45" => ("Acceptance::Entry", "the commitment of entry \"HOP-E\""),
        "T46" | "T50" => ("Acceptance::Entry", "the commitment of entry \"LS-D\""),
        "T47" => ("Acceptance::Entry", "the name of entry \"HOP-E\""),
        "T48" => ("Acceptance::Entry", "the proved_by of entry \"HOP-E\""),
        "T49" => (
            "Acceptance::Entry",
            "the label \"NOPE-1\" is not in the statement list",
        ),
        "T51" => ("Acceptance::TooLarge", "longer than 8388608 bytes"),
        "V21" => ("CertificateTooLarge", "longer than 1048576 bytes"),
        other => panic!("row {other} has no intended error"),
    }
}

/// The reason within a path defect (rows T29 to T38), beyond
/// [`intended_error`]'s fragment.
pub fn intended_path_reason(id: &str) -> Option<&'static str> {
    Some(match id {
        "T29" => "an empty component", // a leading /
        "T30" => "the component \"..\"",
        "T31" => "the component \".\"",
        "T32" => "an empty component",      // //
        "T33" => "outside [A-Za-z0-9._+-]", // a backslash
        "T34" => "not ASCII",
        "T35" => "outside [A-Za-z0-9._+-]", // a space
        "T36" => "does not start with \"docs/replay\"",
        "T37" => "does not start with \"docs/replay\" followed by at least one component",
        "T38" => "characters (at most 1024)",
        _ => return None,
    })
}

/// A transport error against the row's intended reason.
pub fn check_error(row: &Row, e: &TransportError) -> Result<(), String> {
    let (want, fragment) = intended_error(&row.id);
    let got = variant(e);
    let message = e.to_string();
    if got != want {
        return Err(format!("{}: {got} ({message}), not {want}", row.id));
    }
    if !message.contains(fragment) {
        return Err(format!("{}: {message:?} does not say {fragment:?}", row.id));
    }
    if let Some(reason) = intended_path_reason(&row.id) {
        if !message.contains(reason) {
            return Err(format!("{}: {message:?} does not say {reason:?}", row.id));
        }
    }
    Ok(())
}
