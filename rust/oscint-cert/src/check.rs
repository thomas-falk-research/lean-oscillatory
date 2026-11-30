// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! The checker of certificate contract 0.2, revision 1 (contract 0.1,
//! revision 3, with the amendments of `docs/contract/certificate-v0.2.md`):
//! reads a certificate and a statement list, recomputes everything, and
//! returns a verdict.
//!
//! Nothing in this module is public outside the crate except [`Status`],
//! [`StatementsError`] and the read-only views [`StatementList`] and
//! [`StatementEntry`], which cannot be constructed outside the crate (see
//! the trust boundary in the crate's README).
//!
//! Order of the decision (contract, section 5); the first rule that
//! decides, decides:
//!  1. structure: malformed input, a statement that does not match the
//!     list, wrong assumptions, an input outside the statement's
//!     hypotheses: REJECTED;
//!  2. supported range: an input beyond what the checker supports, or a
//!     computation beyond its budget: UNRESOLVED, and nothing is compared;
//!  3. for `vdc-hypothesis`, the hypothesis: FAIL is REJECTED, UNRESOLVED is
//!     UNRESOLVED;
//!  4. the claimed enclosure against the checker's own, at 256 and then at
//!     512 bits: disjoint is REJECTED, neither contained nor disjoint after
//!     the second pass is UNRESOLVED;
//!  5. a statement without a machine-checked proof in the list: UNRESOLVED;
//!  6. otherwise CERTIFIED.
//!
//! A certificate of format `oscint-certificate/0.3` (contract 0.3, revision
//! 1, an opt-in strict format) is checked by rules 1 to 5 as above and
//! then by rules 6 to 9 of contract 0.3, section 5 (a pinned statement
//! list; for a theorem-bearing kind, a pinned acceptance manifest that
//! lists the statement; for `hop-entry`, an activated build; otherwise
//! CERTIFIED), and gets a verdict of format `oscint-verdict/0.3`
//! ([`Rules::V03`]). Certificates of formats 0.1 and 0.2 are checked
//! exactly as by contract 0.2 revision 2 ([`Rules::V02`]).

use crate::accept::AcceptanceTable;
use crate::bessel::{bessel_j, N_MAX, X_MAX};
use crate::hop::{self, Hop, HopInputs};
use crate::json::{self, J};
use crate::num::{
    cmp_ratio_fl, compare_numerals, fmt_ratio, read_numeral, CalcError, Iv, Numeral, Res,
    MAX_INPUT_NUMERAL_LEN, MAX_NUMERAL_LEN, MAX_RESULT_EXP,
};
use crate::quant::{
    decide_hypothesis, envelope, population, vdc_bound, vdc_bound_exact, HypStatus, PhaseTerm, PIECE_BUDGET,
};
use crate::sha256::sha256_hex;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, ToPrimitive, Zero};
use serde_json::{json, Value};
use std::cmp::Ordering;

pub(crate) const CHECKER: &str = concat!("oscint-cert-rs ", env!("CARGO_PKG_VERSION"));
/// The format `make` writes (contract 0.2, section 6).
pub(crate) const CERT_FORMAT: &str = "oscint-certificate/0.2";
/// The certificate formats `check` accepts (contract 0.2, section 6): for
/// the four kinds the two have identical schemas and identical verdicts.
pub(crate) const CERT_FORMATS: [&str; 2] = ["oscint-certificate/0.1", "oscint-certificate/0.2"];
pub(crate) const VERDICT_FORMAT: &str = "oscint-verdict/0.2";
pub(crate) const STATEMENTS_FORMAT: &str = "oscint-statements 1";

/// The strict format of contract 0.3, revision 1: `make` writes it on
/// request, and a certificate that parses to it gets a 0.3 verdict
/// (contract 0.3, section 1).
pub(crate) const CERT_FORMAT_03: &str = "oscint-certificate/0.3";
/// The verdict format of a certificate of format 0.3 (contract 0.3, section 4).
pub(crate) const VERDICT_FORMAT_03: &str = "oscint-verdict/0.3";

/// The activation of `hop-entry` under format 0.3 (contract 0.3, section 8):
/// a constant of the source, `false` in version 0.5.0. Nothing reads it
/// from the command line, an API parameter, the environment, a build
/// feature, a `cfg`, a build script, a certificate or a manifest; it
/// reaches the checking functions only through [`SHIPPED`]. Turning it on
/// is a change of this line, made only on the owner's activation decision
/// and recorded in the contract.
pub(crate) const HOP_ENTRY_ACTIVATED: bool = false;

/// What a checker build contributes to a verdict: whether `hop-entry` is
/// activated (contract 0.3, rule 8) and the verdict's `checker`.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Build {
    pub(crate) hop_entry_activated: bool,
    pub(crate) checker: &'static str,
}

/// The shipped build: the only [`Build`] the crate's non-test code uses.
pub(crate) const SHIPPED: Build = Build {
    hop_entry_activated: HOP_ENTRY_ACTIVATED,
    checker: CHECKER,
};

/// The build of the test-only activation path (contract 0.3, section 8):
/// `hop-entry` activated, and a `checker` ending in `+activation-test`. It
/// exists only when the crate is compiled for its own unit tests.
#[cfg(test)]
pub(crate) const ACTIVATION_TEST: Build = Build {
    hop_entry_activated: true,
    checker: concat!("oscint-cert-rs ", env!("CARGO_PKG_VERSION"), "+activation-test"),
};

/// The rules a certificate is checked by.
#[derive(Debug, Clone, Copy)]
pub(crate) enum Rules<'a> {
    /// Contract 0.2 revision 2 (formats 0.1 and 0.2): verdict format 0.2,
    /// the gate of `hop-entry` of its section 8 whatever the activation.
    V02,
    /// Contract 0.3 (format 0.3): verdict format 0.3, rules 1 to 9, with
    /// the acceptance manifest when one was given.
    V03 { acceptance: Option<&'a AcceptanceTable> },
    /// `make`'s self-check of a certificate of format 0.3: rules 1 to 5
    /// only (contract 0.3, section 5). What passes them is UNRESOLVED at
    /// [`Stage::RulesOneToFive`], a value `make` reads and nothing returns.
    V03RulesOneToFive,
}

impl Rules<'_> {
    fn is_v03(&self) -> bool {
        !matches!(self, Rules::V02)
    }
}

/// The certificate's bytes parse (contract 0.3, section 1: UTF-8 without a
/// byte-order mark, strict JSON with Unicode scalar values only, no
/// duplicate member name, nesting at most 32, numbers of any size) to an
/// object whose member `format` is the string `oscint-certificate/0.3`.
/// This alone chooses the verdict format 0.3. A panic of the reader, which
/// would be a defect, counts as "does not parse".
pub(crate) fn parses_to_format_03(cert: &[u8]) -> bool {
    let choose = || {
        let Ok(text) = std::str::from_utf8(cert) else {
            return false;
        };
        match json::parse(text) {
            Ok(doc) => matches!(doc.get("format"), Some(J::Str(s)) if s == CERT_FORMAT_03),
            Err(_) => false,
        }
    };
    std::panic::catch_unwind(choose).unwrap_or(false)
}

/// Most bytes of a certificate (contract 0.2, section 5): 1 MiB.
pub(crate) const MAX_CERTIFICATE_BYTES: usize = 1 << 20;
/// Most bytes of a statement list (contract 0.2, section 5): 8 MiB.
pub(crate) const MAX_STATEMENTS_BYTES: usize = 8 << 20;
/// Most reasons in a verdict (contract 0.2, section 5).
pub(crate) const MAX_REASONS: usize = 64;
/// Most characters (Unicode scalar values) of one reason (contract 0.2, section 5).
pub(crate) const MAX_REASON_CHARS: usize = 512;

/// Relative precision, in bits, of the first comparison; the second uses twice as many.
pub(crate) const FIRST_PRECISION_BITS: u64 = 256;

/// A JSON integer of more digits than this is malformed (contract, section 2).
pub(crate) const MAX_INTEGER_DIGITS: usize = json::MAX_INTEGER_DIGITS;

/// Most terms of a phase (contract, section 4).
pub(crate) const MAX_PHASE_TERMS: usize = 64;

/// The finest binary grid on which an enclosure is printed, in a verdict
/// and in a certificate made here: end points are multiples of 2^-12000
/// at the finest. A denominator 2^12000 has 3613 digits, so with a
/// numerator of up to 1000 bits the numeral stays within the 4000
/// characters of section 2, and what `make` writes `check` can read.
pub(crate) const PRINT_MIN_EXP: i64 = -12_000;

const STATEMENT_RUNG: &str =
    "L4 (machine-checked; statement fidelity reviewed by AI referees, not yet by a human expert)";
const STATEMENT_RUNG_UNPROVED: &str = "none (no machine-checked proof in the statement list)";
const NUMERIC_RUNG: &str =
    "L2 (exact rational interval arithmetic; the checker is tested, not proved correct)";

/// The status of a verdict (contract, section 5).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status {
    Certified,
    Rejected,
    Unresolved,
}

impl Status {
    /// `"CERTIFIED"`, `"REJECTED"` or `"UNRESOLVED"`.
    pub fn as_str(self) -> &'static str {
        match self {
            Status::Certified => "CERTIFIED",
            Status::Rejected => "REJECTED",
            Status::Unresolved => "UNRESOLVED",
        }
    }
    /// Exit code of the command line (contract, section 5).
    pub fn exit_code(self) -> u8 {
        match self {
            Status::Certified => 0,
            Status::Rejected => 1,
            Status::Unresolved => 2,
        }
    }
}

/// One entry of a statement list, as read from the list's bytes.
///
/// A read-only view: its fields are private to this crate and there is no
/// public constructor, so an entry exists outside the crate only as part
/// of a [`StatementList`] read by [`crate::PinnedRegistry`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StatementEntry {
    pub(crate) label: String,
    pub(crate) name: String,
    pub(crate) commitment: String,
    pub(crate) proved_by: Option<String>,
}

impl StatementEntry {
    /// The entry's `label` (for example `LS-K`).
    pub fn label(&self) -> &str {
        &self.label
    }
    /// The entry's Lean `name`.
    pub fn name(&self) -> &str {
        &self.name
    }
    /// The entry's `commitment`.
    pub fn commitment(&self) -> &str {
        &self.commitment
    }
    /// The entry's `proved_by`, when it is a non-empty string; `None`
    /// otherwise (no machine-checked proof in the list).
    pub fn proved_by(&self) -> Option<&str> {
        self.proved_by.as_deref()
    }
}

/// A statement list as the checker read it from its bytes, with the
/// SHA-256 of those bytes and whether it was pinned.
///
/// A read-only view, obtained only from [`crate::PinnedRegistry::statement_list`]:
/// its fields are private to this crate, there is no public constructor,
/// and no public function takes a `StatementList`, so a list built or
/// edited outside the crate cannot reach a verdict.
#[derive(Debug, Clone)]
pub struct StatementList {
    /// SHA-256 of the bytes of the list, lower-case hexadecimal.
    pub(crate) sha256: String,
    pub(crate) entries: Vec<StatementEntry>,
    /// The list was required to have a given SHA-256 and has it
    /// (`--expect-statements-sha256`); the verdict's `statements_pinned`.
    pub(crate) pinned: bool,
}

impl StatementList {
    /// The entry with this label, if any.
    pub fn find(&self, label: &str) -> Option<&StatementEntry> {
        self.entries.iter().find(|e| e.label == label)
    }
    /// The entries, in the order of the list.
    pub fn entries(&self) -> &[StatementEntry] {
        &self.entries
    }
    /// SHA-256 of the bytes the list was read from, lower-case hexadecimal.
    pub fn sha256(&self) -> &str {
        &self.sha256
    }
    /// The list was required to have a given SHA-256 and has it.
    pub fn is_pinned(&self) -> bool {
        self.pinned
    }
}

/// Reads a statement list (format `oscint-statements 1`). An unusable list
/// is an input error of the command line (exit code 3), not a verdict:
/// text that is not strict JSON (also a byte-order mark, a duplicate key,
/// bytes that are not UTF-8), another format, no array `statements`, an
/// entry without a non-empty string `label`, `name` and `commitment`, or
/// two entries with one label.
#[cfg(test)]
pub(crate) fn load_statements(bytes: &[u8]) -> Result<StatementList, String> {
    load_statements_expecting(bytes, None)
}

/// Why a statement list cannot be used (contract, section 5: exit code 3
/// of `check`, not a verdict).
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum StatementsError {
    /// The list is longer than 8 MiB (contract 0.2, section 5); not a byte
    /// of it was parsed or hashed.
    TooLarge { limit: usize },
    /// The list could not be read (an I/O error; the message).
    Unreadable(String),
    /// The expected SHA-256 given is not 64 hexadecimal digits.
    BadExpectedDigest,
    /// The list's SHA-256 is not the expected one (both lower case).
    DigestMismatch { actual: String, expected: String },
    /// The list is unusable: not strict JSON (also a lone surrogate escape
    /// or nesting deeper than 32), not UTF-8, another format, no array
    /// `statements`, an entry without a non-empty string `label`, `name` or
    /// `commitment`, or two entries with one label.
    Unusable(String),
}

impl std::fmt::Display for StatementsError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            StatementsError::TooLarge { limit } => write!(
                f,
                "the statement list is longer than {limit} bytes; it was not read further"
            ),
            StatementsError::Unreadable(m) => write!(f, "cannot read the statement list: {m}"),
            StatementsError::BadExpectedDigest => {
                f.write_str("the expected SHA-256 of the statement list must be 64 hexadecimal digits")
            }
            StatementsError::DigestMismatch { actual, expected } => write!(
                f,
                "the statement list has SHA-256 {actual}, not the expected {expected}"
            ),
            StatementsError::Unusable(m) => f.write_str(m),
        }
    }
}

impl std::error::Error for StatementsError {}

/// Like [`load_statements`]; with `expected`, the list must have that
/// SHA-256 (64 hexadecimal digits, compared without regard to letter case)
/// and is then marked as pinned. The digest is compared before the list is
/// read.
#[cfg(test)]
pub(crate) fn load_statements_expecting(bytes: &[u8], expected: Option<&str>) -> Result<StatementList, String> {
    load_statements_typed(bytes, expected).map_err(|e| e.to_string())
}

/// Reads a statement list, with a typed error. A list longer than
/// [`MAX_STATEMENTS_BYTES`] is refused before anything else (no hash, no
/// parsing). The SHA-256 is computed once, over `bytes` as given; with
/// `expected`, the list must have that SHA-256 (64 hexadecimal digits,
/// compared without regard to letter case) and is then marked as pinned.
/// The digest is compared before the list is parsed.
pub(crate) fn load_statements_typed(
    bytes: &[u8],
    expected: Option<&str>,
) -> Result<StatementList, StatementsError> {
    if bytes.len() > MAX_STATEMENTS_BYTES {
        return Err(StatementsError::TooLarge {
            limit: MAX_STATEMENTS_BYTES,
        });
    }
    let sha256 = sha256_hex(bytes);
    if let Some(expected) = expected {
        if expected.len() != 64 || !expected.bytes().all(|c| c.is_ascii_hexdigit()) {
            return Err(StatementsError::BadExpectedDigest);
        }
        if !expected.eq_ignore_ascii_case(&sha256) {
            return Err(StatementsError::DigestMismatch {
                actual: sha256,
                expected: expected.to_ascii_lowercase(),
            });
        }
    }
    let unusable = StatementsError::Unusable;
    let text =
        std::str::from_utf8(bytes).map_err(|_| unusable("the statement list is not UTF-8".to_string()))?;
    let j = json::parse_statement_list(text).map_err(|e| unusable(format!("the statement list: {e}")))?;
    match j.get("format") {
        Some(J::Str(s)) if s == STATEMENTS_FORMAT => {}
        _ => {
            return Err(unusable(format!(
                "the statement list does not have format {STATEMENTS_FORMAT:?}"
            )))
        }
    }
    let items = match j.get("statements") {
        Some(J::Arr(items)) => items,
        Some(other) => {
            return Err(unusable(format!(
                "the statement list's \"statements\" is {}, not an array of objects",
                other.type_name()
            )))
        }
        None => return Err(unusable("the statement list has no array \"statements\"".into())),
    };
    let mut entries: Vec<StatementEntry> = Vec::new();
    for (i, item) in items.iter().enumerate() {
        // contract 0.2, section 5: `statements` is an array of objects
        if !matches!(item, J::Obj(_)) {
            return Err(unusable(format!(
                "statement {i} of the list is {}, not an object",
                item.type_name()
            )));
        }
        let field = |key: &str| -> Result<String, StatementsError> {
            match item.get(key) {
                Some(J::Str(s)) if !s.is_empty() => Ok(s.clone()),
                _ => Err(unusable(format!(
                    "statement {i} of the list has no string {key:?}"
                ))),
            }
        };
        let label = field("label")?;
        if entries.iter().any(|e| e.label == label) {
            return Err(unusable(format!(
                "the statement list has the label {label:?} twice"
            )));
        }
        // `proved_by` is set only if it is a non-empty string; absent, null
        // or anything else counts as "no machine-checked proof".
        let proved_by = match item.get("proved_by") {
            Some(J::Str(s)) if !s.is_empty() => Some(s.clone()),
            _ => None,
        };
        entries.push(StatementEntry {
            label,
            name: field("name")?,
            commitment: field("commitment")?,
            proved_by,
        });
    }
    Ok(StatementList {
        sha256,
        entries,
        pinned: expected.is_some(),
    })
}

/// What the contract fixes for a kind.
pub(crate) struct KindSpec {
    pub(crate) name: &'static str,
    pub(crate) label: Option<&'static str>,
    pub(crate) assumptions: &'static [&'static str],
    pub(crate) input_keys: &'static [&'static str],
}

pub(crate) const KINDS: [KindSpec; 5] = [
    KindSpec {
        name: "bessel-j",
        label: None,
        assumptions: &[],
        input_keys: &["n", "x"],
    },
    KindSpec {
        name: "lattice-population",
        label: Some("LS-K"),
        assumptions: &["bessel-identification", "single-site-datum"],
        input_keys: &["n", "t"],
    },
    KindSpec {
        name: "lattice-envelope",
        label: Some("LS-D"),
        assumptions: &["unit-l1-datum"],
        input_keys: &["d", "t"],
    },
    KindSpec {
        name: "vdc-hypothesis",
        label: Some("S1.k"),
        assumptions: &["amplitude-one"],
        input_keys: &["phase", "order", "a", "b", "mu", "t"],
    },
    // contract 0.2, section 8 (a draft of revision 2, gated: never CERTIFIED)
    KindSpec {
        name: "hop-entry",
        label: Some("HOP-E"),
        assumptions: &["single-site-datum-zd", "sign-convention"],
        input_keys: &["d", "hops", "t", "degree", "source", "target", "domain", "digits"],
    },
];


/// The one format a `hop-entry` certificate may have (contract 0.2, section 8).
pub(crate) const HOP_ENTRY_FORMAT: &str = "oscint-certificate/0.2";

/// The reason of the gate of `hop-entry` (contract 0.2, section 8): where
/// rules 1 to 5 would give CERTIFIED, the verdict is UNRESOLVED with this
/// reason. A constant, not an option: lifting the gate is a later revision
/// of the contract and a change of this code.
pub(crate) const HOP_ENTRY_GATE: &str =
    "hop-entry is gated (contract 0.2, section 8): the owner has not lifted the gate";

/// The reason of rule 8 of contract 0.3 (the activation gate of
/// `hop-entry`): where rules 1 to 7 would give CERTIFIED to a certificate of
/// format 0.3 and the build is not activated ([`HOP_ENTRY_ACTIVATED`]).
pub(crate) const HOP_ENTRY_NOT_ACTIVATED: &str = "hop-entry is not activated in this checker build \
     (the activation gate, contract 0.3, section 5, rule 8, and section 8): activation is the owner's decision";

/// The reason of rule 6 of contract 0.3.
const RULE_6_UNPINNED: &str =
    "the statement list is not pinned: a certificate of format 0.3 is CERTIFIED only \
     against a statement list whose expected SHA-256 was given (contract 0.3, section 5, rule 6)";

pub(crate) fn kind_spec(name: &str) -> Option<&'static KindSpec> {
    KINDS.iter().find(|k| k.name == name)
}

/// The checker's own text and rung for an assumption key (contract, section 4).
fn assumption_text(key: &str) -> (&'static str, &'static str) {
    match key {
        "bessel-identification" => (
            "I(t, n) = 2 pi i^n J_n(t) for the lattice kernel of the statements (DLMF 10.9.2)",
            "L3 on paper, validated at L2 (numerics/results-unlock-chain-checks-2026-11-16.txt, check K2); not machine-checked",
        ),
        "single-site-datum" => (
            "the initial datum is the unit vector at site 0 of the infinite lattice Z",
            "a modelling assumption",
        ),
        "unit-l1-datum" => (
            "the bound is for a datum of l^1 norm 1 on the infinite lattice Z^d; a device is finite",
            "a modelling assumption",
        ),
        "amplitude-one" => (
            "the bound is for the amplitude 1 on [a, b] and the phase t*omega(k) + xi*k, for every real xi",
            "a modelling assumption",
        ),
        "single-site-datum-zd" => (
            "the initial datum is the unit vector at source on the infinite lattice Z^d; a device is finite",
            "a modelling assumption",
        ),
        "sign-convention" => (
            "the equation is u' = iHu with (Hg)(x) = sum over z of h(z) g(x - z); a physical Hamiltonian i psi' = H_phys psi corresponds to h = -h_phys, and time is in the units of the coefficients",
            "a modelling assumption",
        ),
        _ => ("unknown assumption", "none"),
    }
}

/// The inputs of a certificate, typed.
#[derive(Debug, Clone)]
#[allow(clippy::large_enum_variant)] // one value per run; boxing would only obscure it
pub(crate) enum Inputs {
    Bessel {
        n: BigInt,
        x: BigRational,
    },
    Population {
        n: BigInt,
        t: BigRational,
    },
    Envelope {
        d: BigInt,
        t: BigRational,
    },
    Vdc {
        phase: Vec<PhaseTerm>,
        order: BigInt,
        a: BigRational,
        b: BigRational,
        mu: BigRational,
        t: BigRational,
    },
    Hop(HopInputs),
}

/// Collects the reasons found while reading a certificate.
#[derive(Default)]
pub(crate) struct Findings {
    /// rule 1: malformed, mismatching or outside the hypotheses
    pub(crate) rejected: Vec<String>,
    /// rule 2: outside the supported range or the budget
    pub(crate) unresolved: Vec<String>,
}

fn exact_keys(obj: &J, keys: &[&str], what: &str, f: &mut Findings) -> bool {
    let members = match obj {
        J::Obj(m) => m,
        other => {
            f.rejected
                .push(format!("{what} must be an object, not {}", other.type_name()));
            return false;
        }
    };
    let mut ok = true;
    for k in keys {
        if !members.iter().any(|(name, _)| name == k) {
            f.rejected.push(format!("{what}: missing key {k:?}"));
            ok = false;
        }
    }
    for (name, _) in members {
        if !keys.contains(&name.as_str()) {
            f.rejected.push(format!("{what}: unexpected key {name:?}"));
            ok = false;
        }
    }
    ok
}

/// A rational in a certificate. A numeral that is not of the contract's
/// forms is rule 1 (`None`, REJECTED). A well-formed numeral of more than
/// `limit` characters is rule 2 (UNRESOLVED): it is still returned, with
/// its sign and, up to [`MAX_NUMERAL_LEN`] characters, its value, so that
/// the tests of rule 1 that it enters (mu > 0, t != 0, a <= b, lo <= hi)
/// are made all the same; rule 1 comes first.
fn get_numeral(obj: &J, key: &str, what: &str, limit: usize, f: &mut Findings) -> Option<Numeral> {
    match obj.get(key) {
        None => None, // reported as a missing key
        Some(J::Str(s)) => match read_numeral(s) {
            Ok(n) => {
                if n.len > limit {
                    f.unresolved.push(format!(
                        "{what}.{key}: a numeral of {} characters is beyond the supported range (at most {limit})",
                        n.len
                    ));
                }
                Some(n)
            }
            Err(m) => {
                f.rejected.push(format!("{what}.{key}: {m}"));
                None
            }
        },
        Some(other) => {
            f.rejected.push(format!(
                "{what}.{key} must be a string holding an exact rational, not {}",
                other.type_name()
            ));
            None
        }
    }
}

/// The value of a numeral that was read and is short enough to have one.
fn value(n: &Option<Numeral>) -> Option<&BigRational> {
    n.as_ref().and_then(|n| n.value.as_ref())
}

/// `a > b`, when that can be told (contract 0.2, section 2): exactly for
/// two numerals of at most 4000 characters, otherwise from the text (the
/// signs, then the digits of two integers or finite decimals). `false`
/// when it cannot be told: the condition is then undecided, and the length
/// limit already recorded for the long numeral gives UNRESOLVED (rule 2).
fn certainly_greater(a: &Numeral, b: &Numeral) -> bool {
    compare_numerals(a, b) == Some(Ordering::Greater)
}

fn get_integer(obj: &J, key: &str, what: &str, f: &mut Findings) -> Option<BigInt> {
    obj.get(key).and_then(|v| integer_of(v, &format!("{what}.{key}"), f))
}

/// A JSON integer of at most [`MAX_INTEGER_DIGITS`] digits (rule 1).
fn integer_of(v: &J, what: &str, f: &mut Findings) -> Option<BigInt> {
    match v.as_integer() {
        Some(i) => {
            let digits = match v {
                J::Num(raw) => raw.strip_prefix('-').unwrap_or(raw).len(),
                _ => 0,
            };
            if digits > MAX_INTEGER_DIGITS {
                f.rejected.push(format!(
                    "{what}: an integer of {digits} digits is malformed (at most {MAX_INTEGER_DIGITS})"
                ));
                return None;
            }
            Some(i)
        }
        None => {
            let shape = if matches!(v, J::Num(_)) {
                "a JSON number with a fraction or an exponent"
            } else {
                v.type_name()
            };
            f.rejected.push(format!("{what} must be a JSON integer, not {shape}"));
            None
        }
    }
}

/// An array of `d` JSON integers (`hop-entry`: an offset, the source, the
/// target). A wrong length is rule 1; the length is compared with `d` only
/// when `d` was read and is not negative.
fn integer_array(v: Option<&J>, what: &str, d: Option<&BigInt>, f: &mut Findings) -> Option<Vec<BigInt>> {
    let items = match v {
        None => return None, // reported as a missing key
        Some(J::Arr(items)) => items,
        Some(other) => {
            f.rejected
                .push(format!("{what} must be an array of JSON integers, not {}", other.type_name()));
            return None;
        }
    };
    let mut ok = true;
    if let Some(d) = d.filter(|d| !d.is_negative()) {
        if BigInt::from(items.len()) != *d {
            f.rejected.push(format!(
                "{what} has {} coordinates, not d = {d}",
                items.len()
            ));
            ok = false;
        }
    }
    let mut out = Vec::new();
    for (i, item) in items.iter().enumerate() {
        match integer_of(item, &format!("{what}[{i}]"), f) {
            Some(x) => out.push(x),
            None => ok = false,
        }
    }
    ok.then_some(out)
}

/// `-n` for a well-formed numeral (its text, and so its length and digits,
/// are those of `n` with the sign changed).
fn negated(n: &Numeral) -> Numeral {
    Numeral {
        len: n.len,
        sign: -n.sign,
        value: n.value.as_ref().map(|v| -v),
        digits: n.digits.clone(),
    }
}

/// The inputs of `hop-entry` (contract 0.2, section 8). Rule 1 (REJECTED):
/// d < 0; a `z`, `source` or `target` of the wrong length; two entries with
/// one `z`; a hop list that is not Hermitian; N < 0; a domain other than
/// `{"type": "infinite"}`; digits outside 1..=100; and every malformed
/// field. Rule 2 (UNRESOLVED): d > 4; more than 64 entries; a coordinate of
/// a `z` above 1000 or of the source or target above 10^6 in modulus;
/// N > 256; a numeral (`re`, `im`, `t`) of more than 100 characters.
fn read_hop_inputs(inputs: &J, f: &mut Findings) -> Option<Inputs> {
    let w = "inputs";
    let (rejected_before, unresolved_before) = (f.rejected.len(), f.unresolved.len());
    let d = get_integer(inputs, "d", w, f);
    if let Some(d) = &d {
        if d.is_negative() {
            f.rejected.push("inputs.d: a negative d is not a dimension".into());
        } else if *d > int_from(4) {
            f.unresolved
                .push("inputs.d: d > 4 is outside the supported range".into());
        }
    }
    // the hop list
    let mut hops: Vec<(Vec<BigInt>, Numeral, Numeral)> = Vec::new();
    let mut hops_ok = true;
    match inputs.get("hops") {
        None => hops_ok = false,
        Some(J::Arr(items)) => {
            if items.len() > 64 {
                f.unresolved.push(
                    "inputs.hops: more than 64 entries is outside the supported range".into(),
                );
            }
            let mut far = false;
            for (i, item) in items.iter().enumerate() {
                let what = format!("inputs.hops[{i}]");
                if !exact_keys(item, &["z", "re", "im"], &what, f) {
                    hops_ok = false;
                    continue;
                }
                let z = integer_array(item.get("z"), &format!("{what}.z"), d.as_ref(), f);
                let re = get_numeral(item, "re", &what, MAX_INPUT_NUMERAL_LEN, f);
                let im = get_numeral(item, "im", &what, MAX_INPUT_NUMERAL_LEN, f);
                if let Some(z) = &z {
                    far |= z.iter().any(|c| c.abs() > int_from(1000));
                }
                match (z, re, im) {
                    (Some(z), Some(re), Some(im)) => hops.push((z, re, im)),
                    _ => hops_ok = false,
                }
            }
            if far {
                f.unresolved.push(
                    "inputs.hops: a coordinate of an offset above 1000 in modulus is outside the supported range"
                        .into(),
                );
            }
        }
        Some(other) => {
            f.rejected.push(format!(
                "inputs.hops must be an array of entries {{\"z\", \"re\", \"im\"}}, not {}",
                other.type_name()
            ));
            hops_ok = false;
        }
    }
    if hops_ok {
        // two entries with one offset
        let mut index: std::collections::BTreeMap<&Vec<BigInt>, usize> = std::collections::BTreeMap::new();
        let mut duplicate = false;
        for (i, (z, _, _)) in hops.iter().enumerate() {
            if let Some(j) = index.insert(z, i) {
                f.rejected.push(format!(
                    "inputs.hops: entries {j} and {i} have the same offset z"
                ));
                duplicate = true;
            }
        }
        // Hermitian: for every z an entry -z with the conjugate coefficient
        // (an entry with z = 0 is its own partner: im = 0); decided exactly,
        // or from the text as two-numeral conditions (section 2); a
        // condition the text cannot decide is left to the length limit
        if !duplicate {
            for (i, (z, re, im)) in hops.iter().enumerate() {
                let minus: Vec<BigInt> = z.iter().map(|c| -c).collect();
                let Some(&j) = index.get(&minus) else {
                    f.rejected.push(format!(
                        "inputs.hops: the hop list is not Hermitian: entry {i} has no partner with offset -z"
                    ));
                    continue;
                };
                let (re_j, im_j) = (&hops[j].1, &hops[j].2);
                let differs = |a: &Numeral, b: &Numeral| {
                    compare_numerals(a, b).is_some_and(|o| o != Ordering::Equal)
                };
                if z.iter().all(|c| c.is_zero()) {
                    if im.sign != 0 {
                        f.rejected.push(format!(
                            "inputs.hops: the hop list is not Hermitian: entry {i} has z = 0 and im != 0"
                        ));
                    }
                } else if i < j && (differs(re, re_j) || differs(&negated(im), im_j)) {
                    f.rejected.push(format!(
                        "inputs.hops: the hop list is not Hermitian: h(-z) of entry {j} is not the conjugate of h(z) of entry {i}"
                    ));
                }
            }
        }
    }
    let t = get_numeral(inputs, "t", w, MAX_INPUT_NUMERAL_LEN, f);
    let degree = get_integer(inputs, "degree", w, f);
    if let Some(n) = &degree {
        if n.is_negative() {
            f.rejected.push("inputs.degree: N < 0 is not an order".into());
        } else if *n > int_from(256) {
            f.unresolved
                .push("inputs.degree: N > 256 is outside the supported range".into());
        }
    }
    let mut ends = Vec::new();
    for key in ["source", "target"] {
        let site = integer_array(inputs.get(key), &format!("inputs.{key}"), d.as_ref(), f);
        if site
            .as_ref()
            .is_some_and(|s| s.iter().any(|c| c.abs() > int_from(1_000_000)))
        {
            f.unresolved.push(format!(
                "inputs.{key}: a coordinate above 10^6 in modulus is outside the supported range"
            ));
        }
        ends.push(site);
    }
    match inputs.get("domain") {
        None => {}
        Some(J::Obj(m)) if m.len() == 1 && m[0].0 == "type" && m[0].1 == J::Str("infinite".into()) => {}
        Some(_) => f.rejected.push(
            "inputs.domain must be {\"type\": \"infinite\"} (open and periodic boxes are not defined)".into(),
        ),
    }
    let digits = get_integer(inputs, "digits", w, f);
    if digits
        .as_ref()
        .is_some_and(|g| *g < int_from(1) || *g > int_from(100))
    {
        f.rejected
            .push("inputs.digits must be an integer from 1 to 100".into());
    }
    if f.rejected.len() != rejected_before || f.unresolved.len() != unresolved_before || !hops_ok {
        return None;
    }
    // everything was read and is within range: the conversions cannot fail
    let to_site = |v: &Vec<BigInt>| -> Option<hop::Site> { v.iter().map(|c| c.to_i64()).collect() };
    let hops = hops
        .iter()
        .map(|(z, re, im)| {
            Some(Hop {
                z: to_site(z)?,
                re: re.value.clone()?,
                im: im.value.clone()?,
            })
        })
        .collect::<Option<Vec<Hop>>>()?;
    let [source, target] = [ends[0].as_ref()?, ends[1].as_ref()?];
    Some(Inputs::Hop(HopInputs {
        hops,
        t: t?.value?,
        degree: degree?.to_u32()?,
        source: to_site(source)?,
        target: to_site(target)?,
        digits: digits?.to_u32()?,
    }))
}

/// An enclosure object {"lo", "hi"} with lo <= hi.
fn get_enclosure(v: &J, what: &str, f: &mut Findings) -> Option<(BigRational, BigRational)> {
    if !exact_keys(v, &["lo", "hi"], what, f) {
        return None;
    }
    let lo = get_numeral(v, "lo", what, MAX_NUMERAL_LEN, f);
    let hi = get_numeral(v, "hi", what, MAX_NUMERAL_LEN, f);
    let (lo, hi) = (lo?, hi?);
    if certainly_greater(&lo, &hi) {
        f.rejected.push(format!("{what}: lo is greater than hi"));
        return None;
    }
    Some((lo.value?, hi.value?))
}

fn int_from(i: i64) -> BigInt {
    BigInt::from(i)
}

fn rat_from(i: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(i))
}

/// Reads and classifies the inputs of a kind (contract, section 4).
/// Malformed inputs and hypotheses of the cited statement that fail (t = 0,
/// k < 2, mu <= 0, t <= 0, a > b, d < 0, an empty phase) are rule 1; limits
/// of the checker (a numeral of more than 100 characters, |x| > 400,
/// d > 64, k > 16, more than 64 terms, |freq| > 1000, |freq * end| > 64,
/// |n| > 10000) are rule 2. Every test of rule 1 that can be made is made,
/// whatever rule 2 has found, because rule 1 decides first.
///
/// Inputs are returned whenever they could all be read as numbers; the
/// caller must not compute with them unless both lists of findings are
/// empty.
pub(crate) fn read_inputs(spec: &KindSpec, inputs: &J, f: &mut Findings) -> Option<Inputs> {
    if !exact_keys(inputs, spec.input_keys, "inputs", f) {
        return None;
    }
    let w = "inputs";
    let limit = MAX_INPUT_NUMERAL_LEN;
    match spec.name {
        "bessel-j" => {
            let n = get_integer(inputs, "n", w, f);
            let x = get_numeral(inputs, "x", w, limit, f);
            if value(&x).is_some_and(|x| x.abs() > rat_from(X_MAX)) {
                f.unresolved
                    .push(format!("inputs.x: |x| > {X_MAX} is outside the supported range"));
            }
            if n.as_ref().is_some_and(|n| n.abs() > BigInt::from(N_MAX)) {
                f.unresolved
                    .push(format!("inputs.n: |n| > {N_MAX} is outside the checker's budget"));
            }
            Some(Inputs::Bessel { n: n?, x: x?.value? })
        }
        "lattice-population" => {
            let n = get_integer(inputs, "n", w, f);
            let t = get_numeral(inputs, "t", w, limit, f);
            if value(&t).is_some_and(|t| (t * rat_from(2)).abs() > rat_from(X_MAX)) {
                f.unresolved.push(format!(
                    "inputs.t: |2t| > {X_MAX} is outside the supported range of J_n"
                ));
            }
            if n.as_ref().is_some_and(|n| n.abs() > BigInt::from(N_MAX)) {
                f.unresolved
                    .push(format!("inputs.n: |n| > {N_MAX} is outside the checker's budget"));
            }
            Some(Inputs::Population { n: n?, t: t?.value? })
        }
        "lattice-envelope" => {
            let d = get_integer(inputs, "d", w, f);
            let t = get_numeral(inputs, "t", w, limit, f);
            if t.as_ref().is_some_and(|t| t.sign == 0) {
                f.rejected
                    .push("inputs.t: t = 0 is outside the hypotheses of LS-D (t != 0)".into());
            }
            if let Some(d) = &d {
                if d.is_negative() {
                    f.rejected
                        .push("inputs.d: a negative d is not a dimension".into());
                } else if *d > int_from(64) {
                    f.unresolved
                        .push("inputs.d: d > 64 is outside the supported range".into());
                }
            }
            Some(Inputs::Envelope { d: d?, t: t?.value? })
        }
        "vdc-hypothesis" => {
            let phase = read_phase(inputs.get("phase"), f);
            let order = get_integer(inputs, "order", w, f);
            let a = get_numeral(inputs, "a", w, limit, f);
            let b = get_numeral(inputs, "b", w, limit, f);
            let mu = get_numeral(inputs, "mu", w, limit, f);
            let t = get_numeral(inputs, "t", w, limit, f);
            if let Some(order) = &order {
                if *order < int_from(2) {
                    f.rejected
                        .push("inputs.order: k < 2 is outside the hypotheses of S1.k (k >= 2)".into());
                } else if *order > int_from(16) {
                    f.unresolved
                        .push("inputs.order: k > 16 is outside the supported range".into());
                }
            }
            if let (Some(a), Some(b)) = (&a, &b) {
                if certainly_greater(a, b) {
                    f.rejected
                        .push("inputs: a > b is outside the hypotheses (a <= b)".into());
                }
            }
            if mu.as_ref().is_some_and(|mu| mu.sign <= 0) {
                f.rejected
                    .push("inputs.mu: mu <= 0 is outside the hypotheses (mu > 0)".into());
            }
            if t.as_ref().is_some_and(|t| t.sign <= 0) {
                f.rejected
                    .push("inputs.t: t <= 0 is outside the hypotheses (t > 0)".into());
            }
            if let (Some(phase), Some(a), Some(b)) = (&phase, value(&a), value(&b)) {
                let limit = rat_from(64);
                let beyond = phase.iter().any(|term| {
                    let fr = BigRational::from_integer(term.freq.clone());
                    (&fr * a).abs() > limit || (&fr * b).abs() > limit
                });
                if beyond {
                    f.unresolved.push(
                        "inputs.phase: |freq * a| or |freq * b| exceeds 64, outside the supported range"
                            .into(),
                    );
                }
            }
            Some(Inputs::Vdc {
                phase: phase?,
                order: order?,
                a: a?.value?,
                b: b?.value?,
                mu: mu?.value?,
                t: t?.value?,
            })
        }
        "hop-entry" => read_hop_inputs(inputs, f),
        _ => None,
    }
}

/// The phase: 1 to 64 terms {"amp", "freq", "fn"}. An amplitude may be as
/// long as any numeral ([`MAX_NUMERAL_LEN`] characters).
fn read_phase(v: Option<&J>, f: &mut Findings) -> Option<Vec<PhaseTerm>> {
    let items = match v {
        None => return None,
        Some(J::Arr(items)) => items,
        Some(other) => {
            f.rejected.push(format!(
                "inputs.phase must be an array of terms, not {}",
                other.type_name()
            ));
            return None;
        }
    };
    if items.is_empty() {
        f.rejected
            .push("inputs.phase: a phase has at least one term".into());
    } else if items.len() > MAX_PHASE_TERMS {
        f.unresolved.push(format!(
            "inputs.phase: more than {MAX_PHASE_TERMS} terms is outside the supported range"
        ));
    }
    let mut terms = Vec::new();
    let mut ok = !items.is_empty();
    let mut freq_range = false;
    for (i, item) in items.iter().enumerate() {
        let what = format!("inputs.phase[{i}]");
        if !exact_keys(item, &["amp", "freq", "fn"], &what, f) {
            ok = false;
            continue;
        }
        let amp = get_numeral(item, "amp", &what, MAX_NUMERAL_LEN, f);
        let freq = get_integer(item, "freq", &what, f);
        let is_cos = match item.get("fn") {
            Some(J::Str(s)) if s == "cos" => Some(true),
            Some(J::Str(s)) if s == "sin" => Some(false),
            _ => {
                f.rejected.push(format!("{what}.fn must be \"cos\" or \"sin\""));
                None
            }
        };
        if freq.as_ref().is_some_and(|fr| fr.abs() > int_from(1000)) {
            freq_range = true;
        }
        match (amp.and_then(|a| a.value), freq, is_cos) {
            (Some(amp), Some(freq), Some(is_cos)) => terms.push(PhaseTerm { amp, freq, is_cos }),
            _ => ok = false,
        }
    }
    if freq_range {
        f.unresolved
            .push("inputs.phase: |freq| > 1000 is outside the supported range".into());
    }
    if ok {
        Some(terms)
    } else {
        None
    }
}

/// The claim of a certificate, typed.
pub(crate) enum Claim {
    /// one enclosure (the four kinds of rev 3)
    Interval { lo: BigRational, hi: BigRational },
    /// `hop-entry`: the enclosures of `re`, `im`, `amplitude`, `probability`
    Hop(Vec<(BigRational, BigRational)>),
}

/// The keys of a `hop-entry` claim, in the order of the checker's enclosures.
pub(crate) const HOP_CLAIM_KEYS: [&str; 4] = ["re", "im", "amplitude", "probability"];

/// The claim: an enclosure object for the three numeric kinds,
/// {"holds": true, "bound": enclosure} for `vdc-hypothesis`, and an object
/// of four enclosures for `hop-entry`.
fn read_claim(spec: &KindSpec, claim: &J, f: &mut Findings) -> Option<Claim> {
    if spec.name == "hop-entry" {
        if !exact_keys(claim, &HOP_CLAIM_KEYS, "claim", f) {
            return None;
        }
        let ends: Vec<Option<(BigRational, BigRational)>> = HOP_CLAIM_KEYS
            .iter()
            .map(|k| {
                claim
                    .get(k)
                    .and_then(|e| get_enclosure(e, &format!("claim.{k}"), f))
            })
            .collect();
        return ends.into_iter().collect::<Option<Vec<_>>>().map(Claim::Hop);
    }
    if spec.name == "vdc-hypothesis" {
        if !exact_keys(claim, &["holds", "bound"], "claim", f) {
            return None;
        }
        let holds = match claim.get("holds") {
            Some(J::Bool(true)) => true,
            Some(J::Bool(false)) => {
                f.rejected
                    .push("claim.holds must be true: a certificate claims that the hypothesis holds".into());
                false
            }
            Some(other) => {
                f.rejected.push(format!(
                    "claim.holds must be the JSON value true, not {}",
                    other.type_name()
                ));
                false
            }
            None => false,
        };
        let bound = claim
            .get("bound")
            .and_then(|b| get_enclosure(b, "claim.bound", f));
        match (holds, bound) {
            (true, Some((lo, hi))) => Some(Claim::Interval { lo, hi }),
            _ => None,
        }
    } else {
        get_enclosure(claim, "claim", f).map(|(lo, hi)| Claim::Interval { lo, hi })
    }
}

/// The checker's enclosure of the quantity of a kind at `bits` of relative precision.
pub(crate) fn compute(inputs: &Inputs, bits: u64) -> Res<Iv> {
    #[cfg(test)]
    forced::apply()?;
    match inputs {
        Inputs::Bessel { n, x } => bessel_j(n, x, bits),
        Inputs::Population { n, t } => population(n, t, bits),
        Inputs::Envelope { d, t } => {
            let d = d
                .to_u32()
                .ok_or_else(|| CalcError::Internal("d outside the range checked earlier".into()))?;
            envelope(d, t, bits)
        }
        Inputs::Vdc { order, mu, t, .. } => {
            let k = order
                .to_u32()
                .ok_or_else(|| CalcError::Internal("order outside the range checked earlier".into()))?;
            vdc_bound(k, t, mu, bits)
        }
        Inputs::Hop(_) => Err(CalcError::Internal(
            "hop-entry has four enclosures of its own (hop::enclosures)".into(),
        )),
    }
}

/// The checker's enclosure of a quantity as rule 4 uses it: an interval
/// with dyadic end points, or the exact value when it is a rational number
/// the checker can name (a van der Corput bound whose root is rational).
#[derive(Debug, Clone)]
pub(crate) enum Enclosure {
    Interval(Iv),
    Exact(BigRational),
}

impl Enclosure {
    /// The enclosure lies inside the closed interval [lo, hi].
    pub(crate) fn within(&self, lo: &BigRational, hi: &BigRational) -> bool {
        match self {
            Enclosure::Interval(iv) => {
                cmp_ratio_fl(lo, &iv.lo) != Ordering::Greater && cmp_ratio_fl(hi, &iv.hi) != Ordering::Less
            }
            Enclosure::Exact(v) => lo <= v && v <= hi,
        }
    }

    /// The enclosure and the closed interval [lo, hi] have no common point.
    pub(crate) fn disjoint(&self, lo: &BigRational, hi: &BigRational) -> bool {
        match self {
            Enclosure::Interval(iv) => {
                cmp_ratio_fl(lo, &iv.hi) == Ordering::Greater || cmp_ratio_fl(hi, &iv.lo) == Ordering::Less
            }
            Enclosure::Exact(v) => v < lo || hi < v,
        }
    }

    fn is_empty(&self) -> bool {
        match self {
            Enclosure::Interval(iv) => iv.hi.lt(&iv.lo),
            Enclosure::Exact(_) => false,
        }
    }

    /// The end points for printing: exact, except that an end point finer
    /// than 2^[`PRINT_MIN_EXP`] is rounded outward to that grid, so that
    /// no numeral printed is longer than a numeral the contract accepts
    /// (a value of J_10000 can be 10^-1000000). What is printed still
    /// contains the quantity; the comparison of rule 4 is made with the
    /// enclosure itself, not with what is printed.
    ///
    /// An end point whose numeral would still be longer than
    /// [`MAX_NUMERAL_LEN`] characters is a printing limit of the checker
    /// (contract 0.2, section 4: UNRESOLVED), never printed: so
    /// `recomputed` holds two numerals of at most 4000 characters each,
    /// and what `make` writes `check` can read.
    pub(crate) fn printed(&self) -> Res<(BigRational, BigRational)> {
        let (lo, hi) = self.printed_unchecked()?;
        for x in [&lo, &hi] {
            let len = fmt_ratio(x).len();
            if len > MAX_NUMERAL_LEN {
                return Err(CalcError::Budget(format!(
                    "an end point of the enclosure would be printed with {len} characters (at most {MAX_NUMERAL_LEN})"
                )));
            }
        }
        Ok((lo, hi))
    }

    fn printed_unchecked(&self) -> Res<(BigRational, BigRational)> {
        match self {
            Enclosure::Interval(iv) => {
                for x in [&iv.lo, &iv.hi] {
                    if !x.is_zero() && x.top() > MAX_RESULT_EXP {
                        return Err(CalcError::Budget(
                            "the enclosure has a binary exponent beyond 2^20".into(),
                        ));
                    }
                }
                Ok((
                    iv.lo.round_to_exp(PRINT_MIN_EXP, false).to_ratio(),
                    iv.hi.round_to_exp(PRINT_MIN_EXP, true).to_ratio(),
                ))
            }
            Enclosure::Exact(v) => Ok((v.clone(), v.clone())),
        }
    }
}

/// The enclosure rule 4 compares with the claim, at `bits` of relative
/// precision.
pub(crate) fn enclose(inputs: &Inputs, bits: u64) -> Res<Enclosure> {
    #[cfg(test)]
    forced::apply()?;
    if let Inputs::Vdc { order, mu, t, .. } = inputs {
        let k = order
            .to_u32()
            .ok_or_else(|| CalcError::Internal("order outside the range checked earlier".into()))?;
        if let Some(v) = vdc_bound_exact(k, t, mu)? {
            return Ok(Enclosure::Exact(v));
        }
    }
    compute(inputs, bits).map(Enclosure::Interval)
}

/// The rule of section 5 that decided a verdict.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Stage {
    /// rule 1
    Structure,
    /// rule 2: an input in the UNRESOLVED column, or the budget
    Range,
    /// rule 3
    Hypothesis,
    /// rule 4
    Claim,
    /// rule 5: the statement has no machine-checked proof in the list
    Proof,
    /// the gate of `hop-entry` (contract 0.2, section 8): where rules 1 to
    /// 5 would give CERTIFIED
    Gate,
    /// contract 0.3, rule 6: the statement list is not pinned
    Pin,
    /// contract 0.3, rule 7: the statement is not accepted by a pinned
    /// acceptance manifest
    Acceptance,
    /// contract 0.3, rule 8: `hop-entry` is not activated in this build
    Activation,
    /// `make`'s self-check of a certificate of format 0.3: rules 1 to 5
    /// passed (rules 6 to 8 are not part of it); UNRESOLVED, never returned
    /// as a verdict
    RulesOneToFive,
    /// rule 6
    Certified,
    /// a failure inside the checker (UNRESOLVED, never CERTIFIED)
    Internal,
}

/// The verdict under construction.
struct Verdict<'a> {
    stmts: &'a StatementList,
    rules: Rules<'a>,
    build: &'a Build,
    certificate_sha256: String,
    kind: Option<String>,
    spec: Option<&'static KindSpec>,
    recomputed: Value,
    hypothesis: Value,
}

impl<'a> Verdict<'a> {
    fn new(cert: &[u8], stmts: &'a StatementList, rules: Rules<'a>, build: &'a Build) -> Verdict<'a> {
        Verdict {
            stmts,
            rules,
            build,
            certificate_sha256: sha256_hex(cert),
            kind: None,
            spec: None,
            recomputed: Value::Null,
            hypothesis: Value::Null,
        }
    }

    /// Every key of the contract's table is written in every verdict; what
    /// does not apply or was not reached is null.
    fn finish(&self, status: Status, stage: Stage, reasons: Vec<String>) -> (Status, Value, Stage) {
        let entry = self.spec.and_then(|s| s.label).and_then(|l| self.stmts.find(l));
        let statement = match entry {
            Some(e) => json!({
                "label": e.label,
                "name": e.name,
                "commitment": e.commitment,
                "proved_by": e.proved_by,
                "rung": if e.proved_by.is_some() { STATEMENT_RUNG } else { STATEMENT_RUNG_UNPROVED },
            }),
            None => Value::Null,
        };
        let assumptions: Vec<Value> = self
            .spec
            .map(|s| s.assumptions)
            .unwrap_or(&[])
            .iter()
            .map(|key| {
                let (text, rung) = assumption_text(key);
                json!({"key": key, "text": text, "rung": rung})
            })
            .collect();
        let reasons = if status == Status::Certified {
            Vec::new()
        } else {
            cap_reasons(reasons)
        };
        let mut v = json!({
            "format": VERDICT_FORMAT,
            "status": status.as_str(),
            "kind": self.kind,
            "reasons": reasons,
            "checker": self.build.checker,
            "statements_sha256": self.stmts.sha256,
            "statement": statement,
            "numeric_rung": NUMERIC_RUNG,
            "assumptions": assumptions,
            "recomputed": self.recomputed,
            "hypothesis": self.hypothesis,
            "certificate_sha256": self.certificate_sha256,
            "statements_pinned": self.stmts.pinned,
        });
        if self.rules.is_v03() {
            // contract 0.3, section 4: the keys of the 0.2 verdict, and four more
            let acceptance = match self.rules {
                Rules::V03 { acceptance } => acceptance,
                _ => None,
            };
            v["format"] = json!(VERDICT_FORMAT_03);
            v["accepted"] = json!(self.accepted(stage));
            v["acceptance_sha256"] = json!(acceptance.map(|a| &a.sha256));
            v["acceptance_pinned"] = json!(acceptance.is_some());
            v["acceptance_subject"] = json!(acceptance.map(|a| &a.subject_commit));
        }
        (status, v, stage)
    }

    /// `accepted` of a 0.3 verdict decided at `stage` (contract 0.3, section
    /// 4): `None` (null) without an acceptance manifest, for a theorem-free
    /// kind, when rule 1 decided, and after an internal failure; otherwise
    /// whether the manifest lists the cited statement's tuple (label, name
    /// and commitment, which rule 1 matched to the list, and the list's
    /// `proved_by`). Only the pinned manifest decides it.
    fn accepted(&self, stage: Stage) -> Option<bool> {
        let Rules::V03 {
            acceptance: Some(table),
        } = self.rules
        else {
            return None;
        };
        if matches!(stage, Stage::Structure | Stage::Internal) {
            return None;
        }
        let label = self.spec?.label?;
        Some(
            self.stmts
                .find(label)
                .is_some_and(|e| table.lists(&e.label, &e.name, &e.commitment, e.proved_by.as_deref())),
        )
    }

    /// What follows rule 5 for a certificate that passed rules 1 to 5: for
    /// formats 0.1 and 0.2 the gate of `hop-entry` (contract 0.2, section
    /// 8) and CERTIFIED; for format 0.3 rules 6 to 9 of contract 0.3.
    fn after_rule_5(&self, spec: &KindSpec) -> (Status, Value, Stage) {
        match self.rules {
            Rules::V02 => {
                // the gate of hop-entry (contract 0.2, section 8): never CERTIFIED
                if spec.name == "hop-entry" {
                    return self.finish(Status::Unresolved, Stage::Gate, vec![HOP_ENTRY_GATE.to_string()]);
                }
                // rule 6 of contract 0.2
                self.finish(Status::Certified, Stage::Certified, Vec::new())
            }
            Rules::V03RulesOneToFive => self.finish(
                Status::Unresolved,
                Stage::RulesOneToFive,
                vec!["rules 1 to 5 passed (make's self-check; rules 6 to 8 are not applied)".into()],
            ),
            Rules::V03 { .. } => {
                // rule 6: a pinned statement list (every kind)
                if !self.stmts.pinned {
                    return self.finish(Status::Unresolved, Stage::Pin, vec![RULE_6_UNPINNED.to_string()]);
                }
                // rule 7: acceptance (theorem-bearing kinds)
                if let Some(label) = spec.label {
                    match self.accepted(Stage::Acceptance) {
                        Some(true) => {}
                        Some(false) => {
                            return self.finish(
                                Status::Unresolved,
                                Stage::Acceptance,
                                vec![format!(
                                    "statement {label:?} is not listed, with this label, name, commitment and \
                                     proved_by, in the pinned acceptance manifest (contract 0.3, section 5, rule 7)"
                                )],
                            )
                        }
                        None => {
                            return self.finish(
                                Status::Unresolved,
                                Stage::Acceptance,
                                vec![format!(
                                    "no acceptance manifest was given: statement {label:?} is not accepted by a \
                                     pinned manifest (contract 0.3, section 5, rule 7)"
                                )],
                            )
                        }
                    }
                }
                // rule 8: the activation gate of hop-entry
                if spec.name == "hop-entry" && !self.build.hop_entry_activated {
                    return self.finish(
                        Status::Unresolved,
                        Stage::Activation,
                        vec![HOP_ENTRY_NOT_ACTIVATED.to_string()],
                    );
                }
                // rule 9
                self.finish(Status::Certified, Stage::Certified, Vec::new())
            }
        }
    }

    fn rejected(&self, reasons: Vec<String>) -> (Status, Value, Stage) {
        self.finish(Status::Rejected, Stage::Structure, reasons)
    }

    /// A computation the checker cannot complete after rule 1 (contract
    /// 0.2, section 4): the budget is rule 2, anything else is a fault or
    /// a limit of the checker. Both are UNRESOLVED, never REJECTED and
    /// never CERTIFIED, with a reason that says so.
    fn failed(&self, e: &CalcError) -> (Status, Value, Stage) {
        let stage = match e {
            CalcError::Budget(_) => Stage::Range,
            CalcError::Internal(_) => Stage::Internal,
        };
        self.finish(
            Status::Unresolved,
            stage,
            vec![format!("{COMPUTATION_NOT_COMPLETED}: {}", e.message())],
        )
    }

    /// A fault of the checker inside the computation (contract 0.2,
    /// section 4): UNRESOLVED.
    fn internal(&self, what: &str) -> (Status, Value, Stage) {
        self.finish(
            Status::Unresolved,
            Stage::Internal,
            vec![format!(
                "{COMPUTATION_NOT_COMPLETED}: internal error in the checker: {what}"
            )],
        )
    }

    /// A fault of the checker outside the computation (contract 0.2,
    /// section 4, erratum L-7): UNRESOLVED, with a reason that names an
    /// internal failure.
    fn internal_failure(&self, what: &str) -> (Status, Value, Stage) {
        self.finish(
            Status::Unresolved,
            Stage::Internal,
            vec![format!("{INTERNAL_FAILURE}: {what}")],
        )
    }
}

/// The start of the reason of a verdict whose computation could not be
/// completed after rule 1 (contract 0.2, section 4).
pub(crate) const COMPUTATION_NOT_COMPLETED: &str =
    "the checker could not complete the computation for this certificate (UNRESOLVED, not a finding about the certificate)";

/// The start of the reason of a verdict decided by a fault of the checker
/// outside the computation (contract 0.2, section 4, erratum L-7).
pub(crate) const INTERNAL_FAILURE: &str =
    "internal failure of the checker outside the computation (a defect of the checker; UNRESOLVED, not a finding about the certificate)";

/// Contract 0.2, section 5: at most 64 reasons (the first 63 and one that
/// counts the others), each of at most 512 Unicode scalar values (the
/// first 511 and `…`).
pub(crate) fn cap_reasons(reasons: Vec<String>) -> Vec<String> {
    let cut = |r: String| -> String {
        if r.chars().count() > MAX_REASON_CHARS {
            let mut short: String = r.chars().take(MAX_REASON_CHARS - 1).collect();
            short.push('…');
            short
        } else {
            r
        }
    };
    let total = reasons.len();
    if total <= MAX_REASONS {
        return reasons.into_iter().map(cut).collect();
    }
    let kept = MAX_REASONS - 1;
    let mut out: Vec<String> = reasons.into_iter().take(kept).map(cut).collect();
    out.push(format!(
        "{} further reasons were omitted (a verdict lists at most {MAX_REASONS})",
        total - kept
    ));
    out
}

const CERT_KEYS: [&str; 7] = [
    "format",
    "kind",
    "statement",
    "inputs",
    "claim",
    "assumptions",
    "producer",
];

fn check_statement(spec: &KindSpec, stmt: &J, stmts: &StatementList, f: &mut Findings) {
    match spec.label {
        None => {
            if *stmt != J::Null {
                f.rejected
                    .push(format!("statement must be null for kind {:?}", spec.name));
            }
        }
        Some(label) => {
            if *stmt == J::Null {
                f.rejected.push(format!(
                    "statement must name {label} for kind {:?}, not null",
                    spec.name
                ));
                return;
            }
            if !exact_keys(stmt, &["label", "name", "commitment"], "statement", f) {
                return;
            }
            let field = |key: &str| match stmt.get(key) {
                Some(J::Str(s)) => Some(s.as_str()),
                _ => None,
            };
            let (Some(c_label), Some(c_name), Some(c_commitment)) =
                (field("label"), field("name"), field("commitment"))
            else {
                f.rejected
                    .push("statement: label, name and commitment must be strings".into());
                return;
            };
            if c_label != label {
                f.rejected.push(format!(
                    "statement.label is {c_label:?}; kind {:?} is about {label:?}",
                    spec.name
                ));
                return;
            }
            match stmts.find(label) {
                None => f
                    .rejected
                    .push(format!("statement {label:?} is not in the statement list")),
                Some(e) => {
                    if c_name != e.name {
                        f.rejected
                            .push("statement.name does not match the statement list".into());
                    }
                    if c_commitment != e.commitment {
                        f.rejected
                            .push("statement.commitment does not match the statement list".into());
                    }
                }
            }
        }
    }
}

fn check_assumptions(spec: &KindSpec, a: &J, f: &mut Findings) {
    let ok = match a {
        J::Arr(items) => {
            items.len() == spec.assumptions.len()
                && items
                    .iter()
                    .zip(spec.assumptions)
                    .all(|(x, want)| matches!(x, J::Str(s) if s == want))
        }
        _ => false,
    };
    if !ok {
        f.rejected.push(format!(
            "assumptions must be exactly {:?} for kind {:?}",
            spec.assumptions, spec.name
        ));
    }
}

fn enclosure_value(lo: &BigRational, hi: &BigRational) -> Value {
    json!({"lo": fmt_ratio(lo), "hi": fmt_ratio(hi)})
}

/// Checks one certificate against a statement list. Never panics on any
/// input; a failure inside the checker is reported as UNRESOLVED. The
/// size limit of the certificate is the caller's ([`crate::verify_bytes`]).
/// The rules of contract 0.2 (formats 0.1 and 0.2), for the tests; the
/// library dispatches by format ([`check_guarded_with`]).
#[cfg(test)]
pub(crate) fn check(cert: &[u8], stmts: &StatementList) -> (Status, Value) {
    let (status, verdict, _) = check_staged(cert, stmts);
    (status, verdict)
}

/// Like [`check`], and also names the rule that decided.
#[cfg(test)]
pub(crate) fn check_staged(cert: &[u8], stmts: &StatementList) -> (Status, Value, Stage) {
    check_staged_with(cert, stmts, Rules::V02, &SHIPPED)
}

/// Checks one certificate by `rules`, as the checker `build`; names the
/// rule that decided. [`Rules::V02`] with [`SHIPPED`] is [`check_staged`].
pub(crate) fn check_staged_with(
    cert: &[u8],
    stmts: &StatementList,
    rules: Rules<'_>,
    build: &Build,
) -> (Status, Value, Stage) {
    let mut v = Verdict::new(cert, stmts, rules, build);

    // ---- rule 1: structure ----
    let text = match std::str::from_utf8(cert) {
        Ok(t) => t,
        Err(_) => return v.rejected(vec!["the certificate is not UTF-8 text".into()]),
    };
    let doc = match json::parse(text) {
        Ok(j) => j,
        Err(e) => return v.rejected(vec![format!("the certificate is malformed: {e}")]),
    };
    let mut f = Findings::default();
    #[cfg(test)]
    forced::validation();
    if !matches!(doc, J::Obj(_)) {
        return v.rejected(vec![format!(
            "the certificate must be a JSON object, not {}",
            doc.type_name()
        )]);
    }
    exact_keys(&doc, &CERT_KEYS, "certificate", &mut f);
    match doc.get("format") {
        Some(J::Str(s)) if !rules.is_v03() && CERT_FORMATS.contains(&s.as_str()) => {}
        // contract 0.3, section 1: format 0.3 is checked by the rules of 0.3 only
        Some(J::Str(s)) if rules.is_v03() && s == CERT_FORMAT_03 => {}
        Some(_) if rules.is_v03() => f
            .rejected
            .push(format!("format must be the string {CERT_FORMAT_03:?}")),
        Some(_) => f.rejected.push(format!(
            "format must be the string {:?} or {:?}",
            CERT_FORMATS[0], CERT_FORMATS[1]
        )),
        None => {}
    }
    match doc.get("producer") {
        Some(J::Str(_)) | None => {}
        Some(other) => f
            .rejected
            .push(format!("producer must be a string, not {}", other.type_name())),
    }
    match doc.get("kind") {
        // contract 0.2, section 3: the verdict echoes a known kind only
        Some(J::Str(s)) => match kind_spec(s) {
            Some(spec) => {
                v.kind = Some(spec.name.to_string());
                v.spec = Some(spec);
            }
            None => f.rejected.push(format!("unknown kind {:?}", short_text(s))),
        },
        Some(other) => f
            .rejected
            .push(format!("kind must be a string, not {}", other.type_name())),
        None => {}
    }
    // contract 0.2, section 8: a hop-entry certificate has format 0.2 only,
    // amended by contract 0.3, section 1: or format 0.3 (checked above)
    if !rules.is_v03() && v.spec.is_some_and(|s| s.name == "hop-entry") {
        if let Some(J::Str(s)) = doc.get("format") {
            if s != HOP_ENTRY_FORMAT {
                f.rejected.push(format!(
                    "format must be {HOP_ENTRY_FORMAT:?} for kind \"hop-entry\""
                ));
            }
        }
    }
    let mut inputs: Option<Inputs> = None;
    let mut claim: Option<Claim> = None;
    if let Some(spec) = v.spec {
        if let Some(s) = doc.get("statement") {
            check_statement(spec, s, stmts, &mut f);
        }
        if let Some(a) = doc.get("assumptions") {
            check_assumptions(spec, a, &mut f);
        }
        if let Some(i) = doc.get("inputs") {
            inputs = read_inputs(spec, i, &mut f);
        }
        if let Some(c) = doc.get("claim") {
            claim = read_claim(spec, c, &mut f);
        }
    }
    if !f.rejected.is_empty() {
        return v.rejected(f.rejected);
    }
    // ---- rule 2: the supported range of the inputs; nothing is compared ----
    if !f.unresolved.is_empty() {
        return v.finish(Status::Unresolved, Stage::Range, f.unresolved);
    }
    let (Some(spec), Some(inputs), Some(claim)) = (v.spec, inputs, claim) else {
        // unreachable when no reason was recorded; never certify on it
        return v.internal_failure("the certificate was not fully read");
    };

    // ---- rule 3: the hypothesis of vdc-hypothesis, before any bound is compared ----
    if let Inputs::Vdc {
        phase,
        order,
        a,
        b,
        mu,
        ..
    } = &inputs
    {
        let Some(k) = order.to_u32() else {
            return v.internal_failure("order out of range after validation");
        };
        let h = match computed(|| decide_hypothesis(phase, k, a, b, mu, PIECE_BUDGET)) {
            Some(h) => h,
            None => return v.internal("the checker panicked while deciding the hypothesis"),
        };
        v.hypothesis = json!({"status": h.status.as_str(), "detail": h.detail});
        match h.status {
            HypStatus::Pass => {}
            HypStatus::Fail => {
                return v.finish(
                    Status::Rejected,
                    Stage::Hypothesis,
                    vec!["the hypothesis |omega^(k)| >= mu on [a, b] fails at the point named in \"hypothesis\"".into()],
                );
            }
            HypStatus::Unresolved => {
                return v.finish(
                    Status::Unresolved,
                    Stage::Hypothesis,
                    vec![
                        "the hypothesis |omega^(k)| >= mu on [a, b] could not be decided within the budget"
                            .into(),
                    ],
                );
            }
        }
    }

    // ---- rule 4: the claimed enclosure against the checker's own ----
    // ---- rule 4 for hop-entry: four enclosures (section 8) ----
    if let Inputs::Hop(h) = &inputs {
        let Claim::Hop(claimed) = &claim else {
            return v.internal_failure("a hop-entry certificate without its four enclosures");
        };
        if let Some(decided) = hop_rule_4(&mut v, h, claimed) {
            return decided;
        }
    } else {
    let Claim::Interval {
        lo: claim_lo,
        hi: claim_hi,
    } = &claim
    else {
        return v.internal_failure("a claim of another kind");
    };
    let mut contained = false;
    for bits in [FIRST_PRECISION_BITS, 2 * FIRST_PRECISION_BITS] {
        let own = match computed(|| enclose(&inputs, bits)) {
            Some(Ok(e)) => e,
            Some(Err(e)) => return v.failed(&e),
            None => return v.internal("the checker panicked while computing its enclosure"),
        };
        if own.is_empty() {
            return v.internal("empty enclosure");
        }
        match own.printed() {
            Ok((lo, hi)) => v.recomputed = enclosure_value(&lo, &hi),
            Err(e) => return v.failed(&e),
        }
        // a claim of zero width is contained only in an enclosure that is
        // that very point: an exact value
        if own.within(claim_lo, claim_hi) {
            contained = true;
            break;
        }
        if own.disjoint(claim_lo, claim_hi) {
            return v.finish(
                Status::Rejected,
                Stage::Claim,
                vec![format!(
                    "the claimed enclosure is disjoint from the checker's enclosure (at {bits} bits)"
                )],
            );
        }
    }
    if !contained {
        return v.finish(
            Status::Unresolved,
            Stage::Claim,
            vec![format!(
                "the claimed enclosure neither contains nor is disjoint from the checker's enclosure, at {} and at {} bits",
                FIRST_PRECISION_BITS,
                2 * FIRST_PRECISION_BITS
            )],
        );
    }
    }

    // ---- rule 5: the statement must have a machine-checked proof ----
    if let Some(label) = spec.label {
        match stmts.find(label) {
            Some(e) if e.proved_by.is_some() => {}
            _ => {
                return v.finish(
                    Status::Unresolved,
                    Stage::Proof,
                    vec![format!("statement {label:?} has no machine-checked proof in the statement list (proved_by is not set)")],
                );
            }
        }
    }
    // ---- formats 0.1 and 0.2: the gate of hop-entry (contract 0.2, section
    // 8) and rule 6; format 0.3: rules 6 to 9 of contract 0.3 ----
    v.after_rule_5(spec)
}

/// The four enclosures as a verdict's `recomputed`: each end point printed
/// exactly, and an enclosure with an end point of more than
/// [`MAX_NUMERAL_LEN`] characters printed as `null` (the comparison of rule
/// 4 is made with the exact values; contract 0.2, section 5).
fn hop_recomputed(own: &[(BigRational, BigRational); 4]) -> Value {
    let mut out = serde_json::Map::new();
    for (key, (lo, hi)) in HOP_CLAIM_KEYS.iter().zip(own) {
        let (lo, hi) = (fmt_ratio(lo), fmt_ratio(hi));
        let value = if lo.len() > MAX_NUMERAL_LEN || hi.len() > MAX_NUMERAL_LEN {
            Value::Null
        } else {
            json!({"lo": lo, "hi": hi})
        };
        out.insert((*key).to_string(), value);
    }
    Value::Object(out)
}

/// Rule 4 for `hop-entry` (contract 0.2, section 8): each claimed enclosure
/// against the checker's, at `digits` and then once at `2·digits + 10`
/// (capped at 210). One disjoint: REJECTED. All containing the checker's:
/// `None` (go on to rule 5). Otherwise, after the second comparison:
/// UNRESOLVED. A failure of the computation is UNRESOLVED (section 4).
fn hop_rule_4(
    v: &mut Verdict<'_>,
    h: &HopInputs,
    claimed: &[(BigRational, BigRational)],
) -> Option<(Status, Value, Stage)> {
    let centre = match computed(|| hop::centre(h)) {
        Some(Ok(c)) => c,
        Some(Err(e)) => return Some(v.failed(&e)),
        None => return Some(v.internal("the checker panicked while computing its enclosure")),
    };
    let passes = [h.digits, hop::second_digits(h.digits)];
    for g in passes {
        let own = match computed(|| hop::enclosures(&centre, g)) {
            Some(own) => own,
            None => return Some(v.internal("the checker panicked while computing its enclosure")),
        };
        if own.iter().any(|(lo, hi)| lo > hi) {
            return Some(v.internal("an empty enclosure"));
        }
        v.recomputed = hop_recomputed(&own);
        let disjoint: Vec<&str> = HOP_CLAIM_KEYS
            .iter()
            .zip(own.iter().zip(claimed))
            .filter(|(_, ((lo, hi), (c_lo, c_hi)))| c_hi < lo || hi < c_lo)
            .map(|(k, _)| *k)
            .collect();
        if !disjoint.is_empty() {
            return Some(v.finish(
                Status::Rejected,
                Stage::Claim,
                vec![format!(
                    "the claimed enclosure of {} is disjoint from the checker's (modulus at {g} digits)",
                    disjoint.join(", ")
                )],
            ));
        }
        // a claim of zero width contains the checker's enclosure only when
        // that enclosure is the same point
        let contained = own
            .iter()
            .zip(claimed)
            .all(|((lo, hi), (c_lo, c_hi))| c_lo <= lo && hi <= c_hi);
        if contained {
            return None;
        }
    }
    Some(v.finish(
        Status::Unresolved,
        Stage::Claim,
        vec![format!(
            "a claimed enclosure neither contains nor is disjoint from the checker's, with the modulus at {} and at {} digits",
            passes[0], passes[1]
        )],
    ))
}

/// Runs a computation of rules 3 and 4; a panic inside it is `None`, which
/// the caller turns into UNRESOLVED (contract 0.2, section 4) with the
/// verdict read so far (kind, statement, assumptions).
fn computed<T>(f: impl FnOnce() -> T) -> Option<T> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).ok()
}

/// Like [`check`], and turns a panic anywhere else inside the checker into
/// UNRESOLVED (a last resort: the verdict then has `kind` null).
#[cfg(test)]
pub(crate) fn check_guarded(cert: &[u8], stmts: &StatementList) -> (Status, Value) {
    check_guarded_with(cert, stmts, Rules::V02, &SHIPPED)
}

/// [`check_staged_with`], with a panic anywhere else inside the checker
/// turned into UNRESOLVED in the verdict format of `rules` (contract 0.2,
/// section 4; contract 0.3, section 4: `accepted` null).
pub(crate) fn check_guarded_with(
    cert: &[u8],
    stmts: &StatementList,
    rules: Rules<'_>,
    build: &Build,
) -> (Status, Value) {
    match std::panic::catch_unwind(|| check_staged_with(cert, stmts, rules, build)) {
        Ok((status, verdict, _)) => (status, verdict),
        Err(_) => {
            let (status, verdict, _) = Verdict::new(cert, stmts, rules, build)
                .internal_failure("the checker panicked outside the computation");
            (status, verdict)
        }
    }
}

/// Builds a certificate for `kind` from `inputs` (JSON text). The claim is
/// the checker's own enclosure at 256 bits, rounded outward to `claim_bits`
/// significant bits and to multiples of 2^[`PRINT_MIN_EXP`], so that its
/// numerals are within the length the contract accepts.
///
/// No certificate is made when the inputs are outside the tables of
/// section 4 (in either column), when the hypothesis fails (the message
/// names the point) or is undecided, or when the statement is not in the
/// list. The certificate is checked before it is returned: `make` returns
/// only what [`check`] certifies against the same list, the one exception
/// being a statement without a proof in that list (UNRESOLVED by rule 5),
/// and `hop-entry`, which the checker answers UNRESOLVED by its gate.
pub(crate) fn make(
    kind: &str,
    inputs_text: &str,
    stmts: &StatementList,
    claim_bits: u64,
) -> Result<Value, String> {
    make_as(kind, inputs_text, stmts, claim_bits, CERT_FORMAT)
}

/// [`make`], writing the certificate format `format`: [`CERT_FORMAT`]
/// (0.2) or [`CERT_FORMAT_03`]. A certificate of format 0.3 has exactly the
/// schema of format 0.2 with `format` changed, and its self-check is rules
/// 1 to 5 of contract 0.3, section 5 (rules 6 to 8 are the consumer's:
/// a pinned list, a pinned manifest, an activated build); it is written
/// when the self-check of format 0.2 would write the same certificate of
/// format 0.2.
pub(crate) fn make_as(
    kind: &str,
    inputs_text: &str,
    stmts: &StatementList,
    claim_bits: u64,
    format: &'static str,
) -> Result<Value, String> {
    let rules = match format {
        CERT_FORMAT => Rules::V02,
        CERT_FORMAT_03 => Rules::V03RulesOneToFive,
        other => return Err(format!("no certificate format {other:?}")),
    };
    let spec = kind_spec(kind).ok_or_else(|| format!("unknown kind {kind:?}"))?;
    let inputs_j = json::parse(inputs_text).map_err(|e| format!("inputs: {e}"))?;
    let mut f = Findings::default();
    let inputs = read_inputs(spec, &inputs_j, &mut f);
    if !f.rejected.is_empty() || !f.unresolved.is_empty() {
        let mut all = f.rejected;
        all.extend(f.unresolved);
        return Err(all.join("; "));
    }
    let inputs = inputs.ok_or_else(|| "inputs could not be read".to_string())?;
    let statement = match spec.label {
        None => Value::Null,
        Some(label) => {
            let e = stmts
                .find(label)
                .ok_or_else(|| format!("statement {label:?} is not in the statement list"))?;
            json!({"label": e.label, "name": e.name, "commitment": e.commitment})
        }
    };
    let claim = if let Inputs::Hop(h) = &inputs {
        // hop-entry (revision 2 of section 8, item 5): the checker's own
        // four enclosures at the certificate's digits, each lower end
        // rounded down and each upper end rounded up to a multiple of
        // 10^(-digits) (claim_bits does not apply)
        let centre = hop::centre(h).map_err(|e| e.message())?;
        let own = hop::enclosures(&centre, h.digits);
        let mut claim = serde_json::Map::new();
        for (key, (lo, hi)) in HOP_CLAIM_KEYS.iter().zip(&own) {
            let (lo, hi) = (
                hop::decimal_outward(lo, h.digits, false),
                hop::decimal_outward(hi, h.digits, true),
            );
            for end in [&lo, &hi] {
                if end.len() > MAX_NUMERAL_LEN {
                    // only outside the conformance envelope
                    return Err(format!(
                        "the claim of {key} would have an end point of {} characters; a certificate carries at most {MAX_NUMERAL_LEN}",
                        end.len()
                    ));
                }
            }
            claim.insert((*key).to_string(), json!({"lo": lo, "hi": hi}));
        }
        Value::Object(claim)
    } else {
        let iv = compute(&inputs, FIRST_PRECISION_BITS)
            .map_err(|e| e.message())?
            .round(claim_bits.max(8));
        let claimed = Enclosure::Interval(iv).printed().map_err(|e| e.message())?;
        let enclosure = enclosure_value(&claimed.0, &claimed.1);
        if spec.name == "vdc-hypothesis" {
            json!({"holds": true, "bound": enclosure})
        } else {
            enclosure
        }
    };
    let cert = json!({
        "format": format,
        "kind": spec.name,
        "statement": statement,
        "inputs": j_to_value(&inputs_j),
        "claim": claim,
        "assumptions": spec.assumptions,
        "producer": CHECKER,
    });
    // The certificate must be one this checker certifies; the hypothesis
    // of a `vdc-hypothesis` certificate is decided here, once.
    let (status, verdict, stage) = check_staged_with(cert.to_string().as_bytes(), stmts, rules, &SHIPPED);
    match (status, stage) {
        // hop-entry is gated: its certificates are UNRESOLVED by the gate
        // (or by rule 5 while HOP-E has no proof in the list); format 0.3:
        // rules 1 to 5 passed, or rule 5 decided
        (Status::Certified, _) | (Status::Unresolved, Stage::Proof | Stage::Gate | Stage::RulesOneToFive) => {
            Ok(cert)
        }
        (Status::Rejected, Stage::Hypothesis) => {
            let detail = &verdict["hypothesis"]["detail"];
            Err(format!(
                "the hypothesis |omega^(k)| >= mu on [a, b] fails at the point {}: {detail}",
                detail["point"].as_str().unwrap_or("named in the detail")
            ))
        }
        (_, Stage::Hypothesis) => Err(format!(
            "the hypothesis |omega^(k)| >= mu on [a, b] is undecided: {}",
            verdict["hypothesis"]["detail"]
        )),
        _ => Err(format!(
            "the certificate made is {} by this checker: {}",
            status.as_str(),
            verdict["reasons"]
        )),
    }
}

/// Re-serialises a strictly read JSON value, keeping number spellings.
fn j_to_value(j: &J) -> Value {
    match j {
        J::Null => Value::Null,
        J::Bool(b) => Value::Bool(*b),
        // an integer is written as an integer (`-0` as 0); the inputs that
        // reach a certificate have passed the range tests, so they fit
        J::Num(raw) => match j.as_integer().and_then(|i| i.to_i64()) {
            Some(i) => Value::from(i),
            None => serde_json::from_str::<Value>(raw).unwrap_or(Value::Null),
        },
        J::Str(s) => Value::String(s.clone()),
        J::Arr(items) => Value::Array(items.iter().map(j_to_value).collect()),
        J::Obj(members) => Value::Object(members.iter().map(|(k, v)| (k.clone(), j_to_value(v))).collect()),
    }
}

/// At most 40 characters of a text, for a reason.
fn short_text(s: &str) -> String {
    let mut t: String = s.chars().take(40).collect();
    if s.chars().count() > 40 {
        t.push('…');
    }
    t
}

/// A computation failure forced by a test (contract 0.2, section 4), in
/// the thread that sets it, for the next computation only.
#[cfg(test)]
pub(crate) mod forced {
    use crate::num::CalcError;
    use std::cell::Cell;

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(crate) enum Failure {
        Budget,
        Internal,
        Panic,
    }

    thread_local! {
        static NEXT: Cell<Option<Failure>> = const { Cell::new(None) };
    }

    pub(crate) fn set(f: Option<Failure>) {
        NEXT.with(|n| n.set(f));
    }

    thread_local! {
        static VALIDATION_PANIC: Cell<bool> = const { Cell::new(false) };
    }

    /// The next validation (rule 1, after the text was read) panics.
    pub(crate) fn panic_in_validation(on: bool) {
        VALIDATION_PANIC.with(|n| n.set(on));
    }

    pub(crate) fn validation() {
        if VALIDATION_PANIC.with(|n| n.replace(false)) {
            panic!("forced by a test, in validation");
        }
    }

    pub(crate) fn apply() -> Result<(), CalcError> {
        match NEXT.with(|n| n.take()) {
            None => Ok(()),
            Some(Failure::Budget) => Err(CalcError::Budget("forced by a test".into())),
            Some(Failure::Internal) => Err(CalcError::Internal("forced by a test".into())),
            Some(Failure::Panic) => panic!("forced by a test"),
        }
    }
}
