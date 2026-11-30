// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! The acceptance manifest (format `oscint-acceptance/1`) as the checker
//! reads it: contract 0.3, revision 1, section 2, steps 3 to 8, and
//! section 3. Private to the crate: the only way in is
//! [`crate::PinnedAcceptance::from_bytes`].
//!
//! The checker does not verify the manifest's evidence (git objects,
//! replay records, reviews, stamps): that is the producer's check, and the
//! pinned SHA-256 vouches for its result (section 3). What is checked here
//! is the form of the manifest (strict, any defect anywhere is an error)
//! and its agreement with the pinned statement list.

use crate::check::StatementList;
use crate::json::{self, J};
use crate::sha256::sha256_hex;
use std::collections::BTreeSet;

/// The format of the manifest (contract 0.3, section 3).
pub(crate) const ACCEPTANCE_FORMAT: &str = "oscint-acceptance/1";

/// Most bytes of an acceptance manifest (contract 0.3, section 2, step 4):
/// 8 MiB. At most this many plus one are read.
pub(crate) const MAX_ACCEPTANCE_BYTES: usize = 8 << 20;

/// Fewest and most entries of a manifest (section 3).
const ENTRIES: std::ops::RangeInclusive<usize> = 1..=4096;
/// Fewest and most reviews of an entry (section 3).
const REVIEWS: std::ops::RangeInclusive<usize> = 1..=32;
/// Longest `label`, in Unicode scalar values (section 3).
const MAX_LABEL_CHARS: usize = 128;
/// Longest `name` and `proved_by`, in Unicode scalar values (section 3).
const MAX_TEXT_CHARS: usize = 1024;
/// Longest path, in characters (section 3).
const MAX_PATH_CHARS: usize = 1024;

const TOP_MEMBERS: [&str; 4] = ["format", "subject_commit", "registry_sha256", "entries"];
const ENTRY_MEMBERS: [&str; 9] = [
    "label",
    "name",
    "proved_by",
    "commitment",
    "record_sha256",
    "log_sha256",
    "replay_commit",
    "record_path",
    "reviews",
];
const REVIEW_MEMBERS: [&str; 3] = ["path", "sha256", "stamp"];
/// The second component a stamp path must not have (section 3).
const NOT_A_STAMP: [&str; 3] = ["roots", "pins.txt", "statements.json"];

/// Why an acceptance manifest cannot be used: a transport error, never a
/// verdict (contract 0.3, section 2). The command line answers with exit
/// code 3, a message on standard error and nothing on standard output.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum AcceptanceError {
    /// Step 2: the manifest and its expected SHA-256 were not given both or
    /// neither (the command line's `--acceptance` and
    /// `--expect-acceptance-sha256`).
    OptionPair,
    /// Step 3, and the refusal of every entry point: an acceptance manifest
    /// was given with a statement list that is not pinned (no expected
    /// SHA-256 was given for it and matched).
    RegistryNotPinned,
    /// Step 4: the manifest could not be read (the I/O error's message).
    Read(String),
    /// Step 4: the manifest is longer than `limit` bytes (8 MiB); it was not
    /// read further, hashed or parsed.
    TooLarge {
        /// The limit, 8388608.
        limit: usize,
    },
    /// Step 5: the expected SHA-256 is not 64 hexadecimal digits, or the
    /// manifest's bytes do not have it.
    Digest(String),
    /// Step 6: the manifest does not parse, or does not have exactly the
    /// schema of section 3 (the first defect found).
    Schema(String),
    /// Step 7: the manifest's `registry_sha256` is not the SHA-256 of the
    /// statement list given.
    Registry {
        /// The manifest's `registry_sha256`.
        manifest: String,
        /// The SHA-256 of the statement list given.
        statements: String,
    },
    /// Step 8: an entry does not match the statement list (its label is not
    /// in the list, or its name, commitment or `proved_by` differ from the
    /// row's, or the row has no `proved_by`).
    Entry(String),
    /// Step 9: an acceptance manifest or the requirement of format 0.3 was
    /// given, and the certificate does not parse to format
    /// `oscint-certificate/0.3`. No verdict is given.
    Format,
    /// The refusal of every entry point (contract 0.3, section 2, "API"):
    /// the acceptance was checked against a statement list other than the
    /// registry it is used with. Not named by the contract (see the README).
    RegistryMismatch {
        /// The SHA-256 of the list the acceptance was checked against.
        acceptance: String,
        /// The SHA-256 of the registry it was used with.
        registry: String,
    },
}

impl std::fmt::Display for AcceptanceError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            AcceptanceError::OptionPair => f.write_str(
                "the acceptance manifest and its expected SHA-256 must be given together \
                 (--acceptance and --expect-acceptance-sha256: both or neither)",
            ),
            AcceptanceError::RegistryNotPinned => f.write_str(
                "an acceptance manifest needs a pinned statement list: the expected SHA-256 of the \
                 statement list (--expect-statements-sha256) must be given",
            ),
            AcceptanceError::Read(m) => write!(f, "cannot read the acceptance manifest: {m}"),
            AcceptanceError::TooLarge { limit } => write!(
                f,
                "the acceptance manifest is longer than {limit} bytes; it was not read further"
            ),
            AcceptanceError::Digest(m) => f.write_str(m),
            AcceptanceError::Schema(m) => write!(f, "the acceptance manifest is not usable: {m}"),
            AcceptanceError::Registry { manifest, statements } => write!(
                f,
                "the acceptance manifest is for the statement list with SHA-256 {manifest}, \
                 not for the one given ({statements})"
            ),
            AcceptanceError::Entry(m) => {
                write!(
                    f,
                    "the acceptance manifest does not match the statement list: {m}"
                )
            }
            AcceptanceError::Format => f.write_str(
                "an acceptance manifest or --require-format 0.3 was given, and the certificate is \
                 not of format oscint-certificate/0.3: no verdict (contract 0.3, section 2, step 9)",
            ),
            AcceptanceError::RegistryMismatch { acceptance, registry } => write!(
                f,
                "the acceptance was checked against the statement list with SHA-256 {acceptance}, \
                 not against the registry given ({registry})"
            ),
        }
    }
}

impl std::error::Error for AcceptanceError {}

/// One entry of a manifest, as far as the checker uses it: the tuple of
/// section 4.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct AcceptedEntry {
    pub(crate) label: String,
    pub(crate) name: String,
    pub(crate) commitment: String,
    pub(crate) proved_by: String,
}

/// A manifest that passed steps 3 to 8 against a pinned statement list.
#[derive(Debug, Clone)]
pub(crate) struct AcceptanceTable {
    /// SHA-256 of the manifest's raw bytes, lower-case hexadecimal.
    pub(crate) sha256: String,
    /// The manifest's `subject_commit`.
    pub(crate) subject_commit: String,
    /// The SHA-256 of the statement list it was checked against (equal to
    /// the manifest's `registry_sha256`).
    pub(crate) registry_sha256: String,
    pub(crate) entries: Vec<AcceptedEntry>,
}

impl AcceptanceTable {
    /// The manifest lists this tuple (contract 0.3, section 4): label, name,
    /// commitment and `proved_by` all equal, code point by code point.
    pub(crate) fn lists(&self, label: &str, name: &str, commitment: &str, proved_by: Option<&str>) -> bool {
        let Some(proved_by) = proved_by else {
            return false;
        };
        self.entries.iter().any(|e| {
            e.label == label && e.name == name && e.commitment == commitment && e.proved_by == proved_by
        })
    }
}

/// Steps 3 to 8 of contract 0.3, section 2, in that order, on the manifest's
/// raw bytes, against `list`.
pub(crate) fn read_acceptance(
    raw: &[u8],
    expected_sha256: &str,
    list: &StatementList,
) -> Result<AcceptanceTable, AcceptanceError> {
    // step 3: the statement list is pinned
    if !list.pinned {
        return Err(AcceptanceError::RegistryNotPinned);
    }
    // step 4: the bound (bytes in memory are measured before anything else)
    if raw.len() > MAX_ACCEPTANCE_BYTES {
        return Err(AcceptanceError::TooLarge {
            limit: MAX_ACCEPTANCE_BYTES,
        });
    }
    // step 5: the expected SHA-256, then the digest of the raw bytes
    if expected_sha256.len() != 64 || !expected_sha256.bytes().all(|c| c.is_ascii_hexdigit()) {
        return Err(AcceptanceError::Digest(
            "the expected SHA-256 of the acceptance manifest must be exactly 64 hexadecimal digits".into(),
        ));
    }
    let sha256 = sha256_hex(raw);
    if !expected_sha256.eq_ignore_ascii_case(&sha256) {
        return Err(AcceptanceError::Digest(format!(
            "the acceptance manifest has SHA-256 {sha256}, not the expected {}",
            expected_sha256.to_ascii_lowercase()
        )));
    }
    // step 6: parse and schema
    let manifest = parse_manifest(raw).map_err(AcceptanceError::Schema)?;
    // step 7: the manifest is for this statement list
    if manifest.registry_sha256 != list.sha256 {
        return Err(AcceptanceError::Registry {
            manifest: manifest.registry_sha256,
            statements: list.sha256.clone(),
        });
    }
    // step 8: every entry matches its row
    for e in &manifest.entries {
        let Some(row) = list.find(&e.label) else {
            return Err(AcceptanceError::Entry(format!(
                "the label {:?} is not in the statement list",
                e.label
            )));
        };
        let Some(row_proved_by) = row.proved_by.as_deref() else {
            return Err(AcceptanceError::Entry(format!(
                "statement {:?} has no proved_by in the statement list",
                e.label
            )));
        };
        for (what, ours, theirs) in [
            ("name", e.name.as_str(), row.name.as_str()),
            ("commitment", e.commitment.as_str(), row.commitment.as_str()),
            ("proved_by", e.proved_by.as_str(), row_proved_by),
        ] {
            if ours != theirs {
                return Err(AcceptanceError::Entry(format!(
                    "the {what} of entry {:?} is not the statement list's",
                    e.label
                )));
            }
        }
    }
    Ok(AcceptanceTable {
        sha256,
        subject_commit: manifest.subject_commit,
        registry_sha256: list.sha256.clone(),
        entries: manifest.entries,
    })
}

/// What step 6 reads from a manifest.
struct Manifest {
    subject_commit: String,
    registry_sha256: String,
    entries: Vec<AcceptedEntry>,
}

/// Step 6: the manifest parses (contract 0.3, section 1's definition) and has
/// exactly the schema of section 3. The message names the first defect.
fn parse_manifest(raw: &[u8]) -> Result<Manifest, String> {
    // the reader refuses a byte-order mark too; this names it
    if raw.starts_with(b"\xEF\xBB\xBF") {
        return Err("the manifest starts with a byte-order mark (UTF-8 without one is required)".into());
    }
    let text = std::str::from_utf8(raw).map_err(|_| "the manifest is not UTF-8".to_string())?;
    let j = json::parse(text).map_err(|e| format!("the manifest does not parse: {e}"))?;
    only_strings_arrays_objects(&j, "the manifest")?;
    let top = members(&j, &TOP_MEMBERS, "the manifest")?;
    let format = string(top[0], "format")?;
    if format != ACCEPTANCE_FORMAT {
        return Err(format!(
            "format is {:?}, not {ACCEPTANCE_FORMAT:?}",
            short(format)
        ));
    }
    let subject_commit = lower_hex(top[1], 40, "subject_commit")?;
    let registry_sha256 = lower_hex(top[2], 64, "registry_sha256")?;
    let J::Arr(items) = top[3] else {
        return Err("entries is not an array".into());
    };
    if !ENTRIES.contains(&items.len()) {
        return Err(format!(
            "entries has {} entries; a manifest has 1 to 4096",
            items.len()
        ));
    }
    let mut labels: BTreeSet<&str> = BTreeSet::new();
    let mut entries = Vec::with_capacity(items.len());
    for (i, item) in items.iter().enumerate() {
        let w = format!("entries[{i}]");
        let m = members(item, &ENTRY_MEMBERS, &w)?;
        let label = text_of(m[0], 1, MAX_LABEL_CHARS, &format!("{w}.label"))?;
        let name = text_of(m[1], 1, MAX_TEXT_CHARS, &format!("{w}.name"))?;
        let proved_by = text_of(m[2], 1, MAX_TEXT_CHARS, &format!("{w}.proved_by"))?;
        let commitment = lower_hex(m[3], 64, &format!("{w}.commitment"))?;
        lower_hex(m[4], 64, &format!("{w}.record_sha256"))?;
        lower_hex(m[5], 64, &format!("{w}.log_sha256"))?;
        lower_hex(m[6], 40, &format!("{w}.replay_commit"))?;
        path_under(string(m[7], &format!("{w}.record_path"))?, &["docs", "replay"])
            .map_err(|e| format!("{w}.record_path is not a path under docs/replay: {e}"))?;
        let J::Arr(reviews) = m[8] else {
            return Err(format!("{w}.reviews is not an array"));
        };
        if !REVIEWS.contains(&reviews.len()) {
            return Err(format!(
                "{w}.reviews has {} reviews; an entry has 1 to 32",
                reviews.len()
            ));
        }
        let mut paths: BTreeSet<&str> = BTreeSet::new();
        for (k, review) in reviews.iter().enumerate() {
            let rw = format!("{w}.reviews[{k}]");
            let r = members(review, &REVIEW_MEMBERS, &rw)?;
            let path = string(r[0], &format!("{rw}.path"))?;
            path_under(path, &["review"])
                .map_err(|e| format!("{rw}.path is not a path under review: {e}"))?;
            lower_hex(r[1], 64, &format!("{rw}.sha256"))?;
            stamp_path(string(r[2], &format!("{rw}.stamp"))?)
                .map_err(|e| format!("{rw}.stamp is not a stamp path: {e}"))?;
            if !paths.insert(path) {
                return Err(format!(
                    "{w}.reviews: the review path {:?} is listed twice",
                    short(path)
                ));
            }
        }
        if !labels.insert(label) {
            return Err(format!("the label {:?} is listed twice", short(label)));
        }
        entries.push(AcceptedEntry {
            label: label.to_string(),
            name: name.to_string(),
            commitment: commitment.to_string(),
            proved_by: proved_by.to_string(),
        });
    }
    Ok(Manifest {
        subject_commit: subject_commit.to_string(),
        registry_sha256: registry_sha256.to_string(),
        entries,
    })
}

/// Section 3: nothing but strings, arrays and objects; a number, `true`,
/// `false` or `null` anywhere is a defect.
fn only_strings_arrays_objects(j: &J, at: &str) -> Result<(), String> {
    match j {
        J::Str(_) => Ok(()),
        J::Arr(items) => items
            .iter()
            .enumerate()
            .try_for_each(|(i, v)| only_strings_arrays_objects(v, &format!("{at}[{i}]"))),
        J::Obj(m) => m
            .iter()
            .try_for_each(|(k, v)| only_strings_arrays_objects(v, &format!("{at}.{}", short(k)))),
        J::Num(_) | J::Bool(_) | J::Null => Err(format!(
            "{at} is {}; a manifest holds only strings, arrays and objects",
            j.type_name()
        )),
    }
}

/// The values of an object with exactly the members `keys`, in that order.
fn members<'a>(j: &'a J, keys: &[&str], what: &str) -> Result<Vec<&'a J>, String> {
    let J::Obj(m) = j else {
        return Err(format!("{what} is {}, not an object", j.type_name()));
    };
    if let Some((extra, _)) = m.iter().find(|(k, _)| !keys.contains(&k.as_str())) {
        return Err(format!("{what} has the unexpected member {:?}", short(extra)));
    }
    keys.iter()
        .map(|k| j.get(k).ok_or_else(|| format!("{what} has no member {k:?}")))
        .collect()
}

fn string<'a>(j: &'a J, what: &str) -> Result<&'a str, String> {
    match j {
        J::Str(s) => Ok(s),
        other => Err(format!("{what} is {}, not a string", other.type_name())),
    }
}

/// A string of `min` to `max` Unicode scalar values.
fn text_of<'a>(j: &'a J, min: usize, max: usize, what: &str) -> Result<&'a str, String> {
    let s = string(j, what)?;
    let n = s.chars().count();
    if n < min || n > max {
        return Err(format!("{what} has {n} characters; it must have {min} to {max}"));
    }
    Ok(s)
}

/// Exactly `len` characters `[0-9a-f]` (upper case is a defect).
fn lower_hex<'a>(j: &'a J, len: usize, what: &str) -> Result<&'a str, String> {
    let s = string(j, what)?;
    if s.len() != len || !s.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(format!("{what} is not {len} lower-case hexadecimal digits"));
    }
    Ok(s)
}

/// A path under `top` (section 3): at most 1024 characters, all ASCII;
/// every component (split at `/`) matches `[A-Za-z0-9._+-]+` and is
/// neither `.` nor `..`; the first components are `top`, and at least one
/// component follows them.
fn path_under(path: &str, top: &[&str]) -> Result<(), String> {
    if !path.is_ascii() {
        return Err("a character that is not ASCII".into());
    }
    if path.len() > MAX_PATH_CHARS {
        return Err(format!("{} characters (at most {MAX_PATH_CHARS})", path.len()));
    }
    let components: Vec<&str> = path.split('/').collect();
    for c in &components {
        if c.is_empty() {
            return Err("an empty component".into());
        }
        if !c
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'+' | b'-'))
        {
            return Err(format!(
                "the component {:?} has a character outside [A-Za-z0-9._+-]",
                short(c)
            ));
        }
        if *c == "." || *c == ".." {
            return Err(format!("the component {c:?}"));
        }
    }
    if components.len() <= top.len() || components[..top.len()] != *top {
        return Err(format!(
            "it does not start with {:?} followed by at least one component",
            top.join("/")
        ));
    }
    Ok(())
}

/// A stamp path (section 3): a path under `stamps` with exactly two
/// components, the second not `roots`, `pins.txt` or `statements.json`.
fn stamp_path(path: &str) -> Result<(), String> {
    path_under(path, &["stamps"])?;
    let components: Vec<&str> = path.split('/').collect();
    if components.len() != 2 {
        return Err(format!(
            "{} components (a stamp path has exactly two)",
            components.len()
        ));
    }
    if NOT_A_STAMP.contains(&components[1]) {
        return Err(format!("stamps/{} is not a stamp", components[1]));
    }
    Ok(())
}

/// At most 40 characters of a text, for a message.
fn short(s: &str) -> String {
    let mut t: String = s.chars().take(40).collect();
    if s.chars().count() > 40 {
        t.push('…');
    }
    t
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths_under_a_top() {
        let replay = ["docs", "replay"];
        for good in [
            "docs/replay/a",
            "docs/replay/a/b.txt",
            "docs/replay/A-Z_0.9+x",
            "docs/replay/...",
        ] {
            assert_eq!(path_under(good, &replay), Ok(()), "{good}");
        }
        for bad in [
            "",
            "docs",
            "docs/replay",
            "docs/replay/",
            "/docs/replay/a",
            "docs//replay/a",
            "docs/replay/./a",
            "docs/replay/../a",
            "docs/replay/a b",
            "docs/replay/a\\b",
            "docs/replay/a:b",
            "docs/replay/\u{e9}",
            "docs/replay/a\n",
            "docs/replay/a\0",
            "docs/other/a",
            "replay/docs/a",
            "Docs/replay/a",
        ] {
            assert!(path_under(bad, &replay).is_err(), "{bad:?}");
        }
        let long = format!("docs/replay/{}", "x".repeat(MAX_PATH_CHARS - 12));
        assert_eq!(long.len(), MAX_PATH_CHARS);
        assert_eq!(path_under(&long, &replay), Ok(()));
        assert!(path_under(&format!("{long}x"), &replay).is_err());
        assert_eq!(path_under("review/x.md", &["review"]), Ok(()));
        assert!(path_under("review", &["review"]).is_err());
        assert!(path_under("reviews/x.md", &["review"]).is_err());
    }

    #[test]
    fn stamp_paths() {
        assert_eq!(stamp_path("stamps/20261130T015014Z-4e8624a6180c"), Ok(()));
        assert_eq!(stamp_path("stamps/roots.txt"), Ok(()));
        for bad in [
            "stamps",
            "stamps/a/b",
            "stamps/roots",
            "stamps/pins.txt",
            "stamps/statements.json",
            "stamp/a",
            "stamps/.",
            "stamps/..",
        ] {
            assert!(stamp_path(bad).is_err(), "{bad}");
        }
    }
}
