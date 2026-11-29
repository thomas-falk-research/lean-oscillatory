// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! Strict JSON reading for certificates and the statement list (contract
//! 0.2, sections 1 and 5).
//!
//! The reader of this module decides on its own, without relying on
//! `serde_json`:
//! - the grammar of RFC 8259 (no `NaN`, `Infinity`, trailing commas,
//!   comments, single quotes, leading `+`, leading zeros, text after the
//!   value, a byte-order mark);
//! - strings: no raw control character; an escape `\uD800`–`\uDBFF` only
//!   when immediately followed by an escape `\uDC00`–`\uDFFF` (the pair is
//!   one scalar value), every other escape in `\uD800`–`\uDFFF` refused
//!   (section 1 of contract 0.2); raw bytes are valid UTF-8 because the
//!   input is a `&str`;
//! - nesting: the top-level value has depth 1, and an opening bracket at
//!   depth [`MAX_DEPTH`] + 1 stops the reader before any value is built
//!   for it (section 5);
//! - duplicate object keys, at every depth, are refused;
//! - numbers keep their literal spelling, so that `1`, `1.0` and `1e0` are
//!   told apart without any floating point.
//!
//! This reader alone decides whether a text is a JSON value under the
//! contract. A number of any size or form allowed by the grammar (`1e400`,
//! an integer of 5000 digits) is part of a JSON value: what a field
//! accepts is decided afterwards, on the literal token (a certificate:
//! rule 1; a statement list: [`integers_only`]). Up to the first round of
//! 0.3.0 the text was also read by `serde_json`, which refuses numbers
//! beyond the range of an `f64`, and that refusal made such a certificate
//! "not JSON", with `kind` null (contract 0.2, section 3, erratum). The
//! comparison with `serde_json` is now a test (`agrees_with_serde_json`),
//! not part of the decision.

use num_bigint::BigInt;
#[cfg(test)]
use serde_json::Value;
use std::collections::BTreeSet;

/// Deepest nesting accepted (contract 0.2, section 5).
pub(crate) const MAX_DEPTH: usize = 32;

/// A JSON value with numbers kept as written.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum J {
    Null,
    Bool(bool),
    /// The number's literal text.
    Num(String),
    Str(String),
    Arr(Vec<J>),
    /// Members in source order; keys are unique.
    Obj(Vec<(String, J)>),
}

impl J {
    pub(crate) fn get(&self, key: &str) -> Option<&J> {
        match self {
            J::Obj(kv) => kv.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    /// A short name of the JSON type, for messages.
    pub(crate) fn type_name(&self) -> &'static str {
        match self {
            J::Null => "null",
            J::Bool(_) => "a boolean",
            J::Num(_) => "a JSON number",
            J::Str(_) => "a string",
            J::Arr(_) => "an array",
            J::Obj(_) => "an object",
        }
    }
    /// The value of a JSON integer: a number written without fraction or
    /// exponent. `None` for anything else, including `1.0` and `1e0`.
    pub(crate) fn as_integer(&self) -> Option<BigInt> {
        match self {
            J::Num(raw) => {
                let digits = raw.strip_prefix('-').unwrap_or(raw);
                if digits.is_empty() || !digits.bytes().all(|c| c.is_ascii_digit()) {
                    return None;
                }
                BigInt::parse_bytes(raw.as_bytes(), 10)
            }
            _ => None,
        }
    }
}

/// The reader: a cursor over the text.
struct Reader<'a> {
    text: &'a str,
    b: &'a [u8],
    i: usize,
}

impl<'a> Reader<'a> {
    fn ws(&mut self) {
        while let Some(c) = self.b.get(self.i) {
            if matches!(c, b' ' | b'\t' | b'\n' | b'\r') {
                self.i += 1;
            } else {
                break;
            }
        }
    }

    fn expect(&mut self, c: u8) -> Result<(), String> {
        if self.b.get(self.i) == Some(&c) {
            self.i += 1;
            Ok(())
        } else {
            Err(format!("expected '{}' at byte {}", c as char, self.i))
        }
    }

    fn literal(&mut self, word: &str, value: J) -> Result<J, String> {
        if self.b[self.i..].starts_with(word.as_bytes()) {
            self.i += word.len();
            Ok(value)
        } else {
            Err(format!("unexpected token at byte {}", self.i))
        }
    }

    /// Four hexadecimal digits of a `\u` escape, as a UTF-16 code unit.
    fn hex4(&mut self) -> Result<u32, String> {
        let at = self.i;
        let digits = self
            .b
            .get(at..at + 4)
            .ok_or_else(|| format!("unterminated \\u escape at byte {at}"))?;
        let mut unit = 0u32;
        for &d in digits {
            let v = match d {
                b'0'..=b'9' => d - b'0',
                b'a'..=b'f' => d - b'a' + 10,
                b'A'..=b'F' => d - b'A' + 10,
                _ => return Err(format!("bad \\u escape at byte {at}")),
            };
            unit = unit * 16 + u32::from(v);
        }
        self.i += 4;
        Ok(unit)
    }

    /// One escape after a backslash (the backslash already consumed).
    fn escape(&mut self, out: &mut String) -> Result<(), String> {
        let at = self.i;
        let c = self
            .b
            .get(at)
            .copied()
            .ok_or_else(|| "unterminated escape".to_string())?;
        self.i += 1;
        let ch = match c {
            b'"' => '"',
            b'\\' => '\\',
            b'/' => '/',
            b'b' => '\u{8}',
            b'f' => '\u{c}',
            b'n' => '\n',
            b'r' => '\r',
            b't' => '\t',
            b'u' => {
                let unit = self.hex4()?;
                let scalar = match unit {
                    0xD800..=0xDBFF => {
                        // a high surrogate: valid only when immediately
                        // followed by an escaped low surrogate
                        if self.b.get(self.i..self.i + 2) != Some(b"\\u".as_slice()) {
                            return Err(format!(
                                "a lone high surrogate escape \\u{unit:04X} at byte {at} is not a Unicode scalar value"
                            ));
                        }
                        self.i += 2;
                        let low = self.hex4()?;
                        if !(0xDC00..=0xDFFF).contains(&low) {
                            return Err(format!(
                                "the high surrogate escape \\u{unit:04X} at byte {at} is not followed by a low surrogate escape"
                            ));
                        }
                        0x10000 + ((unit - 0xD800) << 10) + (low - 0xDC00)
                    }
                    0xDC00..=0xDFFF => {
                        return Err(format!(
                            "a lone low surrogate escape \\u{unit:04X} at byte {at} is not a Unicode scalar value"
                        ))
                    }
                    other => other,
                };
                char::from_u32(scalar).ok_or_else(|| format!("bad \\u escape at byte {at}"))?
            }
            _ => return Err(format!("bad escape at byte {at}")),
        };
        out.push(ch);
        Ok(())
    }

    fn string(&mut self) -> Result<String, String> {
        self.expect(b'"')?;
        let mut out = String::new();
        loop {
            let start = self.i;
            while let Some(&c) = self.b.get(self.i) {
                if c == b'"' || c == b'\\' || c < 0x20 {
                    break;
                }
                self.i += 1;
            }
            // the run ends at an ASCII byte or at the end of the text, so
            // it is a boundary of UTF-8 characters
            out.push_str(
                self.text
                    .get(start..self.i)
                    .ok_or_else(|| "string boundary".to_string())?,
            );
            match self.b.get(self.i) {
                None => return Err("unterminated string".into()),
                Some(b'"') => {
                    self.i += 1;
                    return Ok(out);
                }
                Some(b'\\') => {
                    self.i += 1;
                    self.escape(&mut out)?;
                }
                Some(_) => return Err(format!("a raw control character in a string at byte {}", self.i)),
            }
        }
    }

    fn digits(&mut self) -> usize {
        let start = self.i;
        while self.b.get(self.i).is_some_and(u8::is_ascii_digit) {
            self.i += 1;
        }
        self.i - start
    }

    /// A number token of RFC 8259, kept as written:
    /// `-? (0 | [1-9][0-9]*) (. [0-9]+)? ([eE] [+-]? [0-9]+)?`.
    fn number(&mut self) -> Result<J, String> {
        let start = self.i;
        let bad = || format!("not a JSON number at byte {start}");
        if self.b.get(self.i) == Some(&b'-') {
            self.i += 1;
        }
        match self.b.get(self.i) {
            Some(b'0') => {
                self.i += 1;
                if self.b.get(self.i).is_some_and(u8::is_ascii_digit) {
                    return Err(format!("a number with a leading zero at byte {start}"));
                }
            }
            Some(b'1'..=b'9') => {
                self.digits();
            }
            _ => return Err(bad()),
        }
        if self.b.get(self.i) == Some(&b'.') {
            self.i += 1;
            if self.digits() == 0 {
                return Err(bad());
            }
        }
        if matches!(self.b.get(self.i), Some(b'e' | b'E')) {
            self.i += 1;
            if matches!(self.b.get(self.i), Some(b'+' | b'-')) {
                self.i += 1;
            }
            if self.digits() == 0 {
                return Err(bad());
            }
        }
        let raw = self
            .text
            .get(start..self.i)
            .ok_or_else(|| "number boundary".to_string())?;
        Ok(J::Num(raw.to_string()))
    }

    /// A value of depth `depth` (the top-level value has depth 1). An
    /// opening bracket at a depth beyond [`MAX_DEPTH`] stops the reader
    /// before anything is built for it.
    fn value(&mut self, depth: usize) -> Result<J, String> {
        self.ws();
        match self.b.get(self.i).copied() {
            None => Err("unexpected end of text".into()),
            Some(b'{' | b'[') if depth > MAX_DEPTH => Err(format!(
                "nesting deeper than {MAX_DEPTH} levels at byte {}",
                self.i
            )),
            Some(b'{') => {
                self.i += 1;
                let mut members: Vec<(String, J)> = Vec::new();
                // the keys seen so far: a set, so that an object with very
                // many keys is read in time n log n, not n^2
                let mut seen: BTreeSet<String> = BTreeSet::new();
                self.ws();
                if self.b.get(self.i) == Some(&b'}') {
                    self.i += 1;
                    return Ok(J::Obj(members));
                }
                loop {
                    self.ws();
                    let key = self.string()?;
                    self.ws();
                    self.expect(b':')?;
                    let v = self.value(depth + 1)?;
                    if !seen.insert(key.clone()) {
                        return Err(format!("duplicate object key {key:?}"));
                    }
                    members.push((key, v));
                    self.ws();
                    match self.b.get(self.i) {
                        Some(b',') => self.i += 1,
                        Some(b'}') => {
                            self.i += 1;
                            return Ok(J::Obj(members));
                        }
                        _ => return Err(format!("expected ',' or '}}' at byte {}", self.i)),
                    }
                }
            }
            Some(b'[') => {
                self.i += 1;
                let mut items = Vec::new();
                self.ws();
                if self.b.get(self.i) == Some(&b']') {
                    self.i += 1;
                    return Ok(J::Arr(items));
                }
                loop {
                    items.push(self.value(depth + 1)?);
                    self.ws();
                    match self.b.get(self.i) {
                        Some(b',') => self.i += 1,
                        Some(b']') => {
                            self.i += 1;
                            return Ok(J::Arr(items));
                        }
                        _ => return Err(format!("expected ',' or ']' at byte {}", self.i)),
                    }
                }
            }
            Some(b'"') => Ok(J::Str(self.string()?)),
            Some(b't') => self.literal("true", J::Bool(true)),
            Some(b'f') => self.literal("false", J::Bool(false)),
            Some(b'n') => self.literal("null", J::Null),
            Some(b'-' | b'0'..=b'9') => self.number(),
            Some(_) => Err(format!("unexpected character at byte {}", self.i)),
        }
    }
}

/// Reads one JSON document with this module's reader alone.
fn read_own(text: &str) -> Result<J, String> {
    let mut r = Reader {
        text,
        b: text.as_bytes(),
        i: 0,
    };
    let j = r.value(1)?;
    r.ws();
    if r.i != r.b.len() {
        return Err(format!("text after the JSON value at byte {}", r.i));
    }
    Ok(j)
}

/// Both readings describe the same value (a test of this reader against
/// serde_json, on texts serde_json accepts).
#[cfg(test)]
fn agree(j: &J, v: &Value) -> bool {
    match (j, v) {
        (J::Null, Value::Null) => true,
        (J::Bool(a), Value::Bool(b)) => a == b,
        (J::Num(raw), Value::Number(n)) => {
            if let Some(i) = n.as_i64() {
                raw.parse::<i64>() == Ok(i)
            } else if let Some(u) = n.as_u64() {
                raw.parse::<u64>() == Ok(u)
            } else {
                true // a float in serde_json's reading; the literal text is what counts
            }
        }
        (J::Str(a), Value::String(b)) => a == b,
        (J::Arr(a), Value::Array(b)) => a.len() == b.len() && a.iter().zip(b).all(|(x, y)| agree(x, y)),
        (J::Obj(a), Value::Object(b)) => {
            a.len() == b.len() && a.iter().all(|(k, x)| b.get(k).is_some_and(|y| agree(x, y)))
        }
        _ => false,
    }
}

/// [`read_own`] for the tests of other modules.
#[cfg(test)]
pub(crate) fn read_own_for_tests(text: &str) -> Result<J, String> {
    read_own(text)
}

/// Reads one JSON document, strictly, with this module's reader.
pub(crate) fn parse(text: &str) -> Result<J, String> {
    parse_then(text, |_| Ok(()))
}

/// Most digits of a JSON integer (contract, section 2; for statement lists
/// contract 0.2, section 5).
pub(crate) const MAX_INTEGER_DIGITS: usize = 300;

/// Contract 0.2, section 5 ("Statement lists"): every JSON number anywhere
/// in a statement list is an integer of at most 300 digits written without
/// a fraction or an exponent. Decided on the literal token, by this module,
/// whatever `serde_json` would make of it.
pub(crate) fn integers_only(j: &J) -> Result<(), String> {
    match j {
        J::Num(raw) => {
            let digits = raw.strip_prefix('-').unwrap_or(raw);
            if !digits.bytes().all(|c| c.is_ascii_digit()) {
                return Err(format!(
                    "the number {:?} is not an integer written without a fraction or an exponent",
                    short(raw)
                ));
            }
            if digits.len() > MAX_INTEGER_DIGITS {
                return Err(format!(
                    "an integer of {} digits (at most {MAX_INTEGER_DIGITS})",
                    digits.len()
                ));
            }
            Ok(())
        }
        J::Arr(items) => items.iter().try_for_each(integers_only),
        J::Obj(members) => members.iter().try_for_each(|(_, v)| integers_only(v)),
        J::Null | J::Bool(_) | J::Str(_) => Ok(()),
    }
}

/// At most 40 characters of a token, for a message.
fn short(s: &str) -> String {
    let mut t: String = s.chars().take(40).collect();
    if s.chars().count() > 40 {
        t.push('…');
    }
    t
}

/// A statement list's JSON (contract 0.2, sections 1 and 5): as [`parse`],
/// and [`integers_only`] is applied to this module's reading, so a number
/// such as `1e400` makes the list unusable by the contract's rule, not by
/// the range of an `f64`.
pub(crate) fn parse_statement_list(text: &str) -> Result<J, String> {
    parse_then(text, integers_only)
}

fn parse_then(text: &str, rule: impl Fn(&J) -> Result<(), String>) -> Result<J, String> {
    let j = read_own(text).map_err(|e| format!("not valid JSON: {e}"))?;
    rule(&j)?;
    Ok(j)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers_keep_their_spelling() {
        let j =
            parse(r#"{"a": 1, "b": 1.0, "c": 1e0, "d": -0, "e": -12, "f": 123456789012345678901234567890}"#)
                .expect("valid");
        assert_eq!(j.get("a").and_then(J::as_integer), Some(BigInt::from(1)));
        assert_eq!(j.get("b").and_then(J::as_integer), None);
        assert_eq!(j.get("c").and_then(J::as_integer), None);
        assert_eq!(j.get("d").and_then(J::as_integer), Some(BigInt::from(0)));
        assert_eq!(j.get("e").and_then(J::as_integer), Some(BigInt::from(-12)));
        assert_eq!(
            j.get("f").and_then(J::as_integer).map(|v| v.to_string()),
            Some("123456789012345678901234567890".to_string())
        );
        assert_eq!(J::Str("1".into()).as_integer(), None);
        assert_eq!(J::Bool(true).as_integer(), None);
    }

    #[test]
    fn invalid_json_is_refused() {
        for text in [
            "",
            "{",
            "[1,]",
            "{\"a\":1,}",
            "NaN",
            "Infinity",
            "-Infinity",
            "{\"a\": NaN}",
            "{\"a\": Infinity}",
            "01",
            "1.",
            ".5",
            "+1",
            "{'a': 1}",
            "{\"a\": 1} x",
            "\"\\ud800\"",
            "[1 2]",
            "nul",
            "{\"a\" 1}",
            "\u{feff}{}",
        ] {
            assert!(parse(text).is_err(), "{text:?} must be refused");
        }
        // a number of any size is JSON (contract 0.2, section 3, erratum);
        // up to round 2 of 0.3.0 `{"a": 1e999}` was in the list above,
        // refused by serde_json's range of an f64
        for text in ["{\"a\": 1e999}", "1e400", "-1e-400", "[1.0, 2E+5]", &"9".repeat(5000)] {
            assert!(parse(text).is_ok(), "{text:.20}");
        }
    }

    /// The reader against serde_json: on every text serde_json accepts, the
    /// two readings agree; where serde_json refuses a text this reader
    /// accepts, the difference is a number beyond the range of an f64.
    #[test]
    fn agrees_with_serde_json() {
        let accepted = [
            r#"{"a": [1, -2, 3.5, 1e5, "x\u00e9\ud83d\ude00", true, false, null, {}], "b": {"c": -0}}"#,
            r#"[123456789012345678901234567890, 0.1, -7e-3]"#,
            r#""\n\t\"\\\/\b\f\r""#,
            r#"{"format": "oscint-statements 1", "statements": [{"label": "A", "name": "n", "commitment": "c"}]}"#,
        ];
        for text in accepted {
            let v: Value = serde_json::from_str(text).expect("serde_json reads it");
            assert!(agree(&parse(text).expect("this reader reads it"), &v), "{text}");
        }
        for text in ["1e400", "-1e400", r#"{"n": 1e999}"#] {
            assert!(serde_json::from_str::<Value>(text).is_err(), "{text}");
            assert!(parse(text).is_ok(), "{text}");
        }
        let long = "9".repeat(5000);
        assert!(serde_json::from_str::<Value>(&long).is_err());
        assert!(parse(&long).is_ok());
    }

    #[test]
    fn duplicate_keys_are_refused() {
        assert!(parse(r#"{"a": 1, "a": 2}"#).is_err());
        assert!(parse(r#"{"a": 1, "\u0061": 2}"#).is_err());
        assert!(parse(r#"{"x": {"k": 1, "k": 1}}"#).is_err());
        assert!(parse(r#"[{"k": null, "k": null}]"#).is_err());
        assert!(parse(r#"{"a": 1, "A": 2}"#).is_ok());
    }

    #[test]
    fn structure_is_preserved() {
        let j = parse(" { \"s\" : \"a\\n\\\"\\u00e9\\\\\" , \"l\" : [ true , false , null , [ ] , { } ] } ")
            .expect("valid");
        assert_eq!(j.get("s"), Some(&J::Str("a\n\"é\\".into())));
        assert_eq!(
            j.get("l"),
            Some(&J::Arr(vec![
                J::Bool(true),
                J::Bool(false),
                J::Null,
                J::Arr(vec![]),
                J::Obj(vec![])
            ]))
        );
        // deep nesting is refused by this module's reader (depth 32)
        let deep = format!("{}{}", "[".repeat(500), "]".repeat(500));
        assert!(parse(&deep).is_err());
    }

    /// Contract 0.2, section 1: the reader of this module refuses every
    /// escape in D800-DFFF that is not a high surrogate immediately
    /// followed by a low one, on its own (`read_own`, without serde_json).
    #[test]
    fn surrogate_escapes_are_decided_by_this_reader() {
        let refused = [
            r#""\ud800""#,
            r#""\uD800""#,
            r#""\udbff""#,
            r#""\udc00""#,
            r#""\uDFFF""#,
            r#""a\ud800b""#,
            r#""\ud800A""#,
            r#""\ud800\n""#,
            r#""\ud800\u0041""#,
            r#""\ud800\ud800""#,
            r#""\udc00\ud800""#,
            r#""\ud800\""#,
            r#""\ud800\u""#,
            r#""\ud800\udc0""#,
            r#""\ud83d""#,
            r#""\ude00""#,
            r#"{"\ud800": 1}"#,
            r#"{"a": ["x", {"b": "\udfff"}]}"#,
        ];
        for text in refused {
            let err = read_own(text).expect_err(text);
            assert!(
                err.contains("surrogate") || err.contains("escape") || err.contains("unterminated"),
                "{text}: {err}"
            );
            assert!(parse(text).is_err(), "{text}");
        }
        // which of them serde_json refuses as well is recorded, not relied on
        for text in [r#""\ud800""#, r#""\udc00""#, r#""\ud800\u0041""#] {
            assert!(serde_json::from_str::<Value>(text).is_err(), "{text}");
        }
        let accepted = [
            (r#""\ud83d\ude00""#, "\u{1F600}"),
            (r#""\uD83D\uDE00""#, "\u{1F600}"),
            (r#""\ud800\udc00""#, "\u{10000}"),
            (r#""\udbff\udfff""#, "\u{10FFFF}"),
            (r#""\ud7ff""#, "\u{D7FF}"),
            (r#""\ue000""#, "\u{E000}"),
            (r#""x\ud83d\ude00y""#, "x\u{1F600}y"),
            (r#""\u0000""#, "\u{0}"),
        ];
        for (text, want) in accepted {
            assert_eq!(read_own(text), Ok(J::Str(want.to_string())), "{text}");
            assert_eq!(parse(text), Ok(J::Str(want.to_string())), "{text}");
        }
    }

    /// Contract 0.2, section 5: depth 32 is read, an opening bracket at
    /// depth 33 stops the reader before anything is built for it.
    #[test]
    fn nesting_depth_32_is_read_and_33_is_refused() {
        let arrays = |n: usize| format!("{}{}", "[".repeat(n), "]".repeat(n));
        let objects = |n: usize| format!("{}1{}", "{\"a\":".repeat(n), "}".repeat(n));
        let mixed = |n: usize| {
            let mut open = String::new();
            let mut close = String::new();
            for i in 0..n {
                if i % 2 == 0 {
                    open.push('[');
                    close.insert(0, ']');
                } else {
                    open.push_str("{\"k\": ");
                    close.insert(0, '}');
                }
            }
            format!("{open}1{close}")
        };
        for make in [&arrays as &dyn Fn(usize) -> String, &objects, &mixed] {
            for n in [1, 2, 31, 32] {
                assert!(read_own(&make(n)).is_ok(), "depth {n}");
                assert!(parse(&make(n)).is_ok(), "depth {n}");
            }
            for n in [33, 34, 100, 100_000] {
                let err = read_own(&make(n)).expect_err("too deep");
                assert!(err.contains("nesting deeper than 32"), "{n}: {err}");
                assert!(parse(&make(n)).is_err());
            }
        }
        // scalars inside a value of depth 32 add nothing
        let full = format!("{}1, \"s\", null, true{}", "[".repeat(32), "]".repeat(32));
        assert!(parse(&full).is_ok());
        // the reader stops at the 33rd bracket: what follows it is never
        // looked at (an unterminated text gives the depth error, not an
        // end-of-text error), and the error names the byte of that bracket
        let err = read_own(&"[".repeat(33)).expect_err("too deep");
        assert_eq!(err, "nesting deeper than 32 levels at byte 32");
        let err = read_own(&format!("{}{}", "[".repeat(33), "\"\\ud800")).expect_err("too deep");
        assert!(err.contains("nesting deeper than 32"), "{err}");
    }

    /// The grammar of numbers is this reader's own.
    #[test]
    fn number_grammar_is_this_readers_own() {
        for text in ["0", "-0", "1", "-12", "1.5", "1e5", "1E+5", "1e-5", "-0.0e0", "123456789012345678901234567890"] {
            assert_eq!(read_own(text), Ok(J::Num(text.to_string())), "{text}");
        }
        for text in ["01", "-01", "+1", "1.", ".5", "1e", "1e+", "--1", "-", "0x10", "1.e5", "NaN", "Infinity", "-Infinity", "1_000"] {
            assert!(read_own(text).is_err(), "{text}");
        }
        // raw control characters inside a string are refused, escaped ones read
        assert!(read_own("\"a\u{1}b\"").is_err());
        assert!(read_own("\"a\nb\"").is_err());
        assert_eq!(read_own(r#""a\nb""#), Ok(J::Str("a\nb".into())));
        assert!(read_own(r#""\x41""#).is_err());
        assert!(read_own(r#""\u12G4""#).is_err());
    }
}
