// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! The residual evaluator, specification version 0: a **development only** backend
//! (`docs/dev/residual-evaluator-spec.md`).
//!
//! A calculator. For a Hermitian finite-range hopping on `Z^d` with Gaussian-rational coefficients, a rational
//! time, a finitely supported datum and a polynomial-in-time candidate, [`evaluate`] computes the exact residual of
//! the candidate in `u' = iHu` and a few exact rational numbers derived from it. It issues no verdict, no
//! certificate and no certificate kind, it is not part of the certificate contract, and none of its numbers may be
//! reported as a proved or certified bound: the reading of the two radii as error bounds is a paper derivation
//! that is not machine-checked.
//!
//! The module shares nothing with the certificate checker of this crate except the pinned big-number dependency.
//! Its JSON reader is its own, because the lexical rules of the specification (integer tokens only, at most 300
//! digits, depth at most 32, input as bytes) are not those of the certificate reader in `json.rs`. All arithmetic
//! is exact, on arbitrary-size integers; there is no floating point anywhere, the integer square root included.

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::io::Read;

/// The byte cap of the input (1 MiB). An input of exactly this many bytes is accepted.
pub const MAX_INPUT_BYTES: usize = 1_048_576;

const MAX_DEPTH: usize = 32;
const MAX_INT_DIGITS: usize = 300;
const MAX_D: usize = 4;
const MAX_DIGITS: u32 = 60;
const MAX_HOPS: usize = 64;
const MAX_DEGREE: usize = 64;
const MAX_DATUM: usize = 2048;
const MAX_CANDIDATE: usize = 2048;
const MAX_SITE_BOUND: u64 = 32768;
const MAX_SITE_COORD: i64 = 1_000_000;
const MAX_OFFSET_COORD: i64 = 1000;
const MAX_NUMERAL_CHARS: usize = 200;
const MAX_NUMERAL_BITS: u64 = 256;

const INPUT_FORMAT: &str = "oscint-residual-input/0";

/// The closed set of error classes of the specification (section 3). The evaluator has no other outcome than
/// an output line or one of these; none of them is a verdict.
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ResidualError {
    /// `input-syntax`: the bytes are not a JSON text of the accepted subset.
    InputSyntax,
    /// `input-schema`: the JSON value does not have the required shape.
    InputSchema,
    /// `input-range`: `d < 0`, `digits < 0`, or no coefficient.
    InputRange,
    /// `input-duplicate`: a repeated offset or site.
    InputDuplicate,
    /// `input-not-hermitian`: the hop list is not Hermitian.
    InputNotHermitian,
    /// `resource-limit`: a cap is exceeded; says nothing about the input's correctness.
    ResourceLimit,
    /// `transport`: the input could not be read.
    Transport,
    /// `usage`: wrong command line.
    Usage,
    /// `internal`: a defect or an exhausted resource of the implementation itself.
    Internal,
}

impl ResidualError {
    /// The stable class identifier of the specification.
    #[must_use]
    pub const fn class(self) -> &'static str {
        match self {
            ResidualError::InputSyntax => "input-syntax",
            ResidualError::InputSchema => "input-schema",
            ResidualError::InputRange => "input-range",
            ResidualError::InputDuplicate => "input-duplicate",
            ResidualError::InputNotHermitian => "input-not-hermitian",
            ResidualError::ResourceLimit => "resource-limit",
            ResidualError::Transport => "transport",
            ResidualError::Usage => "usage",
            ResidualError::Internal => "internal",
        }
    }

    /// The exit code of the class: 1 input error, 2 over a cap, 3 transport or usage, 4 internal.
    #[must_use]
    pub const fn exit_code(self) -> u8 {
        match self {
            ResidualError::InputSyntax
            | ResidualError::InputSchema
            | ResidualError::InputRange
            | ResidualError::InputDuplicate
            | ResidualError::InputNotHermitian => 1,
            ResidualError::ResourceLimit => 2,
            ResidualError::Transport | ResidualError::Usage => 3,
            ResidualError::Internal => 4,
        }
    }

    /// The line written to standard output for the six input classes (with its line feed); `None` for
    /// `transport`, `usage` and `internal`, which write nothing there.
    #[must_use]
    pub fn error_line(self) -> Option<String> {
        match self {
            ResidualError::Transport | ResidualError::Usage | ResidualError::Internal => None,
            _ => Some(format!(
                "{{\"format\":\"oscint-residual-error/0\",\"error\":\"{}\"}}\n",
                self.class()
            )),
        }
    }
}

impl fmt::Display for ResidualError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let meaning = match self {
            ResidualError::InputSyntax => "the bytes are not a JSON text of the accepted subset",
            ResidualError::InputSchema => "the JSON value does not have the required shape",
            ResidualError::InputRange => "d < 0, digits < 0, or no coefficient",
            ResidualError::InputDuplicate => "a repeated offset or site",
            ResidualError::InputNotHermitian => "the hop list is not Hermitian",
            ResidualError::ResourceLimit => "a resource cap is exceeded",
            ResidualError::Transport => "the input could not be read",
            ResidualError::Usage => "wrong command line",
            ResidualError::Internal => "internal failure of the evaluator",
        };
        write!(f, "{}: {}", self.class(), meaning)
    }
}

impl std::error::Error for ResidualError {}

type Res<T> = Result<T, ResidualError>;

/// Reads the input from `source`: at most [`MAX_INPUT_BYTES`] + 1 bytes are read. A failed read is
/// `transport`; an input above the cap is `resource-limit`, decided before any parsing.
pub fn read_input<R: Read>(source: R) -> Result<Vec<u8>, ResidualError> {
    let mut buf = Vec::new();
    let limit = u64::try_from(MAX_INPUT_BYTES).map_err(|_| ResidualError::Internal)?;
    let limit = limit.checked_add(1).ok_or(ResidualError::Internal)?;
    source
        .take(limit)
        .read_to_end(&mut buf)
        .map_err(|_| ResidualError::Transport)?;
    if buf.len() > MAX_INPUT_BYTES {
        return Err(ResidualError::ResourceLimit);
    }
    Ok(buf)
}

/// Evaluates one input (the whole byte string). On success the result is the output line of section 6 of the
/// specification, line feed included; otherwise the error class. Development only: the line is no verdict and
/// no certificate.
pub fn evaluate(input: &[u8]) -> Result<String, ResidualError> {
    if input.len() > MAX_INPUT_BYTES {
        return Err(ResidualError::ResourceLimit);
    }
    let json = parse_text(input)?;
    let raw = shape(&json)?;
    check_range(&raw)?;
    check_tuple_lengths(&raw)?;
    let problem = apply_caps(&raw)?;
    let checked = check_duplicates_and_hermitian(problem)?;
    compute(&checked)
}

// ---------------------------------------------------------------------------------------------------------
// Step 2: the JSON subset (section 2.1).
// ---------------------------------------------------------------------------------------------------------

enum Json {
    Null,
    Bool,
    Int(BigInt),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

const SYNTAX: ResidualError = ResidualError::InputSyntax;

fn parse_text(bytes: &[u8]) -> Res<Json> {
    if std::str::from_utf8(bytes).is_err() {
        return Err(SYNTAX);
    }
    let mut reader = Reader { bytes, pos: 0 };
    reader.skip_ws();
    let value = reader.value(1)?;
    reader.skip_ws();
    if reader.pos != bytes.len() {
        return Err(SYNTAX);
    }
    Ok(value)
}

impl Reader<'_> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn next(&mut self) -> Res<u8> {
        let byte = self.peek().ok_or(SYNTAX)?;
        self.pos += 1;
        Ok(byte)
    }

    fn expect(&mut self, byte: u8) -> Res<()> {
        if self.next()? == byte {
            Ok(())
        } else {
            Err(SYNTAX)
        }
    }

    fn skip_ws(&mut self) {
        while let Some(b' ' | b'\t' | b'\n' | b'\r') = self.peek() {
            self.pos += 1;
        }
    }

    fn literal(&mut self, word: &[u8]) -> Res<()> {
        let rest = self.bytes.get(self.pos..).ok_or(SYNTAX)?;
        if rest.starts_with(word) {
            self.pos += word.len();
            Ok(())
        } else {
            Err(SYNTAX)
        }
    }

    /// `depth` is the depth this value has if it is an array or an object.
    fn value(&mut self, depth: usize) -> Res<Json> {
        match self.peek().ok_or(SYNTAX)? {
            b'{' => {
                if depth > MAX_DEPTH {
                    return Err(SYNTAX);
                }
                self.pos += 1;
                self.object(depth)
            }
            b'[' => {
                if depth > MAX_DEPTH {
                    return Err(SYNTAX);
                }
                self.pos += 1;
                self.array(depth)
            }
            b'"' => {
                self.pos += 1;
                Ok(Json::Str(self.string()?))
            }
            b't' => self.literal(b"true").map(|()| Json::Bool),
            b'f' => self.literal(b"false").map(|()| Json::Bool),
            b'n' => self.literal(b"null").map(|()| Json::Null),
            b'-' | b'0'..=b'9' => self.number(),
            _ => Err(SYNTAX),
        }
    }

    fn object(&mut self, depth: usize) -> Res<Json> {
        let mut members: Vec<(String, Json)> = Vec::new();
        let mut seen: BTreeSet<String> = BTreeSet::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(Json::Obj(members));
        }
        loop {
            self.skip_ws();
            self.expect(b'"')?;
            let key = self.string()?;
            if !seen.insert(key.clone()) {
                return Err(SYNTAX);
            }
            self.skip_ws();
            self.expect(b':')?;
            self.skip_ws();
            let value = self.value(depth + 1)?;
            members.push((key, value));
            self.skip_ws();
            match self.next()? {
                b',' => {}
                b'}' => return Ok(Json::Obj(members)),
                _ => return Err(SYNTAX),
            }
        }
    }

    fn array(&mut self, depth: usize) -> Res<Json> {
        let mut items: Vec<Json> = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(Json::Arr(items));
        }
        loop {
            self.skip_ws();
            items.push(self.value(depth + 1)?);
            self.skip_ws();
            match self.next()? {
                b',' => {}
                b']' => return Ok(Json::Arr(items)),
                _ => return Err(SYNTAX),
            }
        }
    }

    /// The integer token `-?(0|[1-9][0-9]*)` with at most 300 digits. No float type is involved.
    fn number(&mut self) -> Res<Json> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        let digits_start = self.pos;
        match self.next()? {
            b'0' => {}
            b'1'..=b'9' => {
                while let Some(b'0'..=b'9') = self.peek() {
                    self.pos += 1;
                }
            }
            _ => return Err(SYNTAX),
        }
        if let Some(b'0'..=b'9' | b'.' | b'e' | b'E' | b'+' | b'-') = self.peek() {
            return Err(SYNTAX);
        }
        if self.pos - digits_start > MAX_INT_DIGITS {
            return Err(SYNTAX);
        }
        let token = self.bytes.get(start..self.pos).ok_or(SYNTAX)?;
        BigInt::parse_bytes(token, 10).map(Json::Int).ok_or(SYNTAX)
    }

    fn hex4(&mut self) -> Res<u32> {
        let mut value: u32 = 0;
        for _ in 0..4 {
            let digit = match self.next()? {
                c @ b'0'..=b'9' => u32::from(c - b'0'),
                c @ b'a'..=b'f' => u32::from(c - b'a') + 10,
                c @ b'A'..=b'F' => u32::from(c - b'A') + 10,
                _ => return Err(SYNTAX),
            };
            value = value * 16 + digit;
        }
        Ok(value)
    }

    /// The string whose opening quote has just been consumed, decoded to scalar values.
    fn string(&mut self) -> Res<String> {
        let mut out: Vec<u8> = Vec::new();
        loop {
            match self.next()? {
                b'"' => break,
                b'\\' => match self.next()? {
                    b'"' => out.push(b'"'),
                    b'\\' => out.push(b'\\'),
                    b'/' => out.push(b'/'),
                    b'b' => out.push(0x08),
                    b'f' => out.push(0x0C),
                    b'n' => out.push(b'\n'),
                    b'r' => out.push(b'\r'),
                    b't' => out.push(b'\t'),
                    b'u' => {
                        let first = self.hex4()?;
                        let scalar = if (0xD800..=0xDBFF).contains(&first) {
                            self.expect(b'\\')?;
                            self.expect(b'u')?;
                            let second = self.hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&second) {
                                return Err(SYNTAX);
                            }
                            0x10000 + ((first - 0xD800) << 10) + (second - 0xDC00)
                        } else {
                            first
                        };
                        // A lone low surrogate is refused here: it is not a scalar value.
                        let ch = char::from_u32(scalar).ok_or(SYNTAX)?;
                        let mut buf = [0u8; 4];
                        out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                    }
                    _ => return Err(SYNTAX),
                },
                0x00..=0x1F => return Err(SYNTAX),
                other => out.push(other),
            }
        }
        String::from_utf8(out).map_err(|_| SYNTAX)
    }
}

// ---------------------------------------------------------------------------------------------------------
// Step 3: shape, without regard to `d` (section 2.2).
// ---------------------------------------------------------------------------------------------------------

const SCHEMA: ResidualError = ResidualError::InputSchema;

enum Tail<'a> {
    Integer,
    Fraction(&'a str),
    Decimal(&'a str),
}

/// A well-formed numeral, still as text: nothing is converted before the caps are applied.
struct RawNumeral<'a> {
    chars: usize,
    negative: bool,
    head: &'a str,
    tail: Tail<'a>,
}

struct RawEntry<'a> {
    coords: Vec<&'a BigInt>,
    re: RawNumeral<'a>,
    im: RawNumeral<'a>,
}

struct RawInput<'a> {
    d: &'a BigInt,
    digits: &'a BigInt,
    t: RawNumeral<'a>,
    hops: Vec<RawEntry<'a>>,
    datum: Vec<RawEntry<'a>>,
    candidate: Vec<Vec<RawEntry<'a>>>,
}

fn all_digits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

fn numeral_shape(value: &Json) -> Res<RawNumeral<'_>> {
    let Json::Str(text) = value else {
        return Err(SCHEMA);
    };
    let (negative, body) = match text.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, text.as_str()),
    };
    let (head, tail) = if let Some((a, b)) = body.split_once('/') {
        if !all_digits(b) || b.bytes().all(|c| c == b'0') {
            return Err(SCHEMA);
        }
        (a, Tail::Fraction(b))
    } else if let Some((a, f)) = body.split_once('.') {
        if !all_digits(f) {
            return Err(SCHEMA);
        }
        (a, Tail::Decimal(f))
    } else {
        (body, Tail::Integer)
    };
    if !all_digits(head) {
        return Err(SCHEMA);
    }
    // Every character is ASCII here, so the length in characters is the length in bytes.
    Ok(RawNumeral {
        chars: text.len(),
        negative,
        head,
        tail,
    })
}

fn member<'a>(members: &'a [(String, Json)], key: &str) -> Res<&'a Json> {
    members
        .iter()
        .find(|(k, _)| k == key)
        .map(|(_, v)| v)
        .ok_or(SCHEMA)
}

fn as_array(value: &Json) -> Res<&[Json]> {
    match value {
        Json::Arr(items) => Ok(items),
        _ => Err(SCHEMA),
    }
}

fn as_int(value: &Json) -> Res<&BigInt> {
    match value {
        Json::Int(n) => Ok(n),
        _ => Err(SCHEMA),
    }
}

/// An object with exactly the keys `tuple_key`, `re`, `im`. Keys are unique after parsing, so three members
/// of which each required key is one are exactly those keys.
fn entry_shape<'a>(value: &'a Json, tuple_key: &str) -> Res<RawEntry<'a>> {
    let Json::Obj(members) = value else {
        return Err(SCHEMA);
    };
    if members.len() != 3 {
        return Err(SCHEMA);
    }
    let coords = as_array(member(members, tuple_key)?)?
        .iter()
        .map(as_int)
        .collect::<Res<Vec<&BigInt>>>()?;
    let re = numeral_shape(member(members, "re")?)?;
    let im = numeral_shape(member(members, "im")?)?;
    Ok(RawEntry { coords, re, im })
}

fn entries_shape<'a>(value: &'a Json, tuple_key: &str) -> Res<Vec<RawEntry<'a>>> {
    as_array(value)?
        .iter()
        .map(|item| entry_shape(item, tuple_key))
        .collect()
}

fn shape(json: &Json) -> Res<RawInput<'_>> {
    let Json::Obj(members) = json else {
        return Err(SCHEMA);
    };
    if members.len() != 7 {
        return Err(SCHEMA);
    }
    match member(members, "format")? {
        Json::Str(s) if s == INPUT_FORMAT => {}
        _ => return Err(SCHEMA),
    }
    let d = as_int(member(members, "d")?)?;
    let digits = as_int(member(members, "digits")?)?;
    let t = numeral_shape(member(members, "t")?)?;
    let hops = entries_shape(member(members, "hops")?, "z")?;
    let datum = entries_shape(member(members, "datum")?, "x")?;
    let candidate = as_array(member(members, "candidate")?)?
        .iter()
        .map(|coefficient| entries_shape(coefficient, "x"))
        .collect::<Res<Vec<_>>>()?;
    Ok(RawInput {
        d,
        digits,
        t,
        hops,
        datum,
        candidate,
    })
}

// ---------------------------------------------------------------------------------------------------------
// Steps 4 and 5: range, then tuple lengths.
// ---------------------------------------------------------------------------------------------------------

fn check_range(raw: &RawInput<'_>) -> Res<()> {
    if raw.d.is_negative() || raw.digits.is_negative() || raw.candidate.is_empty() {
        return Err(ResidualError::InputRange);
    }
    Ok(())
}

fn check_tuple_lengths(raw: &RawInput<'_>) -> Res<()> {
    let fits = |entry: &RawEntry<'_>| BigInt::from(entry.coords.len()) == *raw.d;
    let all = raw
        .hops
        .iter()
        .chain(raw.datum.iter())
        .chain(raw.candidate.iter().flatten())
        .all(fits);
    if all {
        Ok(())
    } else {
        Err(SCHEMA)
    }
}

// ---------------------------------------------------------------------------------------------------------
// Step 6: the caps (section 4), decided from counts and token text before any table or arithmetic.
// ---------------------------------------------------------------------------------------------------------

const LIMIT: ResidualError = ResidualError::ResourceLimit;

/// A site or an offset; coordinates beyond `d` stay 0.
type Site = [i64; MAX_D];

#[derive(Clone, PartialEq, Eq)]
struct Complex {
    re: BigRational,
    im: BigRational,
}

impl Complex {
    fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }
}

type Entry = (Site, Complex);

struct Problem {
    d: usize,
    digits: u32,
    t: BigRational,
    hops: Vec<Entry>,
    datum: Vec<Entry>,
    candidate: Vec<Vec<Entry>>,
}

fn parse_digits(text: &str) -> Res<BigInt> {
    BigInt::parse_bytes(text.as_bytes(), 10).ok_or(ResidualError::Internal)
}

fn numeral_value(raw: &RawNumeral<'_>) -> Res<BigRational> {
    // Refused on the length alone, before any conversion to an integer.
    if raw.chars > MAX_NUMERAL_CHARS {
        return Err(LIMIT);
    }
    let (numerator, denominator) = match raw.tail {
        Tail::Integer => (parse_digits(raw.head)?, BigInt::one()),
        Tail::Fraction(b) => (parse_digits(raw.head)?, parse_digits(b)?),
        Tail::Decimal(f) => {
            let mut joined = String::with_capacity(raw.head.len() + f.len());
            joined.push_str(raw.head);
            joined.push_str(f);
            (parse_digits(&joined)?, num_traits::pow(BigInt::from(10), f.len()))
        }
    };
    if numerator.bits() > MAX_NUMERAL_BITS || denominator.bits() > MAX_NUMERAL_BITS {
        return Err(LIMIT);
    }
    if denominator.is_zero() {
        return Err(ResidualError::Internal);
    }
    let signed = if raw.negative { -numerator } else { numerator };
    Ok(BigRational::new(signed, denominator))
}

fn tuple_value(coords: &[&BigInt], bound: i64) -> Res<Site> {
    let mut site: Site = [0; MAX_D];
    if coords.len() > site.len() {
        return Err(ResidualError::Internal);
    }
    for (slot, coord) in site.iter_mut().zip(coords) {
        let value = coord.to_i64().ok_or(LIMIT)?;
        if !(-bound..=bound).contains(&value) {
            return Err(LIMIT);
        }
        *slot = value;
    }
    Ok(site)
}

fn entries_value(raw: &[RawEntry<'_>], bound: i64) -> Res<Vec<Entry>> {
    raw.iter()
        .map(|entry| {
            let site = tuple_value(&entry.coords, bound)?;
            let re = numeral_value(&entry.re)?;
            let im = numeral_value(&entry.im)?;
            Ok((site, Complex { re, im }))
        })
        .collect()
}

fn apply_caps(raw: &RawInput<'_>) -> Res<Problem> {
    let d = raw.d.to_usize().filter(|d| *d <= MAX_D).ok_or(LIMIT)?;
    let digits = raw.digits.to_u32().filter(|n| *n <= MAX_DIGITS).ok_or(LIMIT)?;
    let coefficients = raw.candidate.len();
    let degree = coefficients.checked_sub(1).ok_or(ResidualError::Internal)?;
    let candidate_entries = raw
        .candidate
        .iter()
        .try_fold(0usize, |sum, c| sum.checked_add(c.len()))
        .ok_or(ResidualError::Internal)?;
    if raw.hops.len() > MAX_HOPS
        || degree > MAX_DEGREE
        || raw.datum.len() > MAX_DATUM
        || candidate_entries > MAX_CANDIDATE
    {
        return Err(LIMIT);
    }
    let as_u64 = |n: usize| u64::try_from(n).map_err(|_| ResidualError::Internal);
    let site_bound = as_u64(raw.hops.len())?
        .checked_add(1)
        .and_then(|per_entry| per_entry.checked_mul(as_u64(candidate_entries).ok()?))
        .and_then(|sites| sites.checked_add(as_u64(raw.datum.len()).ok()?))
        .ok_or(ResidualError::Internal)?;
    if site_bound > MAX_SITE_BOUND {
        return Err(LIMIT);
    }
    let t = numeral_value(&raw.t)?;
    let hops = entries_value(&raw.hops, MAX_OFFSET_COORD)?;
    let datum = entries_value(&raw.datum, MAX_SITE_COORD)?;
    let candidate = raw
        .candidate
        .iter()
        .map(|coefficient| entries_value(coefficient, MAX_SITE_COORD))
        .collect::<Res<Vec<_>>>()?;
    Ok(Problem {
        d,
        digits,
        t,
        hops,
        datum,
        candidate,
    })
}

// ---------------------------------------------------------------------------------------------------------
// Steps 7 and 8: duplicates, then the Hermitian rule; both on values and integer tuples.
// ---------------------------------------------------------------------------------------------------------

struct Checked {
    d: usize,
    digits: u32,
    t: BigRational,
    hops: BTreeMap<Site, Complex>,
    datum: BTreeMap<Site, Complex>,
    candidate: Vec<BTreeMap<Site, Complex>>,
}

fn table(entries: Vec<Entry>) -> Res<BTreeMap<Site, Complex>> {
    let mut map = BTreeMap::new();
    for (site, value) in entries {
        if map.insert(site, value).is_some() {
            return Err(ResidualError::InputDuplicate);
        }
    }
    Ok(map)
}

fn opposite(site: &Site) -> Res<Site> {
    let mut out: Site = [0; MAX_D];
    for (slot, coord) in out.iter_mut().zip(site) {
        *slot = coord.checked_neg().ok_or(ResidualError::Internal)?;
    }
    Ok(out)
}

fn check_duplicates_and_hermitian(problem: Problem) -> Res<Checked> {
    let hops = table(problem.hops)?;
    let datum = table(problem.datum)?;
    let candidate = problem
        .candidate
        .into_iter()
        .map(table)
        .collect::<Res<Vec<_>>>()?;
    for (offset, value) in &hops {
        let partner = hops
            .get(&opposite(offset)?)
            .ok_or(ResidualError::InputNotHermitian)?;
        if partner.re != value.re || partner.im != -&value.im {
            return Err(ResidualError::InputNotHermitian);
        }
    }
    Ok(Checked {
        d: problem.d,
        digits: problem.digits,
        t: problem.t,
        hops,
        datum,
        candidate,
    })
}

// ---------------------------------------------------------------------------------------------------------
// Evaluation (sections 1 and 5): Gaussian-integer numerators over common denominators.
// ---------------------------------------------------------------------------------------------------------

const INTERNAL: ResidualError = ResidualError::Internal;

#[derive(Clone, Default)]
struct Gauss {
    re: BigInt,
    im: BigInt,
}

impl Gauss {
    fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }

    fn add(&mut self, other: &Gauss) {
        self.re += &other.re;
        self.im += &other.im;
    }

    fn norm_sq(&self) -> BigInt {
        &self.re * &self.re + &self.im * &self.im
    }
}

/// The least common multiple of `acc > 0` and the small `d > 0`; the remainder is taken first, so that the
/// greatest common divisor is computed on small numbers.
fn lcm_small(acc: BigInt, d: &BigInt) -> BigInt {
    let g = (&acc % d).gcd(d);
    acc * (d / g)
}

fn common_denominator<'a>(values: impl Iterator<Item = &'a Complex>) -> BigInt {
    values.fold(BigInt::one(), |acc, v| {
        lcm_small(lcm_small(acc, v.re.denom()), v.im.denom())
    })
}

/// The numerator of `value` over the denominator `common` (a multiple of both of its denominators).
fn numerators(value: &Complex, common: &BigInt) -> Gauss {
    let scale = |r: &BigRational| r.numer() * (common / r.denom());
    Gauss {
        re: scale(&value.re),
        im: scale(&value.im),
    }
}

fn shifted(site: &Site, offset: &Site) -> Res<Site> {
    let mut out: Site = [0; MAX_D];
    for ((slot, a), b) in out.iter_mut().zip(site).zip(offset) {
        *slot = a.checked_add(*b).ok_or(INTERNAL)?;
    }
    Ok(out)
}

/// Floor of the square root of `n >= 0`, by Newton's iteration on integers.
fn isqrt(n: &BigInt) -> Res<BigInt> {
    if n.is_negative() {
        return Err(INTERNAL);
    }
    if n.is_zero() {
        return Ok(BigInt::zero());
    }
    let shift = usize::try_from(n.bits() / 2 + 1).map_err(|_| INTERNAL)?;
    let mut x: BigInt = BigInt::one() << shift;
    loop {
        let y: BigInt = (&x + n / &x) >> 1usize;
        if y >= x {
            return Ok(x);
        }
        x = y;
    }
}

/// `up(x)`: `k / 10^digits` with the least integer `k >= 0` such that `k^2 >= x * 10^(2 digits)`.
fn up(x: &BigRational, digits: u32) -> Res<BigRational> {
    if x.is_negative() {
        return Err(INTERNAL);
    }
    let scale = num_traits::pow(BigInt::from(10), usize::try_from(digits).map_err(|_| INTERNAL)?);
    let scaled = x.numer() * &scale * &scale;
    let m = (&scaled + x.denom() - BigInt::one()) / x.denom();
    let k = if m.is_zero() {
        BigInt::zero()
    } else {
        let k = isqrt(&(&m - BigInt::one()))? + BigInt::one();
        let below = &k - BigInt::one();
        if &k * &k < m || &below * &below >= m {
            return Err(INTERNAL);
        }
        k
    };
    Ok(BigRational::new(k, scale))
}

fn ratio(numerator: BigInt, denominator: &BigInt) -> Res<BigRational> {
    if denominator.is_zero() || numerator.is_negative() || denominator.is_negative() {
        return Err(INTERNAL);
    }
    Ok(BigRational::new(numerator, denominator.clone()))
}

fn rational_text(r: &BigRational) -> Res<String> {
    if r.is_negative() {
        return Err(INTERNAL);
    }
    Ok(if r.denom().is_one() {
        format!("\"{}\"", r.numer())
    } else {
        format!("\"{}/{}\"", r.numer(), r.denom())
    })
}

fn array_text(values: &[BigRational]) -> Res<String> {
    let parts = values.iter().map(rational_text).collect::<Res<Vec<String>>>()?;
    Ok(format!("[{}]", parts.join(",")))
}

fn compute(input: &Checked) -> Res<String> {
    let degree = input.candidate.len().checked_sub(1).ok_or(INTERNAL)?;
    let count = input.candidate.len();

    // Common denominators: `den_h` for the hops, `den_v` for the datum and the coefficients, t = t_num / t_den.
    // Every r_j then has Gaussian-integer numerators over den_r = t_den * den_h * den_v.
    let den_h = common_denominator(input.hops.values());
    let den_v = common_denominator(
        input
            .datum
            .values()
            .chain(input.candidate.iter().flat_map(BTreeMap::values)),
    );
    let den_r = input.t.denom() * &den_h * &den_v;

    // e0sq = |f - v_0|^2.
    let mut difference: BTreeMap<Site, Gauss> = BTreeMap::new();
    for (site, value) in &input.datum {
        difference.insert(*site, numerators(value, &den_v));
    }
    for (site, value) in input.candidate.first().ok_or(INTERNAL)? {
        let value = numerators(value, &den_v);
        let slot = difference.entry(*site).or_default();
        slot.re -= &value.re;
        slot.im -= &value.im;
    }
    let e0_num = difference
        .values()
        .fold(BigInt::zero(), |acc, g| acc + g.norm_sq());
    let e0sq = ratio(e0_num, &(&den_v * &den_v))?;

    // The nonzero entries of the coefficients, and the sites at which some coefficient is nonzero (by value).
    let coefficients: Vec<Vec<(&Site, &Complex)>> = input
        .candidate
        .iter()
        .map(|c| c.iter().filter(|(_, v)| !v.is_zero()).collect())
        .collect();
    let support: BTreeSet<Site> = coefficients.iter().flatten().map(|(site, _)| **site).collect();

    // -i t h(z) for every nonzero hop: -i t (a + i b) = t b - i t a.
    let turned_hops: Vec<(&Site, Complex)> = input
        .hops
        .iter()
        .filter(|(_, h)| !h.is_zero())
        .map(|(offset, h)| {
            (
                offset,
                Complex {
                    re: &input.t * &h.im,
                    im: -(&input.t * &h.re),
                },
            )
        })
        .collect();

    // r_j = (j + 1) v_{j+1} - i t H v_j, with v_{N+1} = 0. Each term is formed in small rationals and then
    // added as a numerator over den_r; an entry v_j(y) contributes -i t h(z) v_j(y) at the site y + z.
    let mut residual: BTreeMap<Site, BTreeMap<usize, Gauss>> = BTreeMap::new();
    for (j, coefficient) in coefficients.iter().enumerate() {
        if let Some(next) = j.checked_add(1).and_then(|n| coefficients.get(n)) {
            let factor = BigRational::from_integer(BigInt::from(j + 1));
            for (site, value) in next {
                let term = Complex {
                    re: &factor * &value.re,
                    im: &factor * &value.im,
                };
                residual
                    .entry(**site)
                    .or_default()
                    .entry(j)
                    .or_default()
                    .add(&numerators(&term, &den_r));
            }
        }
        for (site, value) in coefficient {
            for (offset, turned) in &turned_hops {
                let term = Complex {
                    re: &turned.re * &value.re - &turned.im * &value.im,
                    im: &turned.re * &value.im + &turned.im * &value.re,
                };
                residual
                    .entry(shifted(site, offset)?)
                    .or_default()
                    .entry(j)
                    .or_default()
                    .add(&numerators(&term, &den_r));
            }
        }
    }

    // Bernstein weights over the common multiple `binom_lcm` of C(N, k): w[i][k] = C(i, k) * binom_lcm / C(N, k).
    let mut pascal: Vec<Vec<BigInt>> = Vec::with_capacity(count);
    for i in 0..count {
        let mut row: Vec<BigInt> = Vec::with_capacity(i + 1);
        for k in 0..=i {
            let value = match pascal.last() {
                Some(previous) if k > 0 && k < i => {
                    previous.get(k - 1).ok_or(INTERNAL)? + previous.get(k).ok_or(INTERNAL)?
                }
                _ => BigInt::one(),
            };
            row.push(value);
        }
        pascal.push(row);
    }
    let top = pascal.last().ok_or(INTERNAL)?;
    let binom_lcm = top.iter().fold(BigInt::one(), |acc, c| acc.lcm(c));
    let mut weights: Vec<Vec<BigInt>> = Vec::with_capacity(count);
    for row in &pascal {
        let mut out: Vec<BigInt> = Vec::with_capacity(row.len());
        for (k, c_ik) in row.iter().enumerate() {
            let c_nk = top.get(k).ok_or(INTERNAL)?;
            if c_nk.is_zero() {
                return Err(INTERNAL);
            }
            out.push(c_ik * (&binom_lcm / c_nk));
        }
        weights.push(out);
    }

    // One pass over the residual sites: counts and the real parts of the Gram matrix (j <= k).
    let mut residual_sites: usize = 0;
    let mut exterior_sites: usize = 0;
    let mut gram: Vec<Vec<BigInt>> = (0..count).map(|j| vec![BigInt::zero(); count - j]).collect();
    for (site, row) in &residual {
        let nonzero: Vec<(usize, &Gauss)> = row
            .iter()
            .filter(|(_, g)| !g.is_zero())
            .map(|(j, g)| (*j, g))
            .collect();
        if nonzero.is_empty() {
            continue;
        }
        residual_sites = residual_sites.checked_add(1).ok_or(INTERNAL)?;
        if !support.contains(site) {
            exterior_sites = exterior_sites.checked_add(1).ok_or(INTERNAL)?;
        }
        for (position, (j, a)) in nonzero.iter().enumerate() {
            let gram_row = gram.get_mut(*j).ok_or(INTERNAL)?;
            for (k, b) in nonzero.iter().skip(position) {
                // Re <a, b> = Re(conj(a) b) = a.re b.re + a.im b.im  (conjugate-linear in the first argument).
                let slot = gram_row
                    .get_mut(k.checked_sub(*j).ok_or(INTERNAL)?)
                    .ok_or(INTERNAL)?;
                *slot += &a.re * &b.re + &a.im * &b.im;
            }
        }
    }

    // |b_i|^2 = sum_{k, l <= i} w[i][k] w[i][l] Re <r_k, r_l>: the Bernstein norms from the same Gram matrix.
    let mut bernstein_num: Vec<BigInt> = Vec::with_capacity(count);
    for row_weights in &weights {
        let mut sum = BigInt::zero();
        for (k, weight_k) in row_weights.iter().enumerate() {
            let gram_row = gram.get(k).ok_or(INTERNAL)?;
            // `gram_row` holds Re <r_k, r_l> for l = k, k + 1, ...; a pair k < l counts twice.
            for (offset, (weight_l, value)) in row_weights.iter().skip(k).zip(gram_row).enumerate() {
                if value.is_zero() {
                    continue;
                }
                let term = weight_k * weight_l * value;
                if offset == 0 {
                    sum += term;
                } else {
                    sum += term * 2;
                }
            }
        }
        bernstein_num.push(sum);
    }

    let den_r_sq = &den_r * &den_r;
    let mut residual_sq: Vec<BigRational> = Vec::with_capacity(count);
    for row in &gram {
        residual_sq.push(ratio(row.first().ok_or(INTERNAL)?.clone(), &den_r_sq)?);
    }

    // E = sum_j G_jj / (2j + 1) + 2 sum_{j<k} Re G_jk / (j + k + 1), over the common multiple of the divisors.
    let divisor_lcm = (1..=2 * degree + 1).fold(BigInt::one(), |acc, n| acc.lcm(&BigInt::from(n)));
    let mut energy_num = BigInt::zero();
    for (j, row) in gram.iter().enumerate() {
        for (shift, value) in row.iter().enumerate() {
            let divisor = BigInt::from(2 * j + shift + 1);
            let term = value * (&divisor_lcm / divisor);
            if shift == 0 {
                energy_num += term;
            } else {
                energy_num += term * 2;
            }
        }
    }
    let energy = ratio(energy_num, &(&divisor_lcm * &den_r_sq))?;

    let den_b = &den_r * &binom_lcm;
    let den_b_sq = &den_b * &den_b;
    let mut bernstein_sq: Vec<BigRational> = Vec::with_capacity(count);
    let mut bernstein_total = BigInt::zero();
    for value in &bernstein_num {
        bernstein_total += value;
        bernstein_sq.push(ratio(value.clone(), &den_b_sq)?);
    }
    let count_big = BigInt::from(count);
    let b2 = ratio(bernstein_total, &(&den_b_sq * &count_big))?;

    let up_e0 = up(&e0sq, input.digits)?;
    let up_energy = up(&energy, input.digits)?;
    let up_bernstein = bernstein_sq
        .iter()
        .map(|x| up(x, input.digits))
        .collect::<Res<Vec<BigRational>>>()?;
    let radius_gram = &up_e0 + &up_energy;
    let up_sum = up_bernstein.iter().fold(BigRational::zero(), |acc, x| acc + x);
    let radius_l1 = &up_e0 + up_sum / BigRational::from_integer(count_big);

    // The line is assembled only now, after the whole evaluation has succeeded.
    Ok(format!(
        concat!(
            "{{\"format\":\"oscint-residual-output/0\",\"development_only\":true,\"d\":{},\"degree\":{},",
            "\"digits\":{},\"residual_sites\":{},\"exterior_sites\":{},\"e0sq\":{},\"residual_sq\":{},\"E\":{},",
            "\"bernstein_sq\":{},\"B2\":{},\"up_e0\":{},\"up_E\":{},\"up_bernstein\":{},\"radius_gram\":{},",
            "\"radius_l1\":{}}}\n"
        ),
        input.d,
        degree,
        input.digits,
        residual_sites,
        exterior_sites,
        rational_text(&e0sq)?,
        array_text(&residual_sq)?,
        rational_text(&energy)?,
        array_text(&bernstein_sq)?,
        rational_text(&b2)?,
        rational_text(&up_e0)?,
        rational_text(&up_energy)?,
        array_text(&up_bernstein)?,
        rational_text(&radius_gram)?,
        rational_text(&radius_l1)?,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn big(n: i64) -> BigInt {
        BigInt::from(n)
    }

    #[test]
    fn isqrt_is_the_floor_of_the_square_root() {
        for n in 0..5000i64 {
            let r = isqrt(&big(n)).unwrap();
            assert!(&r * &r <= big(n), "{n}");
            let next = &r + 1;
            assert!(&next * &next > big(n), "{n}");
        }
        let huge = num_traits::pow(big(10), 401) + 12345;
        let r = isqrt(&huge).unwrap();
        assert!(&r * &r <= huge && (&r + 1) * (&r + 1) > huge);
        assert_eq!(isqrt(&big(-1)), Err(ResidualError::Internal));
    }

    #[test]
    fn up_is_minimal_and_exact_on_squares() {
        let q = |n: i64, d: i64| BigRational::new(big(n), big(d));
        assert_eq!(up(&q(0, 1), 6).unwrap(), q(0, 1));
        assert_eq!(up(&q(2, 1), 6).unwrap(), q(707_107, 500_000));
        assert_eq!(up(&q(9, 16), 2).unwrap(), q(3, 4));
        assert_eq!(up(&q(1, 49), 0).unwrap(), q(1, 1));
        assert_eq!(up(&q(1, 49), 1).unwrap(), q(1, 5));
        assert_eq!(up(&q(25, 1), 0).unwrap(), q(5, 1));
        for digits in 0..4u32 {
            let scale = num_traits::pow(big(10), digits as usize);
            for n in 0..300i64 {
                for d in 1..12i64 {
                    let x = q(n, d);
                    let k = (up(&x, digits).unwrap() * BigRational::from_integer(scale.clone())).to_integer();
                    let target = &x * BigRational::from_integer(&scale * &scale);
                    assert!(BigRational::from_integer(&k * &k) >= target);
                    if !k.is_zero() {
                        let below = &k - 1;
                        assert!(BigRational::from_integer(&below * &below) < target);
                    }
                }
            }
        }
    }

    #[test]
    fn classes_exit_codes_and_error_lines() {
        let all = [
            (ResidualError::InputSyntax, "input-syntax", 1),
            (ResidualError::InputSchema, "input-schema", 1),
            (ResidualError::InputRange, "input-range", 1),
            (ResidualError::InputDuplicate, "input-duplicate", 1),
            (ResidualError::InputNotHermitian, "input-not-hermitian", 1),
            (ResidualError::ResourceLimit, "resource-limit", 2),
            (ResidualError::Transport, "transport", 3),
            (ResidualError::Usage, "usage", 3),
            (ResidualError::Internal, "internal", 4),
        ];
        for (error, class, code) in all {
            assert_eq!(error.class(), class);
            assert_eq!(error.exit_code(), code);
            let line = error.error_line();
            if code == 3 || code == 4 {
                assert_eq!(line, None);
            } else {
                let expected = format!("{{\"format\":\"oscint-residual-error/0\",\"error\":\"{class}\"}}\n");
                assert_eq!(line, Some(expected));
            }
        }
    }

    #[test]
    fn numeral_caps_apply_to_the_numeral_as_written() {
        let value = |s: &str| -> Res<BigRational> {
            let json = Json::Str(s.to_string());
            let raw = numeral_shape(&json)?;
            numeral_value(&raw)
        };
        let power: BigInt = BigInt::one() << 256usize;
        let two_256 = power.to_string();
        let below = (power - BigInt::one()).to_string();
        assert!(value(&below).is_ok());
        assert_eq!(value(&two_256), Err(ResidualError::ResourceLimit));
        assert_eq!(
            value(&format!("{two_256}/{two_256}")),
            Err(ResidualError::ResourceLimit)
        );
        assert!(value(&format!("0.{}", "0".repeat(77))).is_ok());
        assert_eq!(
            value(&format!("0.{}", "0".repeat(78))),
            Err(ResidualError::ResourceLimit)
        );
        assert!(value(&format!("{}7", "0".repeat(199))).is_ok());
        assert_eq!(
            value(&format!("{}7", "0".repeat(200))),
            Err(ResidualError::ResourceLimit)
        );
        assert_eq!(
            value(&format!("1/{}", "0".repeat(400))),
            Err(ResidualError::InputSchema)
        );
        for bad in [
            "", "-", "+1", "1/", "/1", "1.", ".5", "1e3", "1/-2", " 1", "1/0", "--1", "1/2/3", "1.2.3",
        ] {
            assert_eq!(value(bad), Err(ResidualError::InputSchema), "{bad:?}");
        }
        assert_eq!(value("-0").unwrap(), BigRational::zero());
        assert_eq!(value("2/4").unwrap(), value("0.5").unwrap());
        assert_eq!(value("-007.50").unwrap(), BigRational::new(big(-15), big(2)));
    }
}
