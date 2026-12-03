// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! The residual evaluator (development only; `docs/dev/residual-evaluator-spec.md`): the whole frozen fixture
//! matrix `docs/dev/residual-fixtures-v0` through the library and through the example binary `dev_residual`
//! (standard input and `PATH`), the two derived cases at the byte cap, property tests that do not use the
//! fixtures, hostile inputs, and the command line. Nothing here is a verdict or a certificate.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use oscint_cert::residual::{evaluate, read_input, ResidualError, MAX_INPUT_BYTES};
use oscint_cert::sha256::sha256_hex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const STORED_CASES: usize = 144;
const DERIVED_CASES: usize = 2;

fn fixture_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/dev/residual-fixtures-v0")
}

/// The example binary, built by `cargo test` (`<target dir>/<profile>/examples`). The test binary's own location is
/// not a fixed number of levels below the profile directory: on the CI runner's cargo it was
/// `target/release/build/oscint-cert/<hash>/…` (session 21, pull request 32: the first version of this function
/// took two parents and failed there), and with a separate build directory it is not under the target directory at
/// all. So: every ancestor of the test binary is tried, then `<target dir>/<c>` for every component `c` of the test
/// binary's path (the profile's directory name is one of them) under each directory where cargo may put final
/// artifacts.
fn example_binary() -> PathBuf {
    let exe = std::env::current_exe().expect("path of the test binary");
    let name = format!("dev_residual{}", std::env::consts::EXE_SUFFIX);
    let mut tried = Vec::new();
    for dir in exe.ancestors().skip(1) {
        let path = dir.join("examples").join(&name);
        if path.is_file() {
            return path;
        }
        tried.push(path);
    }
    // The roots where cargo puts final artifacts: the parent of CARGO_TARGET_TMPDIR, CARGO_TARGET_DIR if the run
    // sets it, and the default `target` beside the manifest (with a separate build directory the first of these is
    // the build directory, which holds no example).
    let mut roots = vec![Path::new(env!("CARGO_TARGET_TMPDIR"))
        .parent()
        .expect("target directory")
        .to_path_buf()];
    if let Some(dir) = std::env::var_os("CARGO_TARGET_DIR") {
        roots.push(PathBuf::from(dir));
    }
    roots.push(Path::new(env!("CARGO_MANIFEST_DIR")).join("target"));
    for root in &roots {
        for c in exe.components() {
            let path = root.join(c.as_os_str()).join("examples").join(&name);
            if path.is_file() {
                return path;
            }
            tried.push(path);
        }
    }
    panic!(
        "example binary not found (cargo builds it only when the whole test-suite runs, not with `--test residual` \
         alone on a fresh target directory); tried {tried:?}"
    );
}

fn scratch(name: &str, content: &[u8]) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("residual");
    std::fs::create_dir_all(&dir).expect("scratch directory");
    let path = dir.join(name);
    std::fs::write(&path, content).expect("scratch file");
    path
}

/// Runs the example binary; returns the exit code and standard output.
fn run(args: &[&std::ffi::OsStr], stdin: &[u8]) -> (i32, Vec<u8>) {
    let mut child = Command::new(example_binary())
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("the example binary starts");
    {
        let mut pipe = child.stdin.take().expect("stdin pipe");
        // The child may stop reading (byte cap, or no read at all); a broken pipe is then expected.
        let _ = pipe.write_all(stdin);
    }
    let output = child.wait_with_output().expect("the example binary ends");
    (
        output.status.code().expect("exit code, not a signal"),
        output.stdout,
    )
}

fn run_stdin(stdin: &[u8]) -> (i32, Vec<u8>) {
    run(&[], stdin)
}

fn error_line(class: &str) -> Vec<u8> {
    format!("{{\"format\":\"oscint-residual-error/0\",\"error\":\"{class}\"}}\n").into_bytes()
}

/// What the specification makes of a library result: exit code and the bytes of standard output.
fn outcome_of(result: &Result<String, ResidualError>) -> (i32, Vec<u8>) {
    match result {
        Ok(line) => (0, line.clone().into_bytes()),
        Err(error) => (
            i32::from(error.exit_code()),
            error.error_line().unwrap_or_default().into_bytes(),
        ),
    }
}

// ---------------------------------------------------------------------------------------------------------
// The fixture matrix.
// ---------------------------------------------------------------------------------------------------------

/// Checks every file of the fixture directory against `SHA256SUMS` and returns the verified contents.
fn verified_fixture_files() -> BTreeMap<String, Vec<u8>> {
    let dir = fixture_dir();
    let sums = std::fs::read_to_string(dir.join("SHA256SUMS")).expect("SHA256SUMS");
    let mut listed: BTreeMap<String, String> = BTreeMap::new();
    for line in sums.lines() {
        let (hash, name) = line.split_once("  ").expect("sha256sum line");
        assert_eq!(hash.len(), 64, "{line}");
        assert!(
            listed.insert(name.to_string(), hash.to_string()).is_none(),
            "{name} listed twice"
        );
    }
    let mut present: BTreeSet<String> = BTreeSet::new();
    for entry in std::fs::read_dir(&dir).expect("fixture directory") {
        let name = entry
            .expect("directory entry")
            .file_name()
            .into_string()
            .expect("file name");
        if name != "SHA256SUMS" {
            present.insert(name);
        }
    }
    let listed_names: BTreeSet<String> = listed.keys().cloned().collect();
    assert_eq!(
        present, listed_names,
        "SHA256SUMS lists exactly the other files of the directory"
    );
    let mut files = BTreeMap::new();
    for (name, hash) in &listed {
        let bytes = std::fs::read(dir.join(name)).expect("fixture file");
        assert_eq!(&sha256_hex(&bytes), hash, "SHA-256 of {name}");
        files.insert(name.clone(), bytes);
    }
    files
}

struct Case {
    id: String,
    input: Vec<u8>,
    exit: i32,
    error: Option<String>,
    expected_stdout: Vec<u8>,
}

fn text<'a>(object: &'a Value, key: &str) -> &'a str {
    object[key]
        .as_str()
        .unwrap_or_else(|| panic!("manifest key {key}"))
}

fn class_of_prefix(id: &str) -> Option<&'static str> {
    match id.chars().next() {
        Some('v') => None,
        Some('e') => Some("input-syntax"),
        Some('s') => Some("input-schema"),
        Some('r') => Some("input-range"),
        Some('u') => Some("input-duplicate"),
        Some('h') => Some("input-not-hermitian"),
        Some('c') => Some("resource-limit"),
        other => panic!("unknown case id prefix {other:?}"),
    }
}

/// All cases of the manifest, stored and derived, with their inputs and expected outputs checked against
/// the hashes the manifest states.
fn load_cases() -> (Vec<Case>, Vec<Case>) {
    let files = verified_fixture_files();
    let manifest: Value = serde_json::from_slice(&files["manifest.json"]).expect("manifest is JSON");
    assert_eq!(text(&manifest, "format"), "oscint-residual-fixtures/0");

    let expected_of = |entry: &Value| -> (i32, Option<String>, Vec<u8>) {
        let exit = i32::try_from(entry["exit"].as_i64().expect("exit")).expect("exit code");
        let error = entry["error"].as_str().map(str::to_string);
        let stdout = match (&error, entry["expected"].as_str()) {
            (None, Some(file)) => files[file].clone(),
            (Some(class), None) => error_line(class),
            other => panic!("error and expected disagree: {other:?}"),
        };
        assert_eq!(
            sha256_hex(&stdout),
            text(entry, "expected_sha256"),
            "expected_sha256"
        );
        assert_eq!(exit == 0, error.is_none());
        (exit, error, stdout)
    };

    let mut stored = Vec::new();
    for entry in manifest["cases"].as_array().expect("cases") {
        let id = text(entry, "id").to_string();
        let input = files[text(entry, "input")].clone();
        assert_eq!(
            sha256_hex(&input),
            text(entry, "input_sha256"),
            "input_sha256 of {id}"
        );
        let (exit, error, expected_stdout) = expected_of(entry);
        assert_eq!(
            error.as_deref(),
            class_of_prefix(&id),
            "class of {id} by its prefix"
        );
        stored.push(Case {
            id,
            input,
            exit,
            error,
            expected_stdout,
        });
    }
    for entry in manifest["cases"].as_array().expect("cases") {
        if let Some(other) = entry["same_output_as"].as_str() {
            let find = |id: &str| stored.iter().find(|c| c.id == id).expect("case id");
            assert_eq!(
                find(text(entry, "id")).expected_stdout,
                find(other).expected_stdout
            );
        }
    }

    let mut derived = Vec::new();
    for entry in manifest["derived"].as_array().expect("derived") {
        let id = text(entry, "id").to_string();
        let derive = &entry["derive"];
        let mut input = files[text(derive, "from")].clone();
        let byte = u8::try_from(derive["append_byte"].as_u64().expect("append_byte")).expect("a byte");
        let total = usize::try_from(derive["total_bytes"].as_u64().expect("total_bytes")).expect("a size");
        assert!(input.len() <= total);
        input.resize(total, byte);
        assert_eq!(
            sha256_hex(&input),
            text(entry, "input_sha256"),
            "input_sha256 of {id}"
        );
        let (exit, error, expected_stdout) = expected_of(entry);
        derived.push(Case {
            id,
            input,
            exit,
            error,
            expected_stdout,
        });
    }
    (stored, derived)
}

fn check_case(case: &Case) {
    let id = &case.id;
    // Library.
    let result = evaluate(&case.input);
    assert_eq!(
        result.as_ref().err().map(|e| e.class()),
        case.error.as_deref(),
        "{id}: class (library)"
    );
    let (exit, stdout) = outcome_of(&result);
    assert_eq!(exit, case.exit, "{id}: exit code (library)");
    assert_eq!(stdout, case.expected_stdout, "{id}: output (library)");
    assert_eq!(stdout.last(), Some(&b'\n'), "{id}: trailing line feed");
    // The same bytes through the reader of the command line.
    let read = read_input(&case.input[..]).and_then(|bytes| evaluate(&bytes));
    assert_eq!(
        outcome_of(&read),
        (case.exit, case.expected_stdout.clone()),
        "{id}: read_input"
    );
    // Example binary, standard input.
    let (exit, stdout) = run_stdin(&case.input);
    assert_eq!(exit, case.exit, "{id}: exit code (stdin)");
    assert_eq!(stdout, case.expected_stdout, "{id}: output (stdin)");
    // Example binary, PATH.
    let path = scratch(&format!("{id}.input"), &case.input);
    let (exit, stdout) = run(&[path.as_os_str()], b"");
    assert_eq!(exit, case.exit, "{id}: exit code (PATH)");
    assert_eq!(stdout, case.expected_stdout, "{id}: output (PATH)");
    let _ = std::fs::remove_file(path);
}

#[test]
fn every_stored_fixture_gives_the_expected_bytes_and_exit_code() {
    let started = std::time::Instant::now();
    let (stored, _) = load_cases();
    assert_eq!(stored.len(), STORED_CASES);
    let ids: BTreeSet<&str> = stored.iter().map(|c| c.id.as_str()).collect();
    assert_eq!(ids.len(), stored.len(), "case ids are distinct");
    assert_eq!(stored.iter().filter(|c| c.exit == 0).count(), 61);
    for case in &stored {
        check_case(case);
    }
    eprintln!(
        "residual fixtures: {} stored cases passed in {:?}",
        stored.len(),
        started.elapsed()
    );
}

#[test]
fn the_two_derived_cases_at_the_byte_cap() {
    let (_, derived) = load_cases();
    assert_eq!(derived.len(), DERIVED_CASES);
    let sizes: Vec<usize> = derived.iter().map(|c| c.input.len()).collect();
    assert_eq!(sizes, [1_048_576, 1_048_577]);
    for case in &derived {
        check_case(case);
    }
    // Decided from the length alone, before any parsing: garbage above the cap is still resource-limit.
    let garbage = vec![0xFFu8; MAX_INPUT_BYTES + 1];
    assert_eq!(evaluate(&garbage), Err(ResidualError::ResourceLimit));
    assert_eq!(read_input(&garbage[..]), Err(ResidualError::ResourceLimit));
    assert_eq!(run_stdin(&garbage), (2, error_line("resource-limit")));
    assert_eq!(
        evaluate(&garbage[..MAX_INPUT_BYTES]),
        Err(ResidualError::InputSyntax)
    );
    // The reader stops at the cap plus one byte.
    let long = vec![b' '; 3 * MAX_INPUT_BYTES];
    assert_eq!(run_stdin(&long), (2, error_line("resource-limit")));
}

// ---------------------------------------------------------------------------------------------------------
// A small model of the mathematics, for the property tests (rationals, no shared code with the module).
// ---------------------------------------------------------------------------------------------------------

type Q = BigRational;
type Site = Vec<i64>;
/// A finitely supported function: site to (real part, imaginary part).
type Field = BTreeMap<Site, (Q, Q)>;

fn q(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + i64::try_from(self.below(u64::try_from(hi - lo + 1).unwrap())).unwrap()
    }
    fn rational(&mut self) -> Q {
        q(self.range(-9, 9), self.range(1, 7))
    }
    fn site(&mut self, d: usize, radius: i64) -> Site {
        (0..d).map(|_| self.range(-radius, radius)).collect()
    }
}

fn mul(a: &(Q, Q), b: &(Q, Q)) -> (Q, Q) {
    (&a.0 * &b.0 - &a.1 * &b.1, &a.0 * &b.1 + &a.1 * &b.0)
}

fn add_at(field: &mut Field, site: Site, value: &(Q, Q)) {
    let slot = field.entry(site).or_insert_with(|| (Q::zero(), Q::zero()));
    slot.0 += &value.0;
    slot.1 += &value.1;
}

fn apply_h(hops: &Field, g: &Field) -> Field {
    let mut out = Field::new();
    for (y, value) in g {
        for (z, h) in hops {
            let site: Site = y.iter().zip(z).map(|(a, b)| a + b).collect();
            add_at(&mut out, site, &mul(h, value));
        }
    }
    out
}

fn scale(g: &Field, factor: &(Q, Q)) -> Field {
    g.iter()
        .map(|(site, value)| (site.clone(), mul(factor, value)))
        .collect()
}

struct Model {
    d: usize,
    hops: Field,
    t: Q,
    datum: Field,
    candidate: Vec<Field>,
    digits: u32,
}

fn entries_json(field: &Field, key: &str) -> String {
    let items: Vec<String> = field
        .iter()
        .map(|(site, (re, im))| format!("{{\"{key}\":{site:?},\"re\":\"{re}\",\"im\":\"{im}\"}}"))
        .collect();
    format!("[{}]", items.join(","))
}

impl Model {
    fn json(&self) -> String {
        let candidate: Vec<String> = self.candidate.iter().map(|c| entries_json(c, "x")).collect();
        format!(
            "{{\"format\":\"oscint-residual-input/0\",\"d\":{},\"hops\":{},\"t\":\"{}\",\"datum\":{},\
             \"candidate\":[{}],\"digits\":{}}}",
            self.d,
            entries_json(&self.hops, "z"),
            self.t,
            entries_json(&self.datum, "x"),
            candidate.join(","),
            self.digits
        )
    }

    /// r_j = (j + 1) v_{j+1} - i t H v_j, with v_{N+1} = 0, zero values removed.
    fn residual(&self) -> Vec<Field> {
        let minus_it = (Q::zero(), -&self.t);
        (0..self.candidate.len())
            .map(|j| {
                let mut r = scale(&apply_h(&self.hops, &self.candidate[j]), &minus_it);
                if let Some(next) = self.candidate.get(j + 1) {
                    let factor = (q(i64::try_from(j).unwrap() + 1, 1), Q::zero());
                    for (site, value) in next {
                        add_at(&mut r, site.clone(), &mul(&factor, value));
                    }
                }
                r.retain(|_, v| !v.0.is_zero() || !v.1.is_zero());
                r
            })
            .collect()
    }
}

fn random_hops(rng: &mut Rng, d: usize) -> Field {
    let mut hops = Field::new();
    if rng.below(2) == 0 {
        hops.insert(vec![0; d], (rng.rational(), Q::zero()));
    }
    if d > 0 {
        for _ in 0..rng.below(4) {
            let z = rng.site(d, 2);
            if z.iter().all(|c| *c == 0) {
                continue;
            }
            let minus: Site = z.iter().map(|c| -c).collect();
            let (re, im) = (rng.rational(), rng.rational());
            hops.insert(minus, (re.clone(), -&im));
            hops.insert(z, (re, im));
        }
    }
    hops
}

fn random_field(rng: &mut Rng, d: usize, max_entries: u64) -> Field {
    let mut field = Field::new();
    for _ in 0..rng.below(max_entries + 1) {
        field.insert(rng.site(d, 3), (rng.rational(), rng.rational()));
    }
    field
}

fn random_model(rng: &mut Rng, taylor: bool) -> Model {
    let d = usize::try_from(rng.below(3)).unwrap();
    let hops = random_hops(rng, d);
    let t = rng.rational();
    let datum = random_field(rng, d, 3);
    let degree = usize::try_from(rng.below(5)).unwrap();
    let candidate = if taylor {
        // v_0 = f, v_j = (i t / j) H v_{j-1}.
        let mut list = vec![datum.clone()];
        for j in 1..=degree {
            let factor = (Q::zero(), &t / q(i64::try_from(j).unwrap(), 1));
            let next = scale(&apply_h(&hops, &list[j - 1]), &factor);
            list.push(next);
        }
        list
    } else {
        (0..=degree).map(|_| random_field(rng, d, 3)).collect()
    };
    let digits = u32::try_from(rng.below(13)).unwrap();
    Model {
        d,
        hops,
        t,
        datum,
        candidate,
        digits,
    }
}

fn rational_of(value: &Value) -> Q {
    let s = value.as_str().expect("a rational is a JSON string");
    assert!(
        !s.starts_with('-') && !s.starts_with('+') && !s.contains('.'),
        "canonical numeral: {s}"
    );
    let parse = |digits: &str| -> BigInt {
        assert!(digits == "0" || !digits.starts_with('0'), "no leading zeros: {s}");
        digits.parse().expect("digits")
    };
    match s.split_once('/') {
        None => Q::from_integer(parse(s)),
        Some((n, d)) => {
            let (n, d) = (parse(n), parse(d));
            assert!(d > BigInt::one(), "denominator 1 is not written: {s}");
            let reduced = Q::new(n.clone(), d.clone());
            assert_eq!((reduced.numer(), reduced.denom()), (&n, &d), "lowest terms: {s}");
            reduced
        }
    }
}

fn rationals_of(value: &Value) -> Vec<Q> {
    value.as_array().expect("array").iter().map(rational_of).collect()
}

struct Output {
    line: String,
    degree: usize,
    residual_sites: u64,
    exterior_sites: u64,
    e0sq: Q,
    residual_sq: Vec<Q>,
    energy: Q,
    bernstein_sq: Vec<Q>,
    b2: Q,
    up_e0: Q,
    up_energy: Q,
    up_bernstein: Vec<Q>,
    radius_gram: Q,
    radius_l1: Q,
}

fn evaluated(model: &Model) -> Output {
    let line = evaluate(model.json().as_bytes()).unwrap_or_else(|e| panic!("{e}: {}", model.json()));
    assert!(line.ends_with('\n') && line.is_ascii() && !line.trim_end_matches('\n').contains([' ', '\n']));
    let v: Value = serde_json::from_str(&line).expect("the output is JSON");
    assert_eq!(v["format"], "oscint-residual-output/0");
    assert_eq!(v["development_only"], true);
    assert_eq!(v["d"].as_u64(), Some(model.d as u64));
    assert_eq!(v["digits"].as_u64(), Some(u64::from(model.digits)));
    assert_eq!(v.as_object().expect("object").len(), 17);
    Output {
        degree: usize::try_from(v["degree"].as_u64().expect("degree")).unwrap(),
        residual_sites: v["residual_sites"].as_u64().expect("residual_sites"),
        exterior_sites: v["exterior_sites"].as_u64().expect("exterior_sites"),
        e0sq: rational_of(&v["e0sq"]),
        residual_sq: rationals_of(&v["residual_sq"]),
        energy: rational_of(&v["E"]),
        bernstein_sq: rationals_of(&v["bernstein_sq"]),
        b2: rational_of(&v["B2"]),
        up_e0: rational_of(&v["up_e0"]),
        up_energy: rational_of(&v["up_E"]),
        up_bernstein: rationals_of(&v["up_bernstein"]),
        radius_gram: rational_of(&v["radius_gram"]),
        radius_l1: rational_of(&v["radius_l1"]),
        line,
    }
}

/// `up` is `k / 10^digits` with the least integer `k >= 0` such that `k^2 >= x * 10^(2 digits)`.
fn assert_up_minimal(x: &Q, up: &Q, digits: u32) {
    let ten = Q::from_integer(num_traits::pow(BigInt::from(10), digits as usize));
    let k = up * &ten;
    assert!(
        k.is_integer() && !k.is_negative(),
        "up is a multiple of 10^-digits"
    );
    let target = x * &ten * &ten;
    assert!(&k * &k >= target, "up(x)^2 >= x");
    if !k.is_zero() {
        let below = &k - Q::one();
        assert!(
            &below * &below < target,
            "up(x) is minimal: x = {x}, up = {up}, digits = {digits}"
        );
    }
}

/// Everything that holds for every evaluated input, checked against the model.
fn assert_general_properties(model: &Model, out: &Output) {
    let count = model.candidate.len();
    assert_eq!(out.degree + 1, count);
    for list in [&out.residual_sq, &out.bernstein_sq, &out.up_bernstein] {
        assert_eq!(list.len(), count);
    }
    // E by the full double sum of the sesquilinear form: real, nonnegative, and the evaluator's E.
    let residual = model.residual();
    let mut total = (Q::zero(), Q::zero());
    for (j, rj) in residual.iter().enumerate() {
        for (k, rk) in residual.iter().enumerate() {
            let mut inner = (Q::zero(), Q::zero());
            for (site, a) in rj {
                if let Some(b) = rk.get(site) {
                    let term = mul(&(a.0.clone(), -&a.1), b);
                    inner.0 += term.0;
                    inner.1 += term.1;
                }
            }
            let divisor = q(i64::try_from(j + k + 1).unwrap(), 1);
            total.0 += inner.0 / &divisor;
            total.1 += inner.1 / &divisor;
        }
    }
    assert!(total.1.is_zero(), "E is real");
    assert!(!total.0.is_negative(), "E >= 0");
    assert_eq!(out.energy, total.0, "E equals the double sum");
    assert!(out.energy <= out.b2, "E <= B2");
    // Norms and counts by value.
    let norm_sq = |g: &Field| {
        g.values()
            .fold(Q::zero(), |acc, v| acc + &v.0 * &v.0 + &v.1 * &v.1)
    };
    let norms: Vec<Q> = residual.iter().map(norm_sq).collect();
    assert_eq!(out.residual_sq, norms);
    let mut difference = model.datum.clone();
    for (site, value) in &model.candidate[0] {
        add_at(&mut difference, site.clone(), &(-&value.0, -&value.1));
    }
    assert_eq!(out.e0sq, norm_sq(&difference));
    let sites: BTreeSet<&Site> = residual.iter().flat_map(|r| r.keys()).collect();
    let interior: BTreeSet<&Site> = model
        .candidate
        .iter()
        .flatten()
        .filter(|(_, v)| !v.0.is_zero() || !v.1.is_zero())
        .map(|(site, _)| site)
        .collect();
    assert_eq!(out.residual_sites, sites.len() as u64);
    assert_eq!(out.exterior_sites, sites.difference(&interior).count() as u64);
    // B2 is the mean of the Bernstein norms; the end coefficients are b_0 = r_0 and b_N = sum of all r_k.
    let sum = out.bernstein_sq.iter().fold(Q::zero(), |acc, x| acc + x);
    assert_eq!(out.b2, sum / q(i64::try_from(count).unwrap(), 1));
    assert_eq!(out.bernstein_sq[0], norms[0]);
    let mut all = Field::new();
    for r in &residual {
        for (site, value) in r {
            add_at(&mut all, site.clone(), value);
        }
    }
    assert_eq!(out.bernstein_sq[count - 1], norm_sq(&all), "b_N = R(1)");
    // up and the radii.
    assert_up_minimal(&out.e0sq, &out.up_e0, model.digits);
    assert_up_minimal(&out.energy, &out.up_energy, model.digits);
    for (x, up) in out.bernstein_sq.iter().zip(&out.up_bernstein) {
        assert_up_minimal(x, up, model.digits);
    }
    assert_eq!(out.radius_gram, &out.up_e0 + &out.up_energy);
    let up_sum = out.up_bernstein.iter().fold(Q::zero(), |acc, x| acc + x);
    assert_eq!(
        out.radius_l1,
        &out.up_e0 + up_sum / q(i64::try_from(count).unwrap(), 1)
    );
}

#[test]
fn taylor_candidates_have_no_residual_below_the_top_degree() {
    let mut rng = Rng(0x5EED_0001);
    for _ in 0..150 {
        let model = random_model(&mut rng, true);
        let out = evaluated(&model);
        let n = out.degree;
        assert!(out.e0sq.is_zero());
        for j in 0..n {
            assert!(
                out.residual_sq[j].is_zero(),
                "r_{j} = 0 for j < N: {}",
                model.json()
            );
            assert!(out.bernstein_sq[j].is_zero(), "b_{j} = 0 for j < N");
        }
        assert_eq!(out.bernstein_sq[n], out.residual_sq[n], "b_N = r_N");
        let two_n_plus_1 = q(i64::try_from(2 * n + 1).unwrap(), 1);
        assert_eq!(out.energy, &out.residual_sq[n] / &two_n_plus_1);
        assert_eq!(
            out.b2,
            &out.energy * two_n_plus_1 / q(i64::try_from(n + 1).unwrap(), 1)
        );
        assert_general_properties(&model, &out);
    }
}

#[test]
fn general_candidates_satisfy_the_stated_relations() {
    let mut rng = Rng(0x5EED_0002);
    let mut strict = 0;
    for _ in 0..250 {
        let model = random_model(&mut rng, false);
        let out = evaluated(&model);
        assert_general_properties(&model, &out);
        if out.energy < out.b2 {
            strict += 1;
        }
    }
    assert!(strict > 50, "the generator reaches candidates with E < B2");
}

#[test]
fn explicit_zeros_order_and_numeral_forms_change_nothing() {
    let mut rng = Rng(0x5EED_0003);
    let zeros = ["0", "-0", "0.0", "0/7", "-000.000"];
    for round in 0..120 {
        let model = random_model(&mut rng, round % 2 == 0);
        let out = evaluated(&model);
        let d = model.d;
        let zero_entry = |key: &str, site: &Site, n: usize| {
            let (re, im) = (zeros[n % zeros.len()], zeros[(n / 5) % zeros.len()]);
            format!("{{\"im\":\"{im}\",\"{key}\":{site:?},\"re\":\"{re}\"}}")
        };
        // Entries of a field, reversed, written as unreduced fractions, with zero entries at unlisted sites.
        let mut salt = usize::try_from(rng.below(25)).unwrap();
        let mut padded = |field: &Field, key: &str, extra: Vec<Site>| -> String {
            let mut items: Vec<String> = field
                .iter()
                .rev()
                .map(|(site, (re, im))| {
                    let re = format!("{}/{}", re.numer() * 3, re.denom() * 3);
                    let im = format!("{}/{}", im.numer() * 10, im.denom() * 10);
                    format!("{{\"re\":\"{re}\",\"{key}\":{site:?},\"im\":\"{im}\"}}")
                })
                .collect();
            let extra: BTreeSet<Site> = extra.into_iter().collect();
            for site in extra {
                if !field.contains_key(&site) {
                    salt += 1;
                    items.insert(salt % (items.len() + 1), zero_entry(key, &site, salt));
                }
            }
            format!("[{}]", items.join(","))
        };
        let far_sites = |rng: &mut Rng| -> Vec<Site> {
            if d == 0 {
                vec![vec![]]
            } else {
                (0..3).map(|_| rng.site(d, 40)).collect()
            }
        };
        // Zero hops in opposite pairs at unlisted offsets (and the zero offset).
        let mut zero_offsets: Vec<Site> = vec![vec![0; d]];
        if d > 0 {
            let z: Site = (0..d).map(|i| 7 + i64::try_from(i).unwrap()).collect();
            zero_offsets.push(z.iter().map(|c| -c).collect());
            zero_offsets.push(z);
        }
        let hops = padded(&model.hops, "z", zero_offsets);
        let datum = padded(&model.datum, "x", far_sites(&mut rng));
        let candidate: Vec<String> = model
            .candidate
            .iter()
            .map(|c| padded(c, "x", far_sites(&mut rng)))
            .collect();
        let t = format!("{}/{}", model.t.numer() * 4, model.t.denom() * 4);
        let variant = format!(
            " {{\"digits\":{},\n\"candidate\":[{}],\t\"datum\":{},\"t\":\"{}\",\"hops\":{},\"d\":{},\r\n\
             \"format\":\"oscint-residual-input/0\"}}\n",
            model.digits,
            candidate.join(" , "),
            datum,
            t,
            hops,
            model.d
        );
        assert_ne!(variant, model.json());
        assert_eq!(
            evaluate(variant.as_bytes()).as_deref(),
            Ok(out.line.as_str()),
            "{variant}"
        );
    }
}

#[test]
fn conjugation_with_time_reversal_changes_nothing() {
    // Replacing t, h, f, v_j by -t, conj h, conj f, conj v_j conjugates every r_j (appendix A.8).
    let mut rng = Rng(0x5EED_0004);
    let conj = |field: &Field| -> Field {
        field
            .iter()
            .map(|(site, (re, im))| (site.clone(), (re.clone(), -im)))
            .collect()
    };
    for _ in 0..80 {
        let model = random_model(&mut rng, false);
        let mirrored = Model {
            d: model.d,
            hops: conj(&model.hops),
            t: -&model.t,
            datum: conj(&model.datum),
            candidate: model.candidate.iter().map(conj).collect(),
            digits: model.digits,
        };
        assert_eq!(evaluated(&model).line, evaluated(&mirrored).line);
    }
}

#[test]
fn up_is_minimal_near_squares() {
    // S empty, t = 0, f = 0: e0sq = |v_0|^2 and E = |v_1|^2 are whatever the input says.
    let mut rng = Rng(0x5EED_0005);
    for _ in 0..300 {
        let digits = u32::try_from(rng.below(8)).unwrap();
        let ten = num_traits::pow(BigInt::from(10), digits as usize);
        let k = BigInt::from(rng.below(5000));
        // A value on the grid, and one moved off it by a tiny amount in either direction.
        let on_grid = Q::new(k.clone(), ten.clone());
        let tiny = Q::new(BigInt::one(), num_traits::pow(BigInt::from(10), 40));
        let nudged = if rng.below(2) == 0 {
            &on_grid + &tiny
        } else {
            (&on_grid - &tiny).abs()
        };
        let field = |value: &Q| -> Field { [(vec![], (value.clone(), Q::zero()))].into_iter().collect() };
        let model = Model {
            d: 0,
            hops: Field::new(),
            t: Q::zero(),
            datum: Field::new(),
            candidate: vec![field(&on_grid), field(&nudged)],
            digits,
        };
        let out = evaluated(&model);
        assert_eq!(out.e0sq, &on_grid * &on_grid);
        assert_eq!(
            out.up_e0, on_grid,
            "the square of a grid point is rounded to that point"
        );
        assert_eq!(out.energy, &nudged * &nudged);
        let expected = if nudged > on_grid {
            &on_grid + Q::new(BigInt::one(), ten.clone())
        } else {
            on_grid.clone()
        };
        assert_eq!(out.up_energy, expected, "k = {k}, digits = {digits}");
        assert_general_properties(&model, &out);
    }
}

// ---------------------------------------------------------------------------------------------------------
// Hostile inputs: never a panic, never `internal`.
// ---------------------------------------------------------------------------------------------------------

/// Evaluates under `catch_unwind`; a panic fails the test, and so does an outcome outside the output line
/// and the six input classes.
fn guarded(input: &[u8]) -> Result<String, ResidualError> {
    let result = std::panic::catch_unwind(|| evaluate(input));
    let result =
        result.unwrap_or_else(|_| panic!("the evaluator panicked on an input of {} bytes", input.len()));
    if let Err(error) = &result {
        assert!(
            error.error_line().is_some(),
            "class {} on an input of {} bytes",
            error.class(),
            input.len()
        );
    }
    result
}

const VALID: &str = concat!(
    r#"{"format":"oscint-residual-input/0","d":1,"hops":[{"z":[1],"re":"1/2","im":"1/3"},"#,
    r#"{"z":[-1],"re":"0.5","im":"-1/3"},{"z":[0],"re":"-2","im":"0"}],"t":"3/7","#,
    r#""datum":[{"x":[0],"re":"1","im":"0"},{"x":[2],"re":"0","im":"-5/4"}],"#,
    r#""candidate":[[{"x":[0],"re":"1","im":"0"}],[{"x":[1],"re":"1/9","im":"2"},{"x":[-1],"re":"0","im":"1"}]],"#,
    r#""digits":8}"#
);

fn with(key_and_old: &str, new: &str) -> Vec<u8> {
    assert!(VALID.contains(key_and_old), "{key_and_old}");
    VALID.replacen(key_and_old, new, 1).into_bytes()
}

#[test]
fn hostile_inputs_never_panic() {
    use ResidualError::{InputRange, InputSchema, InputSyntax, ResourceLimit};
    assert!(guarded(VALID.as_bytes()).is_ok());

    // Truncated JSON: every proper prefix.
    for end in 0..VALID.len() {
        assert_eq!(
            guarded(&VALID.as_bytes()[..end]),
            Err(InputSyntax),
            "prefix of {end} bytes"
        );
    }

    // Deep nesting, closed and unclosed, arrays and objects, up to the byte cap.
    for depth in [33usize, 1000, 100_000, MAX_INPUT_BYTES / 2] {
        let open = "[".repeat(depth);
        assert_eq!(guarded(open.as_bytes()), Err(InputSyntax));
        assert_eq!(
            guarded(format!("{open}{}", "]".repeat(depth)).as_bytes()),
            Err(InputSyntax)
        );
    }
    assert_eq!(guarded("[".repeat(MAX_INPUT_BYTES).as_bytes()), Err(InputSyntax));
    assert_eq!(guarded("{\"a\":".repeat(150_000).as_bytes()), Err(InputSyntax));
    assert_eq!(
        guarded(format!("{}0{}", "[".repeat(32), "]".repeat(32)).as_bytes()),
        Err(InputSchema)
    );
    assert_eq!(
        guarded(with("\"digits\":8", "\"digits\":[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[").as_slice()),
        Err(InputSyntax)
    );

    // Huge numerals.
    let digits = |n: usize| "7".repeat(n);
    assert_eq!(guarded(digits(MAX_INPUT_BYTES).as_bytes()), Err(InputSyntax));
    assert_eq!(guarded(format!("-{}", digits(301)).as_bytes()), Err(InputSyntax));
    assert_eq!(guarded(digits(300).as_bytes()), Err(InputSchema));
    assert_eq!(
        guarded(&with("\"d\":1", &format!("\"d\":{}", digits(300)))),
        Err(InputSchema)
    );
    assert_eq!(
        guarded(&with("\"d\":1", &format!("\"d\":-{}", digits(300)))),
        Err(InputRange)
    );
    assert_eq!(
        guarded(&with("\"digits\":8", &format!("\"digits\":{}", digits(300)))),
        Err(ResourceLimit)
    );
    assert_eq!(
        guarded(&with("\"digits\":8", &format!("\"digits\":{}", digits(301)))),
        Err(InputSyntax)
    );
    assert_eq!(
        guarded(&with("\"x\":[2]", &format!("\"x\":[{}]", digits(300)))),
        Err(ResourceLimit)
    );
    assert_eq!(
        guarded(&with("\"x\":[2]", &format!("\"x\":[-{}]", digits(19)))),
        Err(ResourceLimit)
    );
    assert_eq!(
        guarded(&with("\"z\":[0]", "\"z\":[9223372036854775808]")),
        Err(ResourceLimit)
    );
    let big = digits(900_000);
    for (numeral, class) in [
        (big.clone(), ResourceLimit),
        (format!("-{big}"), ResourceLimit),
        (format!("1/{big}"), ResourceLimit),
        (format!("0.{big}"), ResourceLimit),
        (format!("{big}/0"), InputSchema),
        (format!("1/{}", "0".repeat(900_000)), InputSchema),
        (format!("{big}e5"), InputSchema),
        (format!("{big}."), InputSchema),
    ] {
        assert_eq!(
            guarded(&with("\"t\":\"3/7\"", &format!("\"t\":\"{numeral}\""))),
            Err(class)
        );
    }
    assert_eq!(
        guarded(&with(
            "\"t\":\"3/7\"",
            &format!("\"t\":{0}.5e{0}", digits(400_000))
        )),
        Err(InputSyntax)
    );
    for token in [
        "1e999999999",
        "-1E-5",
        "0.1",
        "1.",
        "01",
        "+1",
        "-",
        "- 1",
        "0x10",
        "1_0",
        "Infinity",
        "-Infinity",
        "NaN",
    ] {
        assert_eq!(
            guarded(&with("\"digits\":8", &format!("\"digits\":{token}"))),
            Err(InputSyntax),
            "{token}"
        );
    }

    // Invalid UTF-8, a byte-order mark, UTF-16.
    let splice = |at: &str, bytes: &[u8]| -> Vec<u8> {
        let position = VALID.find(at).expect("anchor");
        let mut out = VALID.as_bytes()[..position].to_vec();
        out.extend_from_slice(bytes);
        out.extend_from_slice(&VALID.as_bytes()[position..]);
        out
    };
    let bad_sequences: [&[u8]; 9] = [
        b"\xFF",
        b"\x80",
        b"\xC0\x80",
        b"\xC3",
        b"\xE2\x82",
        b"\xED\xA0\x80",
        b"\xF4\x90\x80\x80",
        b"\xF8\x88\x80\x80\x80",
        b"\xFE",
    ];
    for bad in bad_sequences {
        for anchor in ["{\"format\"", "oscint-residual-input", "\"d\":1", "3/7", "}"] {
            assert_eq!(
                guarded(&splice(anchor, bad)),
                Err(InputSyntax),
                "{bad:?} before {anchor}"
            );
        }
        let mut tail = VALID.as_bytes().to_vec();
        tail.extend_from_slice(bad);
        assert_eq!(guarded(&tail), Err(InputSyntax));
        assert_eq!(guarded(bad), Err(InputSyntax));
    }
    assert_eq!(guarded(&splice("{\"format\"", b"\xEF\xBB\xBF")), Err(InputSyntax));
    let utf16: Vec<u8> = VALID.encode_utf16().flat_map(u16::to_le_bytes).collect();
    assert_eq!(guarded(&utf16), Err(InputSyntax));
    let mut utf16_bom = vec![0xFF, 0xFE];
    utf16_bom.extend_from_slice(&utf16);
    assert_eq!(guarded(&utf16_bom), Err(InputSyntax));
    // Valid multi-byte UTF-8 in a string is syntax-clean and fails later, on the shape.
    assert_eq!(
        guarded(&splice("3/7", "\u{FF11}\u{1F600}".as_bytes())),
        Err(InputSchema)
    );

    // NUL bytes and other control characters.
    for anchor in [
        "{\"format\"",
        "oscint-residual-input",
        "\"d\":1",
        "3/7",
        ":8}",
        "}",
    ] {
        for control in [0u8, 1, 0x1F] {
            assert_eq!(
                guarded(&splice(anchor, &[control])),
                Err(InputSyntax),
                "{control} before {anchor}"
            );
        }
    }
    assert_eq!(guarded(&[0]), Err(InputSyntax));
    assert_eq!(guarded(&vec![0u8; MAX_INPUT_BYTES]), Err(InputSyntax));
    assert_eq!(guarded(&splice("3/7", b"\\u0000")), Err(InputSchema));
    assert_eq!(
        guarded(&with("\"digits\":8", "\"digits\\u0000\":8")),
        Err(InputSchema)
    );
    assert_eq!(
        guarded(&with("\"digits\":8", "\"digits\":8,\"\\u0000\":null")),
        Err(InputSchema)
    );

    // Escapes.
    for (escape, class) in [
        ("\\ud800", InputSyntax),
        ("\\udc00", InputSyntax),
        ("\\ud800\\u0041", InputSyntax),
        ("\\ud800\\ud800", InputSyntax),
        ("\\udbff\\udfff", InputSchema),
        ("\\uD83D\\uDE00", InputSchema),
        ("\\u12", InputSyntax),
        ("\\u12G4", InputSyntax),
        ("\\x41", InputSyntax),
        ("\\", InputSyntax),
    ] {
        assert_eq!(guarded(&splice("3/7", escape.as_bytes())), Err(class), "{escape}");
    }
    assert!(guarded(&splice("3/7", b"\\u0033")).is_ok(), "the numeral 33/7");
    // Escapes are decoded before the numeral grammar is applied: "\u0033\/7" is the numeral 3/7.
    assert_eq!(
        guarded(&with("\"t\":\"3/7\"", "\"t\":\"\\u0033\\/7\"")),
        guarded(VALID.as_bytes())
    );

    // Other malformed texts.
    for junk in [
        "",
        " ",
        "\n",
        "{",
        "}",
        "[",
        "]",
        "{]",
        "[}",
        ",",
        ":",
        "\"",
        "\"\\",
        "{\"a\"}",
        "{\"a\":}",
        "{:1}",
        "[1,]",
        "[,1]",
        "{\"a\":1,}",
        "tru",
        "truee",
        "nul",
        "True",
        "'a'",
        "{\"a\":1}{\"a\":1}",
        "[] []",
        "// x\n{}",
        "/* x */{}",
        "{\"a\":1,\"a\":2}",
        "{\"a\":{\"b\":1,\"b\":1}}",
        "\u{feff}{}",
        "\u{a0}{}",
        "\u{2028}[]",
    ] {
        assert_eq!(guarded(junk.as_bytes()), Err(InputSyntax), "{junk:?}");
    }
    for shape in [
        "{}",
        "[]",
        "null",
        "true",
        "false",
        "0",
        "-0",
        "\"\"",
        "[{}]",
        "{\"format\":null}",
    ] {
        assert_eq!(guarded(shape.as_bytes()), Err(InputSchema), "{shape:?}");
    }

    // Random damage to a valid text: any of the six classes or a success, never a panic or `internal`.
    let mut rng = Rng(0x5EED_0006);
    let pool: &[u8] = b"\x00\xff\x80{}[]\",:-0123456789/.eE+\\u tfn";
    for _ in 0..6000 {
        let mut bytes = VALID.as_bytes().to_vec();
        for _ in 0..=rng.below(3) {
            let position = usize::try_from(rng.below(bytes.len() as u64)).unwrap();
            let byte = pool[usize::try_from(rng.below(pool.len() as u64)).unwrap()];
            match rng.below(3) {
                0 => bytes[position] = byte,
                1 => bytes.insert(position, byte),
                _ => {
                    bytes.remove(position);
                }
            }
        }
        let _ = guarded(&bytes);
    }
}

#[test]
fn hostile_inputs_through_the_example_binary() {
    let deep = "[".repeat(MAX_INPUT_BYTES);
    let huge_number = "7".repeat(MAX_INPUT_BYTES);
    let huge_numeral = with("\"t\":\"3/7\"", &format!("\"t\":\"{}\"", "7".repeat(900_000)));
    let cases: [(&[u8], i32, &str); 9] = [
        (b"", 1, "input-syntax"),
        (&VALID.as_bytes()[..VALID.len() / 2], 1, "input-syntax"),
        (deep.as_bytes(), 1, "input-syntax"),
        (huge_number.as_bytes(), 1, "input-syntax"),
        (&huge_numeral, 2, "resource-limit"),
        (b"\xFF\xFE{\x00}\x00", 1, "input-syntax"),
        (b"{\"format\":\"\x00\"}", 1, "input-syntax"),
        (b"\x00\x00\x00\x00", 1, "input-syntax"),
        (b"{\"format\":\"\\u0000\"}", 1, "input-schema"),
    ];
    for (input, exit, class) in cases {
        assert_eq!(
            run_stdin(input),
            (exit, error_line(class)),
            "{class}, {} bytes",
            input.len()
        );
        let path = scratch("hostile.input", input);
        assert_eq!(run(&[path.as_os_str()], b""), (exit, error_line(class)));
    }
}

// ---------------------------------------------------------------------------------------------------------
// The command line (section 8) and the separation from the certificate checker.
// ---------------------------------------------------------------------------------------------------------

#[test]
fn command_line_shape() {
    let os = std::ffi::OsStr::new;
    let expected = evaluate(VALID.as_bytes()).expect("the valid text evaluates");
    // No argument and `-` read standard input; PATH reads the file and ignores standard input.
    assert_eq!(run(&[], VALID.as_bytes()), (0, expected.clone().into_bytes()));
    assert_eq!(
        run(&[os("-")], VALID.as_bytes()),
        (0, expected.clone().into_bytes())
    );
    let path = scratch("valid.input", VALID.as_bytes());
    assert_eq!(run(&[path.as_os_str()], b"garbage"), (0, expected.into_bytes()));
    // Help: exit code 0, the words "development only" on standard output.
    for flag in ["-h", "--help"] {
        let (exit, stdout) = run(&[os(flag)], b"");
        assert_eq!(exit, 0);
        assert!(String::from_utf8(stdout)
            .expect("ASCII")
            .contains("development only"));
    }
    // Usage errors: exit code 3, nothing on standard output.
    let usage: [&[&str]; 8] = [
        &["-x"],
        &["--version"],
        &["--"],
        &["-h", "-h"],
        &["a", "b"],
        &["-", "-"],
        &["--help", "x"],
        &["--digits=6"],
    ];
    for args in usage {
        let args: Vec<&std::ffi::OsStr> = args.iter().map(|a| os(a)).collect();
        assert_eq!(run(&args, VALID.as_bytes()), (3, Vec::new()), "{args:?}");
    }
    // Transport: a file that cannot be read; exit code 3, nothing on standard output.
    let missing = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("residual/does-not-exist.input");
    assert_eq!(run(&[missing.as_os_str()], VALID.as_bytes()), (3, Vec::new()));
    let directory = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    assert_eq!(run(&[directory.as_os_str()], VALID.as_bytes()), (3, Vec::new()));
}

#[test]
fn a_failed_read_is_transport() {
    struct Broken;
    impl std::io::Read for Broken {
        fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
            Err(std::io::Error::other("broken"))
        }
    }
    assert_eq!(read_input(Broken), Err(ResidualError::Transport));
    assert_eq!(ResidualError::Transport.error_line(), None);
    assert_eq!(read_input(&b"abc"[..]), Ok(b"abc".to_vec()));
    assert_eq!(
        read_input(&vec![b' '; MAX_INPUT_BYTES][..]).map(|b| b.len()),
        Ok(MAX_INPUT_BYTES)
    );
}

#[test]
fn the_evaluator_is_not_a_certificate_kind_and_issues_no_verdict() {
    assert!(oscint_cert::kinds().iter().all(|kind| !kind.contains("residual")));
    let (stored, _) = load_cases();
    for case in &stored {
        let (_, stdout) = outcome_of(&evaluate(&case.input));
        let stdout = String::from_utf8(stdout).expect("ASCII");
        for word in ["CERTIFIED", "REJECTED", "UNRESOLVED", "verdict", "status", "kind"] {
            assert!(!stdout.contains(word), "{}: {word}", case.id);
        }
        if case.exit == 0 {
            assert!(stdout.contains("\"development_only\":true"));
        }
    }
    // The certificate checker has no such command.
    let output = Command::new(env!("CARGO_BIN_EXE_oscint-cert"))
        .arg("residual")
        .output()
        .expect("the checker starts");
    assert_eq!(output.status.code(), Some(3));
    assert!(output.stdout.is_empty());
}
