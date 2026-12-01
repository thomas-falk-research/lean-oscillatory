// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]
//! `guard [--count] ROOT`: lexical tripwire over the library sources under ROOT (the repository root).
//!
//! Scans `OscInt.lean`, `OscInt/**`, `Blueprint.lean`, `Blueprint/**` (comments and literals stripped) and fails
//! on any forbidden token, on a `def <X>Statement` in `OscInt/Statements/` without its
//! `theorem statement_pin_<X>`, and on any import of the `Challenge` library. With `--count` prints only the
//! number of `theorem`/`lemma` declarations under `OscInt.lean` and `OscInt/` (compared by `audit` with the
//! number of theorems the Lean-side audit enumerates); a library source that cannot be listed or read makes that
//! count untrustworthy, so `--count` then exits 1 (session 19 audit).

use oscint_tools::lexer::{find_word, strip};
use std::fs;
use std::path::{Path, PathBuf};

pub const FORBIDDEN: &[&str] = &[
    "sorry", "admit", "native_decide", "native", "axiom", "opaque", "unsafe", "implemented_by", "extern",
    "macro_rules", "macro", "notation", "infix", "infixl", "infixr", "prefix", "postfix", "syntax", "elab",
    "run_cmd", "run_meta", "run_elab", "run_tac", "by_elab", "#eval", "initialize", "debug.skipKernelTC",
    "withOptions", "addDecl", "addAndCompile", "attribute",
    // Whole-word matching misses these longer commands that run or register code (adversarial review ACCEPT-R5,
    // finding B6, 2026-11-30): `elab_rules` is not the word `elab`, nor `builtin_initialize` the word `initialize`.
    "builtin_initialize", "elab_rules", "declare_syntax_cat", "simproc", "dsimproc", "simproc_decl", "dsimproc_decl",
];

/// Every `.lean` file under `root`, recursively, sorted per directory. A directory or entry that cannot be read is
/// reported in `errs` (and so becomes a violation), never skipped (session 18, REP-A: the earlier version skipped an
/// unreadable directory and dropped unreadable entries through `.flatten()`).
fn lean_files(root: &Path, out: &mut Vec<PathBuf>, errs: &mut Vec<String>) {
    let rd = match fs::read_dir(root) {
        Ok(rd) => rd,
        Err(e) => {
            errs.push(format!("{}: cannot be listed: {e}", root.display()));
            return;
        }
    };
    let mut v = Vec::new();
    for e in rd {
        match e {
            Ok(e) => v.push(e.path()),
            Err(e) => errs.push(format!("{}: unreadable entry: {e}", root.display())),
        }
    }
    v.sort();
    for p in v {
        let lean = p.extension().is_some_and(|e| e == "lean");
        // `metadata` follows symlinks, as `is_dir` did; but its error is no longer read as "not a directory" and
        // dropped (session 19 audit): a symlink loop or an entry whose type cannot be determined is reported. A
        // dangling symlink has nothing to recurse into; a `.lean` one is read, and reported, by the caller.
        match fs::metadata(&p) {
            Ok(m) if m.is_dir() => lean_files(&p, out, errs),
            Ok(_) => {
                if lean {
                    out.push(p);
                }
            }
            Err(e) if lean || e.kind() == std::io::ErrorKind::NotFound => {
                if lean {
                    out.push(p);
                }
            }
            Err(e) => errs.push(format!("{}: cannot be inspected: {e}", p.display())),
        }
    }
}

pub struct Report {
    pub violations: Vec<String>,
    /// The listing and read errors among `violations`: with any, `theorems` is not a count of the library.
    pub source_errors: Vec<String>,
    pub theorems: usize,
    pub files: usize,
}

pub fn scan(root: &Path) -> Report {
    let mut files = Vec::new();
    for f in ["OscInt.lean", "Blueprint.lean"] {
        // Only absence is optional (session 19 audit: `exists()` is also false for a dangling symlink or a path
        // whose metadata cannot be read, which skipped the file without a word); anything else is read below, where
        // a failure is a violation.
        match fs::symlink_metadata(root.join(f)) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            _ => files.push(root.join(f)),
        }
    }
    let mut source_errors = Vec::new();
    lean_files(&root.join("OscInt"), &mut files, &mut source_errors);
    lean_files(&root.join("Blueprint"), &mut files, &mut source_errors);
    let mut violations = Vec::new();
    let mut theorems = 0;
    for f in &files {
        let rel = f.strip_prefix(root).unwrap_or(f).display().to_string();
        let src = match fs::read_to_string(f) {
            Ok(s) => s,
            Err(e) => {
                source_errors.push(format!("{rel}: unreadable: {e}"));
                continue;
            }
        };
        violations.extend(check_source(&rel, &src));
        if rel == "OscInt.lean" || rel.starts_with("OscInt/") {
            let s = strip(&src);
            theorems += find_word(&s, "theorem").len() + find_word(&s, "lemma").len();
        }
    }
    violations.extend(check_statement_types(root));
    violations.splice(0..0, source_errors.iter().cloned());
    Report { violations, source_errors, theorems, files: files.len() }
}

/// Every theorem named in a `comparator*.json` that the library declares must have an `#assert_type_is` line in
/// `StatementTypes.lean` (unproved challenge theorems are not yet in the library).
pub fn check_statement_types(root: &Path) -> Vec<String> {
    let mut cfgs: Vec<PathBuf> = Vec::new();
    match fs::read_dir(root) {
        Ok(rd) => {
            for e in rd {
                match e {
                    Ok(e) => cfgs.push(e.path()),
                    Err(e) => return vec![format!("{}: unreadable entry: {e}", root.display())],
                }
            }
        }
        Err(e) => return vec![format!("{}: cannot be listed: {e}", root.display())],
    }
    cfgs.retain(|p| p.file_name().is_some_and(|n| {
        let n = n.to_string_lossy();
        n.starts_with("comparator") && n.ends_with(".json")
    }));
    cfgs.sort();
    cfgs.iter().flat_map(|p| check_config(root, p)).collect()
}

/// Fails closed (session 19 audit): an absent `StatementTypes.lean` is read as empty (so every declared theorem
/// lacks its line), but one that cannot be read is a violation, not an empty file; a configuration without a
/// `theorem_names` array of strings is a violation, not an empty list.
fn check_config(root: &Path, path: &Path) -> Vec<String> {
    let cfg = match fs::read_to_string(path) {
        Ok(c) => c,
        Err(e) => return vec![format!("{}: unreadable: {e}", path.display())],
    };
    let st = match oscint_tools::sys::read_if_present(&root.join("StatementTypes.lean")) {
        Ok(s) => s.unwrap_or_default(),
        Err(e) => return vec![format!("StatementTypes.lean: unreadable: {e}")],
    };
    let lib = match lean_sources_text(root) {
        Ok(l) => l,
        Err(errs) => return errs,
    };
    let Ok(j) = oscint_tools::json::parse(&cfg) else { return vec![format!("{}: not valid JSON", path.display())] };
    let Some(names) = j.get("theorem_names").and_then(|v| v.as_arr()) else {
        return vec![format!("{}: no `theorem_names` array", path.display())];
    };
    let Some(names) = names.iter().map(|n| n.as_str()).collect::<Option<Vec<&str>>>() else {
        return vec![format!("{}: `theorem_names` has an entry that is not a string", path.display())];
    };
    names
        .into_iter()
        .filter(|n| declared(&lib, n))
        .filter(|n| !st.lines().any(|l| l.split_whitespace().take(2).eq(["#assert_type_is", n])))
        .map(|n| format!("StatementTypes.lean: no `#assert_type_is {n} …` for a declared theorem named in {}", path.display()))
        .collect()
}

/// Concatenated stripped sources of the library (`OscInt.lean`, `OscInt/**`).
/// Fails on a file or directory that cannot be read: a skipped file could hide a declared theorem whose
/// `#assert_type_is` line is then not required (REP-A).
fn lean_sources_text(root: &Path) -> Result<String, Vec<String>> {
    let mut files = vec![root.join("OscInt.lean")];
    let mut errs = Vec::new();
    lean_files(&root.join("OscInt"), &mut files, &mut errs);
    let mut texts = Vec::new();
    for f in &files {
        match fs::read_to_string(f) {
            Ok(s) => texts.push(strip(&s)),
            Err(e) => errs.push(format!("{}: unreadable: {e}", f.display())),
        }
    }
    if errs.is_empty() { Ok(texts.join("\n")) } else { Err(errs) }
}

/// Whether `OscInt.x` is declared as `theorem x` (inside `namespace OscInt`) or `theorem OscInt.x`.
fn declared(lib: &str, full: &str) -> bool {
    let short = full.rsplit('.').next().unwrap_or(full);
    lib.lines().any(|l| {
        let t: Vec<&str> = l.split_whitespace().collect();
        t.windows(2).any(|w| w[0] == "theorem" && (w[1] == short || w[1] == full))
    })
}

pub fn check_source(rel: &str, src: &str) -> Vec<String> {
    let s = strip(src);
    let mut v = Vec::new();
    for w in FORBIDDEN {
        for ln in find_word(&s, w) {
            v.push(format!("{rel}:{ln}: forbidden token `{w}`"));
        }
    }
    for (ln, line) in s.lines().enumerate() {
        let toks: Vec<&str> = line.split(|c: char| c.is_whitespace() || c == '[' || c == ']').filter(|t| !t.is_empty()).collect();
        if toks.windows(2).any(|w| w == ["local", "instance"]) {
            v.push(format!("{rel}:{}: forbidden `local instance`", ln + 1));
        }
        // Metaprogramming from inside a proof file (adversarial review 2026-11-06, MAJOR 1): `open Lean`, any
        // `Lean.`-qualified identifier, and `set_option` other than a per-declaration heartbeat/recursion limit.
        if toks.windows(2).any(|w| w[0] == "open" && (w[1] == "Lean" || w[1].starts_with("Lean."))) {
            v.push(format!("{rel}:{}: forbidden `open Lean`", ln + 1));
        }
        if toks.iter().any(|t| t.trim_start_matches(['(', '@', '`', '!']).starts_with("Lean.")) && toks.first() != Some(&"import") {
            v.push(format!("{rel}:{}: forbidden `Lean.`-qualified identifier", ln + 1));
        }
        // ACCEPT-R5, finding B6 (2026-11-30, reproduced by the lead): `import Mathlib`, `namespace Lean` and an
        // attribute `@[command_elab Parser.Command.check]` registered an elaborator that ran arbitrary code while the
        // file was elaborated, and none of the rules above saw it. So: no `@[…]` attribute syntax at all (no file
        // used one), and no bare `Lean` token (`namespace Lean`, `export Lean`, `open … Lean`) or `_root_.Lean`
        // anywhere but an import line.
        if line.contains("@[") {
            v.push(format!("{rel}:{}: forbidden attribute syntax `@[…]` (an attribute can register an elaborator)", ln + 1));
        }
        if toks.first() != Some(&"import")
            && toks.iter().any(|t| {
                let u = t.trim_start_matches(['(', '@', '`', '!']).trim_end_matches([')', ',']);
                u == "Lean" || u.contains("_root_.Lean")
            })
        {
            v.push(format!("{rel}:{}: forbidden `Lean` namespace token (`namespace Lean`, `export Lean`, `_root_.Lean`)", ln + 1));
        }
        for (i, t) in toks.iter().enumerate() {
            if *t == "set_option" {
                let ok = matches!(toks.get(i + 1), Some(&"maxHeartbeats") | Some(&"maxRecDepth"))
                    && toks.get(i + 3) == Some(&"in");
                if !ok {
                    v.push(format!("{rel}:{}: `set_option` allowed only as `set_option maxHeartbeats N in`", ln + 1));
                }
            }
        }
        if toks.first() == Some(&"import") && toks.iter().skip(1).any(|t| *t == "Challenge" || t.starts_with("Challenge.")) {
            v.push(format!("{rel}:{}: imports the Challenge library", ln + 1));
        }
        if toks.windows(3).any(|w| w[0].trim_start_matches(['(', '@']).starts_with("ContDiff") && w[2].trim_end_matches(')') == "⊤") {
            v.push(format!("{rel}:{}: `ContDiff … ⊤` is analytic (ω) in this Mathlib; write `∞` for C^∞", ln + 1));
        }
        if toks.first() == Some(&"import") && toks.iter().skip(1).any(|t| *t == "Lean" || t.starts_with("Lean.")) {
            v.push(format!("{rel}:{}: imports Lean's metaprogramming library", ln + 1));
        }
    }
    if rel == "OscInt.lean" {
        for (ln, line) in s.lines().enumerate() {
            let t = line.trim();
            if !t.is_empty() && !t.starts_with("import ") {
                v.push(format!("{rel}:{}: the root module may only import (it is not replayed on its own)", ln + 1));
            }
        }
    }
    if rel.starts_with("OscInt/Statements/") {
        let toks: Vec<&str> = s.split_whitespace().collect();
        for w in toks.windows(2) {
            if w[0] == "def" {
                if let Some(x) = w[1].strip_suffix("Statement") {
                    let pin = format!("statement_pin_{x}");
                    let want = [ "theorem", pin.as_str(), ":", w[1], "=", w[1], ":=", "rfl" ];
                    if !toks.windows(want.len()).any(|t| t == want) {
                        v.push(format!("{rel}: `{}` has no `theorem {pin} : {} = {} := rfl`", w[1], w[1], w[1]));
                    }
                }
            }
        }
    }
    v
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (count, root) = match args.as_slice() {
        [r] => (false, r.clone()),
        [f, r] if f == "--count" => (true, r.clone()),
        _ => {
            eprintln!("usage: guard [--count] ROOT");
            std::process::exit(2);
        }
    };
    let rep = scan(Path::new(&root));
    if count {
        if !rep.source_errors.is_empty() {
            for e in &rep.source_errors {
                eprintln!("guard: {e}");
            }
            eprintln!("guard: FAIL: {} source(s) could not be listed or read; no count", rep.source_errors.len());
            std::process::exit(1);
        }
        println!("{}", rep.theorems);
        return;
    }
    for v in &rep.violations {
        println!("guard: {v}");
    }
    if rep.files == 0 {
        println!("guard: FAIL: no Lean sources found under {root}");
        std::process::exit(1);
    }
    if !rep.violations.is_empty() {
        println!("guard: FAIL: {} violation(s) in {} file(s)", rep.violations.len(), rep.files);
        std::process::exit(1);
    }
    println!("guard: ok: {} file(s), 0 violations, {} theorem declaration(s)", rep.files, rep.theorems);
}

#[cfg(test)]
mod tests {
    use super::*;
    // REP-A (session 18): a library path that cannot be listed is a violation, not an empty library.
    #[test]
    fn listing_errors_are_violations() {
        let d = std::env::temp_dir().join(format!("oscint-guard-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(d.join("OscInt")).unwrap();
        fs::write(d.join("OscInt/A.lean"), "theorem a : True := trivial\n").unwrap();
        fs::write(d.join("Blueprint"), "a file where a directory is expected").unwrap();
        let rep = scan(&d);
        assert_eq!(rep.files, 1);
        assert!(rep.violations.iter().any(|v| v.contains("Blueprint") && v.contains("cannot be listed")), "{:?}", rep.violations);
        let mut out = Vec::new();
        let mut errs = Vec::new();
        lean_files(&d.join("Blueprint"), &mut out, &mut errs);
        assert!(out.is_empty() && errs.len() == 1);
        let _ = fs::remove_dir_all(d);
    }
    fn scratch(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("oscint-guard-test-{tag}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(d.join("OscInt")).unwrap();
        fs::create_dir_all(d.join("Blueprint")).unwrap();
        fs::write(d.join("OscInt/A.lean"), "theorem a : True := trivial\n").unwrap();
        d
    }
    fn has(rep: &Report, needle: &str) -> bool {
        rep.violations.iter().any(|v| v.contains(needle))
    }
    // E-5 (session 19): an unreadable configuration and an unreadable source are violations. As root, file
    // permissions do not bind, so the configuration is a directory and the source is not UTF-8 (and, below, a
    // dangling symlink).
    #[test]
    fn unreadable_config_and_source_are_violations() {
        let d = scratch("unreadable");
        assert!(scan(&d).violations.is_empty()); // control
        fs::create_dir_all(d.join("comparator-X.json")).unwrap();
        let rep = scan(&d);
        assert!(has(&rep, "comparator-X.json: unreadable"), "{:?}", rep.violations);
        fs::remove_dir_all(d.join("comparator-X.json")).unwrap();
        fs::write(d.join("OscInt/B.lean"), b"theorem b : True := trivial -- \xff\n").unwrap();
        let rep = scan(&d);
        assert!(has(&rep, "OscInt/B.lean: unreadable"), "{:?}", rep.violations);
        let _ = fs::remove_dir_all(&d);
    }
    // Session 19 audit: `exists()` skipped a root module that is a dangling symlink; only absence is optional.
    #[cfg(unix)]
    #[test]
    fn dangling_root_module_is_a_violation() {
        let d = scratch("root");
        assert!(scan(&d).violations.is_empty()); // control: absent OscInt.lean is optional
        std::os::unix::fs::symlink(d.join("nowhere.lean"), d.join("OscInt.lean")).unwrap();
        let rep = scan(&d);
        assert!(has(&rep, "OscInt.lean: unreadable"), "{:?}", rep.violations);
        let _ = fs::remove_dir_all(&d);
    }
    // Session 19 audit: an entry whose type cannot be determined (a symlink loop) was read by `is_dir` as "not a
    // directory" and, without a `.lean` extension, dropped; it is a violation now.
    #[cfg(unix)]
    #[test]
    fn uninspectable_entry_is_a_violation() {
        let d = scratch("loop");
        std::os::unix::fs::symlink("loop", d.join("OscInt/loop")).unwrap();
        let rep = scan(&d);
        assert!(has(&rep, "cannot be inspected"), "{:?}", rep.violations);
        // a dangling symlink without the extension has nothing to scan: no violation, as before
        fs::remove_file(d.join("OscInt/loop")).unwrap();
        std::os::unix::fs::symlink("nowhere", d.join("OscInt/dangling")).unwrap();
        assert!(scan(&d).violations.is_empty());
        let _ = fs::remove_dir_all(&d);
    }
    // Session 19 audit: StatementTypes.lean that cannot be read was read as empty; a configuration without a
    // `theorem_names` array of strings was read as naming nothing. Both are violations now.
    #[test]
    fn statement_types_and_configs_fail_closed() {
        let d = scratch("types");
        fs::write(d.join("OscInt.lean"), "import OscInt.A\n").unwrap();
        fs::write(d.join("comparator.json"), "{\"theorem_names\": [\"OscInt.zzz\"]}").unwrap();
        assert!(check_statement_types(&d).is_empty()); // control: undeclared, absent StatementTypes.lean
        fs::create_dir_all(d.join("StatementTypes.lean")).unwrap();
        let v = check_statement_types(&d);
        assert!(v.iter().any(|v| v.contains("StatementTypes.lean: unreadable")), "{v:?}");
        fs::remove_dir_all(d.join("StatementTypes.lean")).unwrap();
        for bad in ["{}", "{\"theorem_names\": \"OscInt.zzz\"}", "{\"theorem_names\": [\"OscInt.zzz\", 1]}"] {
            fs::write(d.join("comparator.json"), bad).unwrap();
            let v = check_statement_types(&d);
            assert!(v.iter().any(|v| v.contains("comparator.json") && v.contains("theorem_names")), "{bad}: {v:?}");
        }
        fs::write(d.join("comparator.json"), "not json").unwrap();
        assert!(check_statement_types(&d).iter().any(|v| v.contains("comparator.json: not valid JSON")));
        let _ = fs::remove_dir_all(&d);
    }
    #[test]
    fn negative_controls() {
        for bad in [
            "theorem t : 1 = 1 := by sorry",
            "axiom bad : False",
            "theorem t : True := by native_decide",
            "theorem t : True := by decide +native",
            "attribute [local instance] Classical.propDecidable",
            "set_option debug.skipKernelTC true in\ntheorem t : False := x",
            "notation \"X\" => 1",
            "elab \"x\" : term => pure default",
            "import Challenge.S1",
            "import Lean.Elab.Command",
            "theorem t : True := by run_tac pure ()",
            "open Lean Elab Tactic in\ntheorem t : True := trivial",
            "theorem t : True := by exact (Lean.Elab.Tactic.evalTactic default |> fun _ => trivial)",
            "set_option pp.all true in\ntheorem t : True := trivial",
            "set_option maxHeartbeats 400000\ntheorem t : True := trivial",
            "attribute [simp] foo",
            "def P : Prop := ∀ f : ℝ → ℝ, ContDiff ℝ ⊤ f",
            "theorem t (h : ContDiffOn ℝ ⊤ f s) : True := trivial",
            "run_meta pure ()",
            "@[implemented_by f] def g := 1",
            // ACCEPT-R5 B6: the construction that ran code under the old rules, and its variants
            "import Mathlib\nnamespace Lean\n@[command_elab Parser.Command.check]\ndef probe : Elab.Command.CommandElab := fun _ => do\n  IO.println \"x\"\nend Lean\n#check Nat",
            "@[simp] theorem t : True := trivial",
            "namespace Lean\nend Lean",
            "export Lean (Elab)",
            "open _root_.Lean in\ntheorem t : True := trivial",
            "theorem t : True := by exact (_root_.Lean.Elab.x)",
            "builtin_initialize foo : Nat ← pure 1",
            "elab_rules : term | _ => pure default",
            "declare_syntax_cat foo",
            "simproc s (x) := fun _ => pure .continue",
        ] {
            assert!(!check_source("OscInt/X.lean", bad).is_empty(), "missed: {bad}");
        }
    }
    #[test]
    fn positive_controls() {
        for ok in [
            "-- sorry in a comment\ntheorem t : 1 = 1 := rfl",
            "/- axiom -/ def s := \"sorry\"",
            "theorem sorryFree' : True := trivial",
            "set_option maxHeartbeats 400000 in\ntheorem t : True := trivial",
            "-- @[simp] and namespace Lean in a comment\ntheorem leanFree : True := trivial",
            "theorem t : True := by simp",
        ] {
            assert!(check_source("OscInt/X.lean", ok).is_empty(), "false positive: {ok}");
        }
    }
    #[test]
    fn root_module_imports_only() {
        assert!(check_source("OscInt.lean", "import OscInt.Basic\n\nimport OscInt.X\n").is_empty());
        assert_eq!(check_source("OscInt.lean", "import OscInt.Basic\ntheorem t : True := trivial\n").len(), 1);
    }
    #[test]
    fn statement_pins() {
        let good = "def FooStatement : Prop := True\ntheorem statement_pin_Foo : FooStatement = FooStatement := rfl";
        assert!(check_source("OscInt/Statements/Foo.lean", good).is_empty());
        let bad = "def FooStatement : Prop := True";
        assert_eq!(check_source("OscInt/Statements/Foo.lean", bad).len(), 1);
    }
}
