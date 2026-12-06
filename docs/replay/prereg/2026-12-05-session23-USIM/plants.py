#!/usr/bin/env python3
"""Planted negative controls for the three replay-obligation checks (session 23, pre-registered).

Usage: plants.py BASE OUTROOT REGDIR EXPECTED.json CONFIG.json REPO COMMIT GUARD_FILES GUARD_THMS CFG STAMPDIR REFLOG REFCOMMIT

BASE is a replay output directory (raw.log, meta-before.json, meta-after.json, watch.log). For each plant, a copy of
BASE is altered in one way that shows a failed, incomplete, unbound or misconfigured replay, and the three checks of
REGDIR are run on it:
  check.py      EXPECTED OUT GUARD_FILES GUARD_THMS CONFIG REGDIR   (pre-registered obligations)
  supplement.py EXPECTED OUT REPO COMMIT                            (block-level obligations)
  binding.py    OUT/raw.log REPO COMMIT REFLOG REFCOMMIT            (binding to configuration, manifest and subject)
A check passes when it exits 0 and its last line is its "ALL ... OK: n of n" summary; it catches a plant when it
exits 1 and its last line is its "NOT ALL ... OK" summary. Anything else (a traceback, another exit status) is recorded
as a crash: fail-closed, but not counted as a catch. The unaltered copy (the positive control) must pass all three.
CFG is the comparator configuration whose block the block-level plants alter; STAMPDIR is the stamp directory (as
stamps/<name>) whose block they alter. Families: A = the 20 calibration plants of the session-22 pre-registration;
B = the 8 altered logs of the session-22 first audit; C = the 12 altered logs of the session-22 closeout reviewer
(finding R1b-1); D = 11 plants of the configuration and subject obligations added for session 23. Each plant finds its
target by pattern, not by a session-specific literal, and asserts that it changed something.
Prints one line per plant and a summary; exits 0 only if the positive control passes all three and every plant is
caught by at least one check. Stdlib only."""
import json, os, re, shutil, subprocess, sys

(BASE, OUTROOT, REGDIR, EXP, CONFIG, REPO, COMMIT, GF, GT, CFG, STAMPDIR, REFLOG, REFCOMMIT) = sys.argv[1:14]
BASE, OUTROOT, REGDIR = (os.path.abspath(p) for p in (BASE, OUTROOT, REGDIR))
FILES = ["raw.log", "meta-before.json", "meta-after.json", "watch.log"]
L0 = open(os.path.join(BASE, "raw.log"), "rb").read().decode("utf-8").split("\n")
W0 = open(os.path.join(BASE, "watch.log")).read().split("\n")
cfgjson = json.loads(subprocess.run(["git", "-C", REPO, "show", f"{COMMIT}:{CFG}"], capture_output=True, text=True,
                                    check=True).stdout)


def find(rx, L, start=0, end=None):
    return next(i for i in range(start, len(L) if end is None else end) if re.search(rx, L[i]))


def cfg_block(L):
    """(start, end): the lines strictly between the previous acceptance line (or the check-all line) and CFG's own."""
    e = find(r"^comparator: " + re.escape(CFG) + r" accepted against ", L)
    s = max([i for i in range(e) if L[i].startswith("comparator: ") and " accepted against " in L[i]]
            + [find(r"tools/target/release/challenge check-all", L)])
    return s, e


def stamp_block(L):
    s = L.index(f"== {STAMPDIR} (pinned)") if f"== {STAMPDIR} (pinned)" in L else L.index(f"== {STAMPDIR} (unpinned)")
    return s, s + 7


def sub1(rx, new, L, start=0, end=None):
    i = find(rx, L, start, end)
    L[i] = re.sub(rx, new, L[i], count=1)


# ---- family A: the session-22 calibration plants, generalised
def a_drop_one_leanchecker(L):
    del L[find(r"^PASS  leanchecker OscInt\.API  ", L)]
def a_dup_replaces_other(L):
    L[find(r"^PASS  leanchecker OscInt\.Basic  ", L)] = L[find(r"^PASS  leanchecker OscInt\.API  ", L)]
def a_comparator_wrong_stamp(L):
    sub1(r"(?<=^comparator: " + re.escape(CFG) + r" accepted against stamps/)\S+", "20990101T000000Z-000000000000", L)
def a_comparator_one_missing(L):
    del L[find(r"^comparator: " + re.escape(CFG) + r" accepted against ", L)]
def a_type_ok_dropped(L):
    del L[find(r"^TYPE-OK ", L)]
def a_commit_line_other_stamp(L):
    sub1(r"(?<=matches its stamp )\S+$", "stamps/x", L, find(r"^commit: OscInt\.Statements\.", L))
def a_stage_skipped(L):
    sub1(r"^PASS(?=\s{2,}comparator$)", "SKIPPED", L)
def a_result_incomplete(L):
    L[L.index("RESULT PASS")] = "RESULT INCOMPLETE"
def a_fail_line(L):
    L.insert(L.index("RESULT PASS"), "FAIL  something")
def a_axiom_extra(L):
    sub1(r"\(permitted: propext, Classical\.choice, Quot\.sound\)", "(permitted: propext, Classical.choice, Quot.sound, sorryAx)", L)
def a_audit_not_all_clean(L):
    i = find(r"^axiom audit: (\d+) of \1 theorems clean", L); n = int(re.match(r"^axiom audit: (\d+)", L[i]).group(1))
    L[i] = L[i].replace(f"axiom audit: {n} of {n}", f"axiom audit: {n - 1} of {n}", 1)
def a_kernel_missing(L):
    del L[find(r"^PASS  nanoda  ", L)]
def a_stamp_dir_count(L):
    i = find(r"^stamp directories: \d+ verified", L); n = int(re.search(r"(\d+) verified", L[i]).group(1))
    L[i] = L[i].replace(f"{n} verified", f"{n - 1} verified", 1)
def a_statements_count(L):
    i = find(r"^statements: ok: .*\((\d+) statements\)$", L); n = int(re.search(r"\((\d+) statements\)$", L[i]).group(1))
    L[i] = L[i].replace(f"({n} statements)", f"({n - 1} statements)")
def a_gamma_control(L):
    sub1(r"(?<=^GAMMA-FREE CONTROL )(\S+) rejected as expected", r"\1 accepted", L)
def a_inventory_orphan(L):
    sub1(r"orphan-olean=0", "orphan-olean=1", L, find(r"^verify-all: INVENTORY ", L))


# ---- family B: the session-22 first audit's altered logs
def b_gammafree_only_one(L):
    ok = [i for i, l in enumerate(L) if l.startswith("GAMMA-FREE OK")]
    assert len(ok) > 1
    for i in reversed(ok[1:]):
        del L[i]
def b_okay_moved(L):
    i = L.index("Your solution is okay!"); del L[i]
    j = max(k for k, l in enumerate(L) if l == "Your solution is okay!"); L.insert(j, "Your solution is okay!")
def b_tsa_failed(L):
    sub1(r"^freetsa: Verification: OK;", "freetsa: Verification: FAILED;", L)
def b_manifest_mismatch(L):
    sub1(r"(?<=^manifest: )(\d+) file hashes match", r"\1 file hashes DO NOT match", L)
def b_error_capital(L):
    L.insert(L.index("RESULT PASS"), "Error: something went wrong")
def b_kernel_rejects(L):
    i = next(k for k in range(len(L) - 1) if L[k] == "Lean default kernel accepts the solution" and L[k + 1] == "Your solution is okay!")
    L[i] = "Lean default kernel REJECTS the solution"
def b_conleche_zero(L):
    sub1(r"(?<=^con-leche: accepted )\d+(?= declarations)", "0", L)
def b_watch_gap(W):
    del W[50:250]


# ---- family C: the session-22 closeout reviewer's altered logs (finding R1b-1)
def c1_tools_test_failed(L):
    i = find(r"^test result: ok\. [1-9]\d* passed; 0 failed", L); n = int(re.search(r"ok\. (\d+) passed", L[i]).group(1))
    L[i] = L[i].replace(f"test result: ok. {n} passed; 0 failed", f"test result: FAILED. {n - 1} passed; 1 failed")
def c2_cfg_lean4lean_rejects(L):
    s, e = cfg_block(L); L[L.index("lean4lean kernel accepts the solution", s, e)] = "lean4lean kernel REJECTS the solution"
def c3_stamp_sectigo_failed(L):
    s, e = stamp_block(L); i = find(r"^sectigo: Verification: OK;", L, s, e); L[i] = "sectigo: Verification: FAILED"
def c4_cfg_conleche_zero(L):
    s, e = cfg_block(L); sub1(r"(?<=^con-leche: accepted )\d+(?= declarations)", "0", L, s, e)
def cb1_test_binary_missing(L):
    i = find(r"^running [1-9]\d* tests?$", L); j = find(r"^test result: ", L, i)
    del L[i:j + 2 if j + 1 < len(L) and L[j + 1] == "" else j + 1]
def cb3_ots_invalid(L):
    s, e = stamp_block(L)
    L[s + 5] = "opentimestamps a.pool: not an OpenTimestamps proof of this manifest"
    L[s + 6] = "opentimestamps b.pool: truncated OpenTimestamps proof (12 bytes)"
def cb4_stamp_wrong_commit_late(L):
    s, e = stamp_block(L)
    L[s + 1] = re.sub(r"commit [0-9a-f]{40}", "commit 406e3fa0000000000000000000000000000000aa",
                      re.sub(r"^manifest: \d+", "manifest: 12", L[s + 1]))
    L[s + 2] = re.sub(r"Time stamp: .* GMT$", "Time stamp: Dec 31 23:59:59 2098 GMT", L[s + 2])
def cb5_cfg_export_mismatch(L):
    s, e = cfg_block(L); t = cfgjson["theorem_names"][0]; n = 0
    for i in range(s + 1, e):
        if re.match(r"^challenge: export sha256 [0-9a-f]{64} matches the stamped manifest$", L[i]):
            L[i] = "challenge: export sha256 " + "0" * 64 + " matches the stamped manifest"; n += 1
        if L[i].startswith("Exporting #[") and t in L[i]:
            L[i] = re.sub(r"(?<=[\[ ,])" + re.escape(t) + r"(, |(?=\]))", "", L[i], count=1); n += 1
        if re.match(r"^checked \d+ declarations$", L[i]):
            L[i] = "checked 0 declarations"; n += 1
    assert n == 3, n
def cb6_partial_build(L):
    i = L.index("lake build"); L[i] = "lake build OscInt.Basic"
    del L[find(r"^Build completed successfully \(", L, i)]
    del L[find(r"^verify-toolchain: installed toolchain \S+ is byte-identical to ", L)]
def cb7_leanchecker_zero_seconds(L):
    for i, l in enumerate(L):
        m = re.match(r"^(PASS  leanchecker (?:OscInt|Blueprint)\S*  )\([\d.]+s\)(  accepted.*)$", l)
        if m:
            L[i] = m.group(1) + "(0.0s)" + m.group(2)
def cb8_commitment_hashes_missing(L):
    ks = [i for i, l in enumerate(L) if re.match(r"^[0-9a-f]{64}  OscInt\.Statements\.\S+$", l)]
    assert ks
    for i in reversed(ks):
        del L[i]
def cb9_cfg_block_copy_of_previous(L):
    s, e = cfg_block(L)
    p = max(i for i in range(s) if L[i].startswith("comparator: ") and " accepted against " in L[i])
    L[s + 1:e] = L[p + 1:s]


# ---- family D: configuration and subject obligations (session 23)
def d_meta(f, fn):
    return ("meta", f, fn)
def dk_duplicate_kernel_line(L):
    i = find(r"^PASS  nanoda  ", L); L.insert(i + 1, L[i])


D = [
    ("D1-registration-files-differ", d_meta("meta-before.json", lambda m: m["registration"].__setitem__("matches_prereg_hashes", False))),
    ("D2-prereg-hashes-other", d_meta("meta-before.json", lambda m: m["registration"].__setitem__("prereg_hashes_sha256", "0" * 64))),
    ("D3-runner-not-registered", d_meta("meta-before.json", lambda m: m.__setitem__("runner_sha256", "0" * 64))),
    ("D4-replay-jobs-set", d_meta("meta-before.json", lambda m: m["config_vars"].__setitem__("OSCINT_REPLAY_JOBS", "2"))),
    ("D5-only-set", d_meta("meta-before.json", lambda m: m["config_vars"].__setitem__("ONLY", "lean guard"))),
    ("D6-lean-other-binary", d_meta("meta-before.json", lambda m: m.__setitem__("lean_sha256", "0" * 64))),
    ("D7-lake-other-path", d_meta("meta-before.json", lambda m: m.__setitem__("lake_resolved", "/usr/local/bin/lake"))),
    ("D8-makefile-other", d_meta("meta-before.json", lambda m: m.__setitem__("makefile_sha256", "0" * 64))),
    ("D9-tree-other", d_meta("meta-before.json", lambda m: m.__setitem__("tree", "0" * 40))),
    ("D10-head-after-other", d_meta("meta-after.json", lambda m: m.__setitem__("head_after", "0" * 40))),
    ("D11-duplicate-kernel-line (R1b-4)", ("raw", dk_duplicate_kernel_line)),
]
A = [("A1-drop-one-leanchecker", a_drop_one_leanchecker), ("A2-dup-leanchecker-replaces-other", a_dup_replaces_other),
     ("A3-comparator-wrong-stamp", a_comparator_wrong_stamp), ("A4-comparator-one-missing", a_comparator_one_missing),
     ("A5-type-ok-dropped", a_type_ok_dropped), ("A6-commit-line-other-stamp", a_commit_line_other_stamp),
     ("A7-stage-skipped", a_stage_skipped), ("A8-result-incomplete", a_result_incomplete), ("A9-a-FAIL-line", a_fail_line),
     ("A10-axiom-extra", a_axiom_extra), ("A11-audit-not-all-clean", a_audit_not_all_clean),
     ("A12-kernel-missing", a_kernel_missing), ("A13-stamp-dir-count", a_stamp_dir_count),
     ("A14-statements-count", a_statements_count), ("A15-gamma-control-accepted", a_gamma_control),
     ("A16-inventory-orphan", a_inventory_orphan)]
A_OTHER = [("A17-watch-foreign", ("watch", lambda W: W.__setitem__(
               next(i for i, l in enumerate(W) if " 0 foreign Lean process(es)" in l),
               next(l for l in W if " 0 foreign Lean process(es)" in l).replace(" 0 foreign Lean process(es)", " 1 foreign Lean process(es) lean:1")))),
           ("A18-meta-head", d_meta("meta-before.json", lambda m: m.__setitem__("head", "0" * 40))),
           ("A19-meta-exit", d_meta("meta-after.json", lambda m: m.__setitem__("exit_status", 2))),
           ("A20-meta-dirty", d_meta("meta-after.json", lambda m: m.__setitem__("status_porcelain_after", "M x")))]
B = [("B1-gammafree-only-one-OK-line", b_gammafree_only_one), ("B2-okay-moved-between-configs", b_okay_moved),
     ("B3-stamp-tsa-FAILED-line", b_tsa_failed), ("B4-stamp-manifest-mismatch", b_manifest_mismatch),
     ("B5-Error-capital", b_error_capital), ("B6-kernel-line-rejects", b_kernel_rejects),
     ("B7-con-leche-zero-decls", b_conleche_zero)]
B_OTHER = [("B8-watch-200-samples-deleted", ("watch", b_watch_gap))]
C = [("C1-tools-test-FAILED", c1_tools_test_failed), ("C2-cfg-lean4lean-REJECTS", c2_cfg_lean4lean_rejects),
     ("C3-stamp-tsa-FAILED", c3_stamp_sectigo_failed), ("C4-cfg-conleche-0", c4_cfg_conleche_zero),
     ("C5-test-binary-missing", cb1_test_binary_missing), ("C6-ots-invalid", cb3_ots_invalid),
     ("C7-stamp-wrong-commit-late-time", cb4_stamp_wrong_commit_late), ("C8-cfg-export-mismatch-target-missing-l4l-0", cb5_cfg_export_mismatch),
     ("C9-lean-partial-build-toolchain-line-missing", cb6_partial_build), ("C10-leanchecker-0s", cb7_leanchecker_zero_seconds),
     ("C11-commitment-hashes-missing", cb8_commitment_hashes_missing), ("C12-cfg-block-copy-of-previous-config", cb9_cfg_block_copy_of_previous)]
PLANTS = ([("P0-positive-control", None)] + [(n, ("raw", f)) for n, f in A] + A_OTHER + [(n, ("raw", f)) for n, f in B]
          + B_OTHER + [(n, ("raw", f)) for n, f in C] + D)


def run_checks(d):
    cmds = {
        "check": [os.path.join(REGDIR, "check.py"), EXP, d, GF, GT, CONFIG, REGDIR],
        "supplement": [os.path.join(REGDIR, "supplement.py"), EXP, d, REPO, COMMIT],
        "binding": [os.path.join(REGDIR, "binding.py"), os.path.join(d, "raw.log"), REPO, COMMIT, REFLOG, REFCOMMIT],
    }
    out = {}
    for k, c in cmds.items():
        r = subprocess.run(["python3", "-I", *c], capture_output=True, text=True, cwd=REPO)
        last = (r.stdout.strip().splitlines() or [""])[-1]
        m = re.match(r"^(ALL OBLIGATIONS OK|SUPPLEMENT ALL OK|BINDING ALL OK): (\d+) of (\d+)$", last)
        if r.returncode == 0 and m and m.group(2) == m.group(3):
            out[k] = "pass"
        elif r.returncode == 1 and re.match(r"^(NOT ALL OBLIGATIONS OK|SUPPLEMENT NOT ALL OK|BINDING NOT ALL OK): ", last):
            out[k] = "caught"
        else:
            out[k] = f"crash(exit {r.returncode})"
    return out


os.makedirs(OUTROOT, exist_ok=True)
fails, rows = 0, []
for name, spec in PLANTS:
    d = os.path.join(OUTROOT, name.split(" ")[0])
    shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
    for f in FILES:
        shutil.copy(os.path.join(BASE, f), d)
    if spec is not None:
        kind, *rest = spec
        if kind == "raw":
            L = list(L0); rest[0](L); assert L != L0, name
            open(os.path.join(d, "raw.log"), "wb").write("\n".join(L).encode("utf-8"))
        elif kind == "watch":
            W = list(W0); rest[0](W); assert W != W0, name
            open(os.path.join(d, "watch.log"), "w").write("\n".join(W))
        else:
            f, fn = rest; p = os.path.join(d, f); m = json.load(open(p)); m0 = json.dumps(m, sort_keys=True); fn(m)
            assert json.dumps(m, sort_keys=True) != m0, name
            json.dump(m, open(p, "w"), indent=1)
    res = run_checks(d)
    if spec is None:
        ok = all(v == "pass" for v in res.values())
    else:
        ok = any(v == "caught" for v in res.values())
    fails += not ok
    rows.append((name, res, ok))
    print(f"{'ok    ' if ok else 'FAILED'}  {name:50s}  check {res['check']:8s} supplement {res['supplement']:8s} binding {res['binding']}")
caught = {k: sum(r[k] == "caught" for n, r, _ in rows[1:]) for k in ["check", "supplement", "binding"]}
crashes = [(n, k) for n, r, _ in rows for k, v in r.items() if v.startswith("crash")]
print(f"plants {len(rows) - 1}; caught by check {caught['check']}, supplement {caught['supplement']}, binding {caught['binding']}; "
      f"crashes {crashes}")
print(f"{'PLANTS ALL OK' if not fails else 'PLANTS NOT ALL OK'}: positive control passes all three and each of "
      f"{len(rows) - 1} plants is caught by at least one check ({len(rows) - fails} of {len(rows)} rows ok)")
sys.exit(0 if not fails else 1)
