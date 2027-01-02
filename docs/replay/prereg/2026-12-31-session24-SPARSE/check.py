#!/usr/bin/env python3
"""Obligation check of an acceptance replay, version 2 (2026-12-06). Version 1 was the session-23 registration's check,
itself adapted from the session-22 check (SHA-256 5c632ffc…ba85). Version 2 adds two obligations on meta-after.json:
the tree after the run equals the registered tree, and the working-tree content after the run matches HEAD's tree entry by entry and as a tree id.
Usage: check.py EXPECTED.json OUTDIR GUARD_FILES GUARD_THMS CONFIG.json REGDIR

Reads OUTDIR/raw.log, meta-before.json, meta-after.json, watch.log and checks every obligation of EXPECTED.json
separately, each as an exact set (a bijection between what the log names and what the tree requires), not as a count
or an exit status. Prints one line per obligation, OK or BAD, and exits 0 only if every obligation is OK."""
import json, os, re, sys
from collections import Counter

exp = json.load(open(sys.argv[1]))
out = sys.argv[2]
guard_expected = (int(sys.argv[3]), int(sys.argv[4]))
cfg = json.load(open(sys.argv[5]))
regdir = os.path.abspath(sys.argv[6])
raw = open(os.path.join(out, "raw.log"), "rb").read().decode("utf-8", "replace")
lines = raw.splitlines()
before = json.load(open(os.path.join(out, "meta-before.json")))
after = json.load(open(os.path.join(out, "meta-after.json")))
results = []


def ob(name, ok, detail=""):
    results.append(ok)
    print(f"{'OK ' if ok else 'BAD'}  {name}{('  ' + detail) if detail else ''}")


def setcheck(name, found, want):
    c = Counter(found)
    dups = sorted(k for k, v in c.items() if v > 1)
    missing, extra = sorted(set(want) - set(c)), sorted(set(c) - set(want))
    ob(name, not dups and not missing and not extra,
       f"found {len(c)} distinct of {len(want)} required; missing {missing[:5]}{'…' if len(missing) > 5 else ''}; "
       f"extra {extra[:5]}{'…' if len(extra) > 5 else ''}; duplicated {dups[:5]}")


def grab(rx):
    return [m.groups() if len(m.groups()) > 1 else m.group(1) for l in lines for m in [re.match(rx, l)] if m]


# identity and isolation of the subject
ob("HEAD before = pre-registered commit", before["head"] == exp["commit"], before["head"])
ob("tree before = pre-registered tree", before["tree"] == exp["tree"], before["tree"])
ob("HEAD after = pre-registered commit", after["head_after"] == exp["commit"], after["head_after"])
ob("tree after = pre-registered tree (recorded by the runner after the end; absent counts as BAD)",
   after.get("tree_after") == exp["tree"], str(after.get("tree_after")))
wa = after.get("worktree_after") if isinstance(after.get("worktree_after"), dict) else {}
ob("working tree after = HEAD's tree, every entry hashed on disk, and the tree id of that content = the pre-registered tree (recorded by the runner after the end; absent counts as BAD)",
   isinstance(wa.get("entries"), int) and wa["entries"] > 0 and wa.get("mismatch_count") == 0 and wa.get("mismatches") == []
   and wa.get("tree_on_disk") == exp["tree"],
   f"{wa.get('entries')} entries, {wa.get('mismatch_count')} mismatches, tree on disk {wa.get('tree_on_disk')}")
ob("working tree clean before and after", before["status_porcelain"] == "" and after["status_porcelain_after"] == "")
ob("exit status 0", after["exit_status"] == 0, str(after["exit_status"]))
ob("build/skipped empty after", after["build_skipped_after"] == [], str(after["build_skipped_after"]))

# configuration and registration actually in force at the launch (recorded by the runner before make started)
import hashlib
ob("registration files at launch = PREREG-HASHES.txt, and its hash = the registered one",
   before.get("registration", {}).get("matches_prereg_hashes") is True and before["registration"].get("prereg_hashes_sha256")
   == hashlib.sha256(open(os.path.join(regdir, "PREREG-HASHES.txt"), "rb").read()).hexdigest()
   and before["registration"].get("files", {}).get("run.py") == before.get("runner_sha256"))
ob("configuration variables all unset (LAKE, ONLY, JOBS, OSCINT_REPLAY_JOBS, make's own)",
   sorted(before.get("config_vars", {})) == sorted(cfg["config_vars"]) and all(v is None for v in before["config_vars"].values()),
   str(before.get("config_vars")))
ob("lean and lake = the registered binaries (path and SHA-256)",
   (before.get("lean_resolved"), before.get("lean_sha256"), before.get("lake_resolved"), before.get("lake_sha256"))
   == (cfg["lean"], cfg["lean_sha256"], cfg["lake"], cfg["lake_sha256"]))
ob("Makefile and replay preflight in the working tree = the registered ones (the commit's)",
   (before.get("makefile_sha256"), before.get("replay_preflight_sha256")) == (cfg["makefile_sha256"], cfg["replay_preflight_sha256"]))

# aggregate verdict, stage by stage
stage_lines = grab(r"^(PASS|FAIL|SKIPPED|INCOMPLETE)\s{2,}(\S+)$")
stage_map = {s: v for v, s in stage_lines}
ob("nine stages each PASS, no other stage line",
   sorted(stage_map) == sorted(exp["stages"]) and all(v == "PASS" for v in stage_map.values())
   and len(stage_lines) == len(exp["stages"]), str(stage_lines))
ob("exactly one RESULT line, RESULT PASS", grab(r"^(RESULT .*)$") == ["RESULT PASS"], str(grab(r"^(RESULT .*)$")))
fail_lines = [l for l in lines if re.search(r"\bFAIL\b|\berror:|panicked|Traceback", l)]
ob("no FAIL, error:, panic or traceback line", not fail_lines, str(fail_lines[:3]))

# inventory and guard
inv = grab(r"^verify-all: INVENTORY (PASS .*)$")
n = len(exp["modules"])
ob("inventory PASS with the module count, nothing orphaned or missing", len(inv) == 1 and
   f"modules={n} oleans={n} orphan-olean=0 missing-olean=0 orphan-companion=0 missing-root=0 unsafe=0 error=0" in inv[0],
   str(inv))
g = grab(r"^guard: ok: (\d+) file\(s\), (\d+) violations, (\d+) theorem declaration\(s\)$")
ob("guard ok, 0 violations", len(g) == 1 and g[0][1] == "0", str(g))
ax = grab(r"^axiom audit: (\d+) of (\d+) theorems clean \(permitted: (.*)\)$")
ob("axiom audit: all theorems clean, permitted set exactly the three",
   len(ax) == 1 and ax[0][0] == ax[0][1] and sorted(ax[0][2].split(", ")) == sorted(exp["axioms_permitted"]), str(ax))
ex = grab(r"^PASS  leanexport  \([\d.]+s\)  (\d+) declarations, (\d+) target theorem\(s\), axioms \[(.*)\]; sha256 ([0-9a-f]{64})$")
ob("leanexport PASS, axioms exactly the three", len(ex) == 1 and sorted(ex[0][2].split(", ")) == sorted(exp["axioms_permitted"]), str(ex))
if g and ax and ex:
    ob("theorem count equal in guard, axiom audit and export", g[0][2] == ax[0][1] == ex[0][1],
       f"guard {g[0][2]}, audit {ax[0][1]}, export {ex[0][1]}")
if g:
    ob("guard counts equal to the push gate's at this commit", (int(g[0][0]), int(g[0][2])) == guard_expected,
       f"replay {g[0][0]}/{g[0][2]}, gate {guard_expected[0]}/{guard_expected[1]}")

# statement types and Gamma-free
setcheck("TYPE-OK lines = #assert_type_is lines of StatementTypes.lean", grab(r"^TYPE-OK (.+)$"), exp["type_ok"])
ob("#assert_type_is lines = proved_by of statements.json", sorted(exp["type_ok"]) == sorted(exp["type_ok_from_statements_json"]))
ob("Gamma-free controls rejected as expected", len(grab(r"^GAMMA-FREE CONTROL (.*) rejected as expected")) == exp["gamma_free_controls"])
gf_bad = [l for l in lines if l.startswith("GAMMA-FREE") and not (" OK " in l or "rejected as expected" in l)]
ob("every other Gamma-free line OK", not gf_bad and len(grab(r"^GAMMA-FREE OK (\S+)")) > 0, str(gf_bad[:2]))

# per-module kernel replay
ob("no stale build products, module count", grab(r"^PASS  no stale build products  \([\d.]+s\)  (\d+) module\(s\)$") == [str(n)])
setcheck("leanchecker PASS lines = OscInt and Blueprint modules of the commit",
         grab(r"^PASS  leanchecker ((?:OscInt|Blueprint)\S*)  \([\d.]+s\)  accepted \(exit 0, no error output\)$"),
         exp["modules"])
setcheck("whole-library export accepted by the six kernels, one PASS line each, no FAIL line",
         [k for k in exp["kernels"] for l in lines if re.match(r"^(PASS|FAIL)  " + re.escape(k) + r"(  |$)", l)], exp["kernels"])
ob("no FAIL line for any of the six kernels", not [l for l in lines for k in exp["kernels"] if l.startswith("FAIL  " + k)])
ob("lean4lean line reports 6 kernels accepted", any(l.endswith("6 kernels accepted") for l in lines))

# commitments
setcheck("commit lines = statements.json (name, stamp)", grab(r"^commit: (.+)$"), exp["commit_lines"])

# comparator
pairs = grab(r"^comparator: (\S+) accepted against (\S+)$")
setcheck("comparator accepted pairs = challenge lines of stamps/pins.txt", [f"{a} {b}" for a, b in pairs], exp["comparator_pairs"])
setcheck("comparator files accepted = comparator*.json of the tree", [a for a, _ in pairs], exp["comparator_files"])
ob("'Your solution is okay!' once per pair", sum(l.strip() == "Your solution is okay!" for l in lines) == len(exp["comparator_pairs"]))

# stamps and statements
setcheck("stamp directories verified = stamp directories of the tree",
         grab(r"^== stamps/(\d{8}T\d{6}Z-[0-9a-f]{12})"), exp["stamp_dirs"])
ob("stamp-verify summary", grab(r"^stamp directories: (\d+) verified, (\d+) failed$") == [(str(len(exp["stamp_dirs"])), "0")],
   str(grab(r"^stamp directories: (.*)$")))
ob("statements-check", grab(r"^statements: ok: stamps/statements.json matches pins, manifests and sources \((\d+) statements\)$")
   == [str(exp["statements_count"])])

# isolation
w = open(os.path.join(out, "watch.log")).read().splitlines() if os.path.exists(os.path.join(out, "watch.log")) else []
samples = [l for l in w if re.match(r"^\d{4}-\d\d-\d\dT[\d:]+Z \d+ foreign", l)]
ob("watcher: every sample 0 foreign Lean processes, no abort",
   bool(samples) and all(" 0 foreign Lean process(es)" in l for l in samples) and not any("SIGTERM" in l or "abort" in l.lower() for l in w),
   f"{len(samples)} samples")
ob("watcher exited 0 after make ended", after.get("watcher_exit") == 0 and any("has ended" in l for l in w),
   str(after.get("watcher_exit")))

print(f"{'ALL OBLIGATIONS OK' if all(results) else 'NOT ALL OBLIGATIONS OK'}: {sum(results)} of {len(results)}")
sys.exit(0 if all(results) else 1)
