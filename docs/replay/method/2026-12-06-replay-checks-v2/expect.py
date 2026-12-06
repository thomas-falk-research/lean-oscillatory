#!/usr/bin/env python3
"""Pre-registered obligations of the session-22 replay (scratch). Derives, from the committed tree of REV only (git
objects, not the working tree), the exact sets the replay log must contain, and writes them as JSON to stdout.
Run before the launch; its output is hashed and recorded before the launch."""
import json, re, subprocess, sys

REPO, REV = sys.argv[1], sys.argv[2]


def git(*a):
    return subprocess.run(["git", "-C", REPO, *a], capture_output=True, text=True, check=True).stdout


commit = git("rev-parse", REV).strip()
files = git("ls-tree", "-r", "--name-only", commit).splitlines()
modules = sorted(f[:-5].replace("/", ".") for f in files
                 if f.endswith(".lean") and (f.startswith("OscInt/") or f.startswith("Blueprint/")))
st = json.loads(git("show", f"{commit}:stamps/statements.json"))
stmts = st["statements"]
types = sorted(f"{m.group(1)} : {m.group(2)}" for m in
               re.finditer(r"^#assert_type_is (\S+) (\S+)\s*$", git("show", f"{commit}:StatementTypes.lean"), re.M))
pins = git("show", f"{commit}:stamps/pins.txt").splitlines()
challenges = sorted(l.split(":", 1)[1].strip() for l in pins if l.startswith("challenge:"))
comparator_files = sorted(f for f in files if re.fullmatch(r"comparator[^/]*\.json", f))
stamp_dirs = sorted({f.split("/")[1] for f in files if re.match(r"stamps/\d{8}T\d{6}Z-[0-9a-f]{12}/", f)})
exp = {
    "commit": commit,
    "tree": git("rev-parse", commit + "^{tree}").strip(),
    "stages": ["verify-toolchain", "tools-test", "guard", "lean", "lean-replay", "commit", "comparator",
               "stamp-verify", "statements-check"],
    "modules": modules,
    "type_ok": types,
    "type_ok_from_statements_json": sorted(f"{s['proved_by']} : {s['name']}" for s in stmts),
    "commit_lines": sorted(f"{s['name']} matches its stamp {s['stamp']}" for s in stmts),
    "statements_count": len(stmts),
    "comparator_pairs": challenges,
    "comparator_files": comparator_files,
    "stamp_dirs": stamp_dirs,
    "axioms_permitted": ["propext", "Classical.choice", "Quot.sound"],
    "kernels": ["leanchecker --from-export", "leanchecker-paranoid --from-export", "nanoda", "con-leche --verified",
                "con-ron --verified", "lake check --from-export --paranoid"],
    "gamma_free_controls": 2,
}
exp["counts"] = {k: len(v) for k, v in exp.items() if isinstance(v, list)}
json.dump(exp, sys.stdout, indent=1)
print()
