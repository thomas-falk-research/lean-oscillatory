# SPDX-License-Identifier: Apache-2.0
"""Record the raw export declaration counts and isolate the nanoda printing diagnostic.
Run in the OSCINT checkout with the pinned tools on PATH, after make verify-all.
"""
from collections import Counter
import tempfile, json, subprocess
from pathlib import Path

def require(p):
    if not p:
        raise RuntimeError("unexpected count or verdict")

counts = Counter()
with open("build/replay/export.ndjson","rb") as file:
    for line in file:
        obj = json.loads(line)
        if any(k in obj for k in ("in","ie","il","meta")):
            continue
        key, = obj
        counts[key] += 1
        if key == "inductive":
            for k in ("types","ctors","recs"):
                counts[k] += len(obj[key][k])
print(counts)
require(set(counts) <= {"types","ctors","recs","quot","inductive","thm","axiom","def","opaque"})
n = sum(counts[k] for k in ("quot","types","thm","axiom","def","opaque"))
print("including constructors and recursors", n+counts["ctors"]+counts["recs"])
print("excluding constructors and recursors", n)
print("also excluding axioms", n-counts["axiom"])
require(n+counts["ctors"]+counts["recs"]==79091)
base = Path("docs/replay/prereg/2026-12-31-session24-SPARSE-results")
config = json.loads(Path("build/replay/nanoda.json").read_bytes())
require(config["unpermitted_axiom_hard_error"] and config["permitted_axioms"] == ["propext","Classical.choice","Quot.sound"])
with tempfile.TemporaryDirectory() as temp:
    q = Path(temp)/"test.json"
    for name,allow in [("nat",True), ("propext",True), ("propext",False)]:
        config["export_file_path"]=str((base/(name+".ndjson")).resolve())
        if not allow:
            config["permitted_axioms"].remove("propext")
        q.write_text(json.dumps(config))
        proc = subprocess.run(["nanoda_bin",str(q)], capture_output=True,text=True)
        s = proc.stdout + proc.stderr
        print(name,allow,proc.returncode,s.strip())
        if allow:
            require(proc.returncode == 0 and "no typechecker errors" in s and "Unable to print axioms" in s)
        else:
            require(proc.returncode != 0 and 'unpermitted axiom "propext"' in s)
print("Probe passed")
