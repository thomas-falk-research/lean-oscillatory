# SPDX-License-Identifier: Apache-2.0
"""Check manifest, replay the packet and compare logs. Run with the chosen Python."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

root=Path(__file__).resolve().parent
os.chdir(root)
os.environ.update(PYTHON=sys.executable,PYTHONDONTWRITEBYTECODE="1",
                  OPENBLAS_NUM_THREADS="1",MKL_NUM_THREADS="1",OMP_NUM_THREADS="1")
def run(*cmd,cwd=root):
    return subprocess.check_output(cmd,cwd=cwd)

def same(name,data):
    if data!=(root/"results"/name).read_bytes():
        raise ValueError(f"{name} differs. Inspect numerical output and library versions.")
    print(name,"equal",flush=True)

def bench():
    for suffix in ("","2"):
        filename=f"results/timing{suffix}.jsonl"
        same(f"timing{suffix}.txt",run(sys.executable,"-B","timings.py",filename))
        rows=list(map(json.loads,Path(filename).read_text().splitlines()))[1:]
        if len(rows)!=360:raise ValueError("trial count")
        for clock in ["wall_ns","cpu_ns"]:
            wins=[0,0]
            for label in ["4096","1000000","1000000000000","1000000000000000000","M8167","M12288"]:
                for state in ["cold","warm"]:
                    for k in range(9):
                        values={r["method"]:r[clock] for r in rows
                                if (r["label"],r["state"],r["trial"])==(label,state,k)}
                        expected={"new","paired","direct","geometric"} if label.startswith("M") else {"new","previous","reduced"}
                        if set(values)!=expected:raise ValueError("incomplete block")
                        if sorted(values,key=values.get)[0]=="new" and list(values.values()).count(values["new"])==1:
                            wins[int(label.startswith("M"))]+=1
            if wins!=[72,35 if suffix else 36]:raise ValueError("timing discrepancy")
            print(filename,clock,"block wins",wins,flush=True)
    same("paired.txt",run(sys.executable,"-B","paired.py"))

def source_check():
    # The standalone predecessor ZIP is historical metadata. Its underlying
    # evaluator is tracked here and checked against both original manifests.
    checked = set()
    for line in Path("review/code.sha256").read_text().splitlines():
        expected, name = line.split("  ", 1)
        if name == "reference/previous.zip":
            continue
        if hashlib.sha256(Path(name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"historical source mismatch: {name}")
        checked.add(name)
    if len(checked) != 28:
        raise ValueError("historical source count")
    source = Path("reference/legacy.py").read_bytes()
    if source != Path("../real-lattice-peak/front.py").read_bytes():
        raise ValueError("changed reference evaluator")
    digest = hashlib.sha256(source).hexdigest()
    if f"{digest}  front.py" not in Path("reference/prior.sha256").read_text().splitlines():
        raise ValueError("reference evaluator hash")
    for record in ("initial", "even", "timing"):
        run("sha256sum", "--check", f"review/{record}.sha256")
    print("Reviewed manifests and previous evaluator agree", flush=True)


def replay():
    source_check()
    raw=run("bash","replay.sh")
    names={"gauss_cover":"gauss","second_tail":"second-tail","localize":"local","threshold":"thresholds"}
    items=raw.split(b"Running ")[1:]
    if len(items)!=10:raise ValueError("missing part")
    for item in items:
        part,output=item.split(b"\n",1)
        key=part.decode()
        same(names.get(key,key)+".txt",output)
    for check,log in [("bounds","bounds"),("grid_check","grid"),("offset_check","offset")]:
        same(log+".txt",run("nice","-n","19",sys.executable,"-B",check+".py"))
    with tempfile.TemporaryDirectory() as td:
        out=Path(td)/"results"
        out.mkdir()
        run("nice","-n","19",sys.executable,"-B",str(root/"figure.py"),cwd=td)
        for name in ("midpoint.svg","midpoint.csv"):
            same(name,(out/name).read_bytes())
    bench()
    run("sha256sum","-c","SHA256SUMS")
    print("Packet and replay agree")

if __name__=="__main__":replay()
