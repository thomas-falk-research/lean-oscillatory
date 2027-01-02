# SPDX-License-Identifier: Apache-2.0
"""Run from the OSCINT repository root with its pinned Lake build and Python 3.11+."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import json
import os
import platform
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise SystemExit("Assertions required")
here = Path(__file__).resolve().parent
lab = Path("experiments/ring-lab").resolve()
models = "Free Fine Chain Reverse Offset Plane Vol Cross Gap Negative NoPath Transpose Tri Quad Empty TimeZero".split()
walks = ["Free", "Fine"]
changes = [
    ("WrongDirection", "def physical : Bool := true", "def physical : Bool := false", "scale0"),
    ("ReversedIndex", "![3, -1], ![1, 0]", "![1, 0], ![3, -1]", "rowEquality"),
    ("NoTail", "2844950214 / 10000000000000000", "0 / 10000000000000000", "budget"),
    ("WrongDiagonal", "signedTime * (1/3)", "signedTime * (-1/3)", "rotation"),
    ("WrongBox", "SparseReading 2 (500, 501)", "SparseReading 2 (501, 502)", "reading"),
]
py = [sys.executable, "-IBS"]
def run(*a):
    return subprocess.check_output(a)

def witness(name, tmp):
    q = here/(name+".json")
    expected = here/(name+"-result.json")
    result = tmp/(name+"-result.json")
    result.write_bytes(run(*py, lab/"sparse_series.py", "solve", q))
    assert json.loads(result.read_bytes()) == json.loads(expected.read_bytes())
    run(*py, lab/"sparse_series.py","check",q,expected)
    walk = name in walks
    args = [] if name in ["Empty","TimeZero"] else ["--reading"]
    dest = tmp/(name+".lean")
    run(*py,lab/"order_witness.py",*args,q,expected,dest)
    if walk:
        run(*py,lab/"lean_witness.py",q,expected,tmp/(name+"Walk.lean"))

def verify(tmp, name, bad=None):
    path = tmp/(name+".lean")
    text = path.read_text()
    job = subprocess.run(["lake","env","lean","-DautoImplicit=false",str(path)],
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    out = job.stdout.replace(str(path),name+".lean")
    if bad is not None:
        first = text[:text.index("theorem "+bad+" ")].count("\n")+1
        end = text.find("\n\n",text.index("theorem "+bad+" "))
        last = text[:end].count("\n")+1
        assert job.returncode==1 and any(name+".lean:"+str(i)+":" in line and "error" in line
            for line in out.splitlines() for i in range(first,last+1)), (name,out[-1200:])
        return (name,"rejected",bad,job.returncode,out)
    assert job.returncode==0 and not re.search(r"error|sorry|warning",out), (name,out[:1300])
    targets=re.findall(r"^#print axioms (\w+)",text,re.M)
    assert targets and len(out.splitlines())==len(targets), (name,out[:400])
    for t,line in zip(targets,out.splitlines()):
        assert line.endswith("."+t+"' depends on axioms: [propext, Classical.choice, Quot.sound]"), (name,line)
    if name in models and name not in ["Empty","TimeZero"]:
        assert targets[-1]=="reading"
    if (here/path.name).is_file():
        assert (here/path.name).read_bytes()==path.read_bytes()
    return (name,sha256(path.read_bytes()).hexdigest(),len(targets),job.returncode,out)

def main():
    print(platform.python_version(),run("lake","env","lean","--version").decode().strip(),flush=True)
    save = Path(sys.argv[1]) if len(sys.argv)>1 else None
    if save:
        save.mkdir(exist_ok=False)
    with TemporaryDirectory() as directory:
        tmp = Path(directory)
        for m in models:
            witness(m,tmp)
        todo=[(m,None) for m in models+[m+"Walk" for m in walks]]
        for m,old,new,bad in changes:
            text=(tmp/"Free.lean").read_text()
            assert old in text
            (tmp/(m+".lean")).write_text(text.replace(old,new,1))
            todo.append((m,bad))
        with ThreadPoolExecutor(max_workers=2) as pool:
            for name,h,n,rc,out in pool.map(lambda args: verify(tmp,*args),todo):
                if save:
                    (save/(name+".log")).write_text(out)
                    if not rc:
                        (save/(name+".lean")).write_bytes((tmp/(name+".lean")).read_bytes())
                print(name,h,n,rc,flush=True)
    print("18 positive and 5 negative checks passed")

if __name__=="__main__":
    main()
