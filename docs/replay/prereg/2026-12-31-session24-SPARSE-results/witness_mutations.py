# SPDX-License-Identifier: Apache-2.0
"""Check the detector test suite against single changes in disposable copies."""
import pathlib,sys,subprocess,tempfile
root=pathlib.Path(sys.argv[1])
for name,old,new in [
    ("positive",None,None),
    ("sign",'sign = -1 if q["convention"] == "physical" else 1','sign = -1'),
    ("source","def source : Fin {d} → ℤ := {site(y)}","def source : Fin {d} → ℤ := ![-2]"),
    ("detector","def detector : Fin {d} → ℤ := {site(x)}","def detector : Fin {d} → ℤ := ![-1]"),
    ("numerator","detector = ⟨{u}, {v}⟩","detector = ⟨{u+1}, {v}⟩"),
    ("mass","= {mass} := by decide","= {mass+1} := by decide")
]:
    with tempfile.TemporaryDirectory() as d:
        for part in ["lean_witness.py","sparse_series.py","test_lean_witness.py"]:
            code=(root/part).read_text()
            if part=="lean_witness.py" and old:
                assert code.count(old)==1
                code=code.replace(old,new)
            (pathlib.Path(d)/part).write_text(code)
        r=subprocess.run([sys.executable,"-IBS","-m","unittest","discover","-s",d,"-p","test_lean_witness.py"],
                         text=True,capture_output=True)
        verdict=r.stderr.strip().splitlines()[-1]
        print(name,r.returncode,verdict)
        if old:
            assert r.returncode==1 and "FAIL: test_repository_offset_and_budget" in r.stderr and "ERROR" not in r.stderr
            if name=="sign":assert "FAIL: test_wrong_hamiltonian_sign_with_matching_request" in r.stderr
        else:
            assert r.returncode==0 and "Ran 7 tests" in r.stderr
print("five template changes rejected")
