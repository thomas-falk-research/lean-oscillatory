# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Tests of the untrusted proof candidate emitter, independent of running Lean."""
from copy import deepcopy
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import lean_witness as lw
from sparse_series import Invalid, Limit, solve, wire


def request():
    return dict(domain="infinite-Z^d", source=[-2], detector=[-1], time="1/1000",
                diagonal="1/3", pairs=[[[1], -1, "1/2"], [[2], "1/3", "1/5"]],
                convention="physical", digits=2)


class Emitter(unittest.TestCase):
    def test_nontrivial_order_system(self):
        q = request()
        result = solve(q)
        self.assertEqual(len(result["plan"]["orders"]), 3)
        self.assertEqual(result["output"], dict(real=[500,501], imag=[999,1001],
                                               probability=[1,2], scale=1000000))
        text = lw.emit(q,result)
        self.assertIn("source detector 2 2 (500, 501) (999, 1001) (1, 2)", text)
        self.assertIn("gaussTaylorNum 1 offsets coeff 30 (1) 1000", text)
        self.assertIn("if z = ![1] then ⟨30, -15⟩", text)
        self.assertIn("if z = ![-1] then ⟨30, 15⟩", text)
        # Plan metadata may be wrong. It neither enters nor influences the theorem.
        result["plan"] = {"note":"inert text\n#eval 1"}
        self.assertEqual(lw.emit(q,result), text)

    def test_repository_offset_and_budget(self):
        q = dict(request(), convention="repository", source=[-7,5,17], detector=[-8,10,14],
                 pairs=[[[-1,5,-3],1,"1/2"]], diagonal=0, time="1/5", digits=7)
        try:
            text = lw.emit(q,solve(q))
        except Limit:
            self.fail("the repository model should have a degree 12 witness")
        self.assertIn("def source : Fin 3 → ℤ := ![-7, 5, 17]",text)
        self.assertIn("def detector : Fin 3 → ℤ := ![-8, 10, 14]",text)
        self.assertIn("if z = ![-1, 5, -3] then ⟨2, 1⟩",text)
        self.assertIn("if z = ![1, -5, 3] then ⟨2, -1⟩",text)
        self.assertIn("gaussTaylorNum 3 offsets coeff 2 (1) 5 source 12 detector = "
                      "⟨-46712593723776750000, 93425187447553500000⟩",text)
        self.assertIn("im| : ℤ)) = 6 := by decide",text)
        tight = dict(q,digits=8)
        with self.assertRaises(Limit):
            lw.emit(tight,solve(tight))

    def test_wrong_hamiltonian_sign_with_matching_request(self):
        # Change both request fields together. The old ticks cannot certify this model.
        q = request()
        result = solve(q)
        changed = dict(q,convention="repository")
        result["request"] = changed
        with self.assertRaises(Limit):
            lw.emit(changed,result)

    def test_negative_time_and_site_order(self):
        q = dict(request(),time="-1/5",pairs=request()["pairs"][:1])
        text = lw.emit(q,solve(q))
        self.assertIn("hermitian (-1) 5",text)
        self.assertIn("(-84311, -84310) (-201105, -201104)",text)
        self.assertIn("def source : Fin 1 → ℤ := ![-2]",text)
        self.assertIn("def detector : Fin 1 → ℤ := ![-1]",text)

    def test_invalid(self):
        q = request()
        r = solve(q)
        for key,value in [("scale",1),("imag",[-1,True]),("real",[1,0]),
                          ("probability",[-1,0]),("real",["1",2]),
                          ("probability",[0,10001]),("imag",[0])]:
            bad = deepcopy(r)
            bad["output"][key] = value
            with self.assertRaises(Invalid):
                lw.emit(q,bad)
        for edit in (dict(time="-1/1000"),dict(source=[-1]),dict(convention="repository")):
            with self.assertRaises(Invalid):
                lw.emit(dict(q,**edit),r)
        with self.assertRaises(Invalid):
            lw.emit(dict(q,time="1\n#eval 1"),r)

    def test_unresolved(self):
        q = request()
        for key,wrong in [("real",[-501,-500]),("imag",[0,0]),("probability",[0,1])]:
            r = solve(q)
            r["output"][key] = wrong
            with self.assertRaises(Limit):
                lw.emit(q,r)
        q = dict(q,pairs=[],detector=q["source"])
        with self.assertRaises(Limit):
            lw.emit(q,solve(q))

    def test_no_overwrite_or_spurious_file(self):
        q = request()
        r = solve(q)
        with TemporaryDirectory() as tmp:
            req, claim, out = (Path(tmp,n) for n in ("q.json","r.json","Test.lean"))
            req.write_bytes(wire(q))
            cmd = [sys.executable,"-IBS",lw.__file__,req,claim,out]
            def check(code):
                proc = subprocess.run(cmd,capture_output=True)
                self.assertEqual(proc.returncode,code,proc.stderr)
            claim.write_bytes(b'{"x":1,"x":2}')
            check(2)
            self.assertFalse(out.exists())
            r["output"]["imag"] = [0,0]
            claim.write_bytes(wire(r))
            check(3)
            self.assertFalse(out.exists())
            claim.write_bytes(wire(solve(q)))
            check(0)
            self.assertEqual(out.read_text(encoding="utf-8"),lw.emit(q,solve(q)))
            out.write_bytes(b"existing")
            check(2)
            self.assertEqual(out.read_bytes(),b"existing")


if __name__ == "__main__":
    unittest.main()
