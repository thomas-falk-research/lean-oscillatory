# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Candidate generation and independent arithmetic checks. Lean is run separately."""
from copy import deepcopy
from itertools import product
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import order_witness as ow
import sparse_series as sp


def request():
    return dict(domain="infinite-Z^d", source=[-2], detector=[-1], time="1/1000",
                diagonal="1/3", pairs=[[[1], -1, "1/2"], [[2], "1/3", "1/5"]],
                convention="physical", digits=2)


class Witness(unittest.TestCase):
    def test_negative_scale(self):
        cols = ((-2,), (3,))
        inv = ow.inverse(cols, 1, 1)
        self.assertEqual(inv[-1], -2)
        for r in range(-4, 5):
            actual = ow.rows_for(cols, (r,), inv, 4)
            self.assertEqual(actual, [[u,k] for k in range(-4,5) for u in range(-8,9)
                                      if -2*u+3*k==r])

    def test_dimension_and_rank(self):
        self.assertEqual(ow.inverse((), 2, None), ([], [], [], 1))
        self.assertEqual(ow.rows_for((), (1,2), ([], [], [], 1), 0), [])
        self.assertEqual(ow.rows_for((), (0,0), ([], [], [], 1), 0), [[]])
        cols = ((2,-1),)
        inv = ow.inverse(cols, 2, None)
        self.assertEqual(ow.rows_for(cols, (6,3), inv, 0), [])
        self.assertEqual(ow.rows_for(cols, (6,-3), inv, 0), [[3]])
        with self.assertRaises(sp.Invalid):
            ow.inverse(((1,), (2,)), 1, None)

    def test_noncoordinate_pivots(self):
        cols = ((0,2), (-3,1), (1,1))
        inv = ow.inverse(cols, 2, 2)
        for x,y in product(range(-3,4), repeat=2):
            actual = ow.rows_for(cols, (x,y), inv, 3)
            expected = [[u,v,k] for k in range(-3,4) for u,v in product(range(-4,5),repeat=2)
                        if k-3*v==x and 2*u+v+k==y]
            self.assertEqual(actual, expected)

    def test_rounding(self):
        for z,k in product([(1,-2,10),(-5,12,13),(0,1,1),(3,0,1),(0,0,1)],range(-5,6)):
            with self.subTest(z=z,k=k):
                n,out = ow.coefficient(z,k,10**18)
                self.assertGreater(n,0)
                self.assertEqual(out,sp.factor(z,k,10**18))
        with patch.object(sp,"factor",return_value=(0,0)), self.assertRaises(sp.Invalid):
            ow.coefficient((1,-2,10),1,10**18)

    def test_malformed(self):
        q = request()
        result = sp.solve(q)
        for change in ("missing", "duplicate", "reverse", "tail", "key", "output", "time"):
            with self.subTest(change=change), self.assertRaises(sp.Invalid):
                r = deepcopy(result)
                p = r["plan"]
                if change=="missing":
                    p["orders"].pop()
                elif change=="duplicate":
                    p["orders"].append(p["orders"][0])
                elif change=="reverse":
                    p["orders"].reverse()
                elif change=="tail":
                    p["tail_ticks"] += 1
                elif change=="key":
                    p["free"] = True
                elif change=="output":
                    r["output"]["real"][0] += 1
                else:
                    r["request"]["time"] = "-1/1000"
                ow.emit(q,r,full=True)

    def test_full_series(self):
        q = request()
        r = sp.solve(q)
        with patch.object(sp, "plan", side_effect=AssertionError("producer called")):
            text = ow.emit(q,r,full=True)
        self.assertIn("theorem reading",text)
        self.assertIn("SparseReading 2 (500, 501)",text)
        self.assertIn("SparseReading 2 (1, 2)",text)
        self.assertEqual(text.count("theorem factor"),6)
        self.assertIn("![3, -1], ![1, 0], ![-1, 1]",text)
        self.assertNotIn("sorry",text)
        self.assertNotIn("native_decide",text)
        self.assertNotIn("theorem reading",ow.emit(q,r))

    def test_empty_active_fiber(self):
        q = dict(request(), pairs=[[[2],1,0], [[4],-1,0]])
        r = sp.solve(q)
        self.assertEqual(r["plan"]["orders"], [])
        text = ow.emit(q,r,full=True)
        self.assertIn("def rows : List (Fin 2 → ℤ) := []",text)
        self.assertIn("theorem reading",text)
        self.assertNotIn("False.elim member",text)

    def test_limits(self):
        for q in (dict(request(),time=0),dict(request(),time=2),
                  dict(request(),detector=[-2])):
            r = sp.solve(q)
            with self.assertRaises(sp.Limit):
                ow.emit(q,r,full=True)
        q = dict(request(),time=0)
        self.assertIn("Fin 0",ow.emit(q,sp.solve(q)))

    def test_cli(self):
        with TemporaryDirectory() as tmp:
            src,res,dst = (Path(tmp)/n for n in ("in.json","out.json","Check.lean"))
            src.write_bytes(sp.wire(request()))
            res.write_bytes(sp.wire(sp.solve(request())))
            cmd = [sys.executable, "-IB", str(Path(ow.__file__)), "--reading", src,res,dst]
            self.assertEqual(subprocess.run(cmd,capture_output=True).returncode,0)
            data = dst.read_bytes()
            self.assertEqual(subprocess.run(cmd,capture_output=True).returncode,2)
            self.assertEqual(dst.read_bytes(),data)
            self.assertEqual(subprocess.run(cmd[:-1]+[src],capture_output=True).returncode,2)
            self.assertEqual(subprocess.run(cmd[:-1]+[Path(tmp)/"out.txt"],capture_output=True).returncode,2)


if __name__ == "__main__":
    unittest.main()
