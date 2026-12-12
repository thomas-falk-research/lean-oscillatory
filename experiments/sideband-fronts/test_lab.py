# SPDX-License-Identifier: Apache-2.0
"""Adversarial small cases. Run with python -m unittest -v test_lab."""
from fractions import Fraction as F
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest

from flint import arb, ctx
from bias import audit
from lab import exact, read_scan, POWERS
from waves import Budget, coefficient, endpoints, in_window, optical, peak

HERE = Path(__file__).resolve().parent


def recurrence(a, b, n, degree=44):
    # Polynomial multiplication on the infinite line in exact rationals.
    kernel = [(1, F(a)/2), (-1, -F(a)/2), (2, F(b)/2), (-2, -F(b)/2)]
    state = {0: F(1)}
    total, error = F(n == 0), F(1)
    for k in range(1, degree+1):
        next_state = {}
        for site, value in state.items():
            for offset, weight in kernel:
                j = site + offset
                next_state[j] = next_state.get(j, F(0)) + value*weight/k
        state = next_state
        total += state.get(n, 0)
        error *= (abs(F(a))+abs(F(b)))/k
    return total, error*(abs(F(a))+abs(F(b)))/(degree+1)


class TestNumerics(unittest.TestCase):
    def test_exact_signed_inputs(self):
        rng = random.Random(217)
        for i in range(24):
            a, b = F(rng.randrange(-12,13),4), F(rng.randrange(-8,9),4)
            n = rng.randrange(-8,9)
            center, rad = recurrence(a,b,n)
            self.assertLess(rad, F(1,10**20))
            for route in ('real','shift'):
                value, _ = coefficient(a,b,n,route=route)
                lo, hi = map(F,endpoints(value))
                self.assertLess(hi-lo,F(1,10**12))
                self.assertLessEqual(lo,center+rad)
                self.assertGreaterEqual(hi,center-rad)

    def test_boundary_and_phase(self):
        for n in (-5, 0, 3):
            self.assertTrue(coefficient(0,0,n)[0].contains(int(n==0)))
        self.assertTrue(coefficient(0,2,1)[0].contains(0))
        c = coefficient(2,F(-1,4),1)[0]
        self.assertFalse(c.overlaps(coefficient(2,F(-1,4),-1)[0]))
        self.assertFalse(c.overlaps(coefficient(2,F(1,4),1)[0]))
        self.assertTrue(c.overlaps(coefficient(-2,F(1,4),-1)[0]))
        # Discarding all but the endpoint would miss the interior vertex.
        self.assertEqual(peak(arb(1),arb(-1),arb(1)),arb('9/8'))
        self.assertEqual(peak(arb(1),arb(-1),arb(0)),arb(1))

    def test_window(self):
        self.assertTrue(in_window(32,-4,26))
        self.assertFalse(in_window(32,-4,27))
        with self.assertRaises(ValueError):
            coefficient(32,-4,27,route='front')
        a = 10**12
        z, plan = coefficient(a,-a//8,3*a//4)
        self.assertLessEqual(plan['evaluations'],57)
        self.assertLess(2*z.rad(),arb('1e-12'))
        with self.assertRaises(Budget):
            coefficient(128,-16,96,cap=1)
        with self.assertRaises(TypeError):
            coefficient(1.0,0,1)

    def test_tiny_tails(self):
        with ctx.workprec(176):
            tiny = arb(2)**(-10**12)
            self.assertEqual(endpoints(tiny, 4), ['0.0000', '0.0001'])
            self.assertEqual(endpoints(-tiny, 4), ['-0.0001', '0.0000'])
        z, plan = coefficient(1, 0, 10**12, cap=32)
        self.assertLess(abs(z), arb('1e-12'))
        self.assertLessEqual(plan['evaluations'], 32)

    def test_drive_limits_and_ties(self):
        with ctx.workprec(160):
            z = optical(arb(0),arb(0),arb(0),arb(0))
            self.assertTrue(z[0].contains(1) and all(x.contains(0) for x in z[1:]))
            p = optical(arb('.1'),arb('.98'),arb.pi()/2,arb(0))
            q = optical(arb('.1'),arb('.98'),-arb.pi()/2,arb(0))
            self.assertTrue(p[1].overlaps(q[2]))
            self.assertFalse(p[1].overlaps(q[1]))
            with self.assertRaises(Budget):
                optical(arb(1),arb(1),arb(0),arb(0),cap=4)

    def test_two_row_witness(self):
        scan = read_scan(HERE/'examples/bias.csv', ['bias_v',*POWERS])
        e = F(audit(scan)[0]['epsilon'])
        self.assertTrue(F('.00194256') < e < F('.00194257'))
        scan[0][-2:] = [F('.1'),F('.1')]
        scan[1][-2:] = [F('.2'),F('.2')]
        self.assertEqual(audit(scan)[0]['epsilon'], '0')
        # Constructed opposite sign and a vertical line.
        for vals in ((0,1,1,0),(0,0,1,0)):
            self.assertEqual(audit([[v,0,*vals] for v in ['a','b']])[0]['epsilon'],'0')

    def test_exact_io(self):
        self.assertEqual(exact('.02'),F(1,50))
        for bad in ['nan','1e-3','0,3',False,'-Inf','2'*1000]:
            with self.assertRaises(ValueError):
                exact(bad)
        with tempfile.TemporaryDirectory() as d:
            for rows in [['pm_vpi', '0.2', '1/5'], ['pm_vpi', 'nan'], ['v', '.23']]:
                p = Path(d)/'data.csv'
                p.write_text('\n'.join(rows)+'\n')
                with self.assertRaises(ValueError):
                    read_scan(p,['pm_vpi'])

    def test_cli(self):
        cases = [('bias --epsilon .0019 --csv examples/bias.csv',0,'MODEL_CONTRADICTION'),
                 ('bias --epsilon .002 --csv examples/bias.csv',0,'INCONCLUSIVE'),
                 ('drive --csv examples/grid.csv',0,'MODEL_THRESHOLD_MET'),
                 ('drive --minimum .31',0,'MODEL_BELOW_THRESHOLD'),
                 ('drive --minimum .29 --pm-radius .005',0,'UNRESOLVED'),
                 ('walk 8192 -1024 6144 --cap 1',2,'RESOURCE_LIMIT'),
                 ('walk 1 1/0 1',3,'INVALID_INPUT'),
                 ('drive --pm-radius -1',3,'INVALID_INPUT')]
        for args, code, name in cases:
            proc = subprocess.run([sys.executable,'-B','lab.py',*args.split()],cwd=HERE,
                                  capture_output=True,text=True,timeout=10)
            self.assertEqual(proc.returncode,code,proc.stderr)
            self.assertEqual(json.loads(proc.stdout)['decision'],name)


if __name__ == '__main__':
    unittest.main()
