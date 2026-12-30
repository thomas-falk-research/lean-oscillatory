# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Exact walk, enumeration and replay checks for the sparse hopping series."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import sparse_series as series
from sparse_series import Invalid, Limit, audit_plan, check, decode, model, plan, solve, wire


def direct_walk(q):
    """Independent small-case reference. No series, lattice planner or scaled factor code."""
    src, dest = tuple(q["source"]), tuple(q["detector"])
    t = Q(q["time"])
    hops = {(0,) * len(src): (Q(q["diagonal"]), Q(0))}
    for z, r, s in q["pairs"]:
        hops[tuple(z)] = (Q(r), Q(s))
        hops[tuple(-x for x in z)] = (Q(r), -Q(s))
    D = lcm(*(v.denominator for pair in hops.values() for v in pair))
    kernel = [(z, int(a*D), int(b*D)) for z, (a, b) in hops.items()]
    mass = abs(t) * sum(abs(a) + abs(b) for _, a, b in kernel) / D
    if mass > 6:
        raise Limit("walk diagnostic mass")
    column = {src: (1, 0)}
    re = im = Q()
    weight = Q(1)
    error = Q(1)
    for j in range(80):
        a, b = column.get(dest, (0, 0))
        re += a * weight
        im += b * weight
        error *= mass / (j+1)
        if error < Q(1, 10**(q["digits"]+12)):
            prob = re*re + im*im
            # ||z|² - |w|²| <= e(2+e) when |z|<=1 and |w-z|<=e.
            return [(re, error), (im, error), (prob, error*(2+error))]
        weight *= t / (D*(j+1))
        out = {}
        for site, (a, b) in column.items():
            for z, c, d in kernel:
                x = tuple(i+k for i, k in zip(site, z))
                r, s = out.get(x, (0, 0))
                if q["convention"] == "physical":
                    out[x] = (r + a*d + b*c, s - a*c + b*d)
                else:
                    out[x] = (r - a*d - b*c, s + a*c - b*d)
        column = {v: x for v, x in out.items() if x != (0, 0)}
    raise Limit("walk diagnostic degree")


def example():
    return dict(domain="infinite-Z^d", source=[-2], detector=[-1], time="1/5",
                convention="physical", diagonal="1/3", pairs=[[[1], -1, "1/2"]], digits=10)


class SeriesTests(unittest.TestCase):
    def checked(self, q, *, exact_boundary=False):
        raw = wire(solve(q))
        result = check(q, raw)
        for key, (ref, error) in zip(("real", "imag", "probability"), direct_walk(q)):
            lo, hi = (Q(x, result["scale"]) for x in result[key])
            self.assertTrue(lo <= hi and hi-lo <= Q(1, 10**q["digits"]))
            if exact_boundary and lo == hi:
                # The direct remainder can extend past an exact zero or one.
                self.assertTrue(ref-error <= lo <= ref+error)
            else:
                self.assertTrue(lo <= ref-error and ref+error <= hi, (key, ref, error, lo, hi))
        return result

    def test_public_physical(self):
        q = example()
        ans = self.checked(q)
        for key, lo, hi, d in [("real", 110297178, 110297323, 10**9),
                               ("imag", 188111587, 188111731, 10**9),
                               ("probability", 475514366, 475515229, 10**10)]:
            a, b = ans[key]
            self.assertTrue(Q(lo, d) <= Q(a, ans["scale"]) <= Q(b, ans["scale"]) <= Q(hi, d))
        self.assertEqual(ans, self.checked(dict(q, pairs=[[[-1], -1, "-1/2"]])))
        self.assertEqual(ans, self.checked(dict(q, source=[10], detector=[11])))
        r = self.checked(dict(q, time="-1/5", source=[-1], detector=[-2]))
        self.assertEqual(ans["real"], r["real"])
        self.assertEqual(ans["imag"], [-i for i in reversed(r["imag"])])

    def test_phase_and_orientation_controls(self):
        # USER-SIM-1 has one hop. Probability alone cannot distinguish
        # these changes to the amplitude, even with infinite precision.
        q = example()
        raw = wire(solve(q))
        ans = check(q, raw)
        self.assertEqual(ans, self.checked(dict(q, convention="repository", diagonal="-1/3",
                                               pairs=[[[1], 1, "-1/2"]])))
        for edit in [dict(convention="repository"), dict(diagonal=0), dict(time="-1/5"),
                     dict(pairs=[[[1], -1, "-1/2"]]), dict(source=[-1], detector=[-2])]:
            other = dict(q, **edit)
            r = self.checked(other)
            self.assertEqual(r["probability"], ans["probability"])
            self.assertTrue(any(r[k][1] < ans[k][0] or ans[k][1] < r[k][0]
                                for k in ("real", "imag")))
            with self.assertRaisesRegex(Invalid, "request"):
                check(other, raw)

    def test_empty_and_zero(self):
        for t in ["0", "-1/5"]:
            r = self.checked(dict(example(), pairs=[], time=t, detector=[-2]), exact_boundary=True)
            self.assertEqual(r["probability"], [r["scale"]]*2)
            r = self.checked(dict(example(), pairs=[], time=t), exact_boundary=True)
            for name in ("real", "imag", "probability"):
                self.assertEqual(r[name], [0, 0])
        for target, value in (([-1], 0), ([-2], 10**14)):
            r = self.checked(dict(example(), time=0, detector=target), exact_boundary=True)
            self.assertEqual(r, dict(scale=10**14, real=[value]*2, imag=[0, 0], probability=[value]*2))

    def test_nonprimitive_and_unused_row(self):
        for y in ([1, 0], [4, 1]):
            q = dict(example(), source=[0, 0], detector=y, pairs=[[[2, 0], 1, 0]])
            self.assertEqual(self.checked(q, exact_boundary=True)["probability"], [0, 0])
        self.checked(dict(q, detector=[-4, 0]))

    def test_dependent_cases(self):
        for s in (-1, 1):
            self.checked(dict(example(), source=[0, 0], detector=[s, 0], digits=18,
                              pairs=[[[1, 1], 1, 0], [[2, 0], 0, 1], [[0, 1], 1, s]]))
        self.checked(dict(example(), source=[0, 0, 0], detector=[1, -1, 0], digits=1,
                          pairs=[[[1, 0, 0], 1, 1], [[0, 1, 0], 0, -1],
                                 [[1, 1, 0], 1, 0]]))
        q = dict(example(), source=[0]*3, detector=[1, 1, -1], convention="repository",
                 time="-1/29", pairs=[[[1, 0, 0], 1, 1], [[0, 1, 0], 0, -1],
                                      [[0, 0, 1], 1, 0], [[1, 1, 1], -1, 1]])
        self.checked(q)

    def test_empty_truncation_is_not_a_zero_witness(self):
        # 8*u + 7*v = 4 requires v = 4 (mod 8). At this precision no
        # retained order reaches the detector, but the omitted orders can.
        q = dict(example(), source=[0], detector=[4], digits=1, time="1/100",
                 pairs=[[[8], 2, 0], [[7], 1, 0]])
        claim = solve(q)
        self.assertEqual(claim["plan"]["orders"], [])
        self.assertGreater(claim["plan"]["tail_ticks"], 0)
        result = check(q, wire(claim))
        self.assertGreater(result["probability"][1], 0)
        claim["plan"]["tail_ticks"] = 0
        with self.assertRaisesRegex(Invalid, "tail"):
            check(q, wire(claim))

    def test_enumeration(self):
        # One equation. For any |k|<=N the other order is bounded by 3*N+2.
        for a, b in combinations([1, 2, 3], 2):
            for delta in range(-2, 3):
                q = dict(example(), source=[0], detector=[delta], pairs=[[[a], 1, 0], [[b], 2, 0]])
                m = model(q)
                p = plan(m)
                audit_plan(m, p)
                n = p["cutoff"]
                possible = range(-3*n-2, 3*n+3)
                expected = {(u, v) for u, v in product(possible, repeat=2)
                            if u*a+v*b == delta and abs((u, v)[p["free"]]) <= n}
                self.assertEqual(set(map(tuple, p["orders"])), expected)

    def test_small_cubes(self):
        # Exhaust the cube only, independently of the choice of pivot minor.
        rng = random.Random(205139)
        for dim in (1, 2, 3):
            offsets = [v for v in product(range(-2, 3), repeat=dim) if v > (0,)*dim]
            for size in range(1, dim + 2):
                for _ in range(40):
                    cols = rng.sample(offsets, size)
                    rows = list(zip(*cols))

                    def displacement(w):
                        return [sum(a*b for a, b in zip(row, w)) for row in rows]

                    target = displacement([rng.randint(-2, 2) for _ in cols])
                    target[0] += rng.getrandbits(1)
                    q = dict(example(), source=[0]*dim, detector=target,
                             pairs=[[list(v), rng.choice([-2, 1]), 1] for v in cols])
                    m = model(q)
                    p = plan(m)
                    audit_plan(m, p)
                    self.assertTrue(p["free"] is None or p["cutoff"] >= 2)
                    got = {tuple(w) for w in p["orders"] if max(map(abs, w)) <= 2}
                    want = {w for w in product(range(-2, 3), repeat=size)
                            if displacement(w) == target}
                    self.assertEqual(got, want, q)

    def test_tampering(self):
        q = dict(example(), pairs=[[[1], 1, 0], [[2], 0, 1]])
        original = wire(solve(q))
        check(q, original)
        for reason, change in [
            ("incomplete or altered orders", lambda p: p["orders"].pop()),
            ("incomplete or altered orders", lambda p: p["orders"].append(p["orders"][0])),
            ("incomplete or altered orders", lambda p: p["orders"][1].__setitem__(0, 100)),
            ("incomplete or altered orders", lambda p: p["orders"].reverse()),
            ("incomplete or altered orders", lambda p: p["orders"][0].__setitem__(0, True)),
            ("free order", lambda p: p.update(free=True)),
            ("dependent basis", lambda p: p.update(free=None, cutoff=0, tail_ticks=0)),
            ("tail", lambda p: p.update(tail_ticks=0)),
            ("cutoff", lambda p: p.update(cutoff=97)),
        ]:
            claim = decode(original)
            change(claim["plan"])
            with self.assertRaisesRegex(Invalid, reason):
                check(q, wire(claim))
        claim = decode(original)
        claim["output"]["probability"][1] -= 1
        with self.assertRaisesRegex(Invalid, "output"):
            check(q, wire(claim))
        with self.assertRaisesRegex(Invalid, "request"):
            check(dict(q, convention="repository"), original)

    def test_replay_independent_of_planner(self):
        q = dict(example(), pairs=[[[1], 1, 0], [[2], 0, 1]])
        record = solve(q)
        raw = wire(record)
        with patch.object(series, "plan", side_effect=AssertionError), \
                patch.object(series, "cutoff", side_effect=AssertionError):
            self.assertEqual(check(q, raw), record["output"])
        # Same displacement and answer, different experimental request.
        q["source"][0] += 1
        q["detector"][0] += 1
        self.assertEqual(wire(record), raw)
        self.assertEqual(solve(q)["output"], record["output"])
        with self.assertRaisesRegex(Invalid, "request"):
            check(q, raw)

    def test_input_rejections(self):
        for edit, why in [
            (dict(source=[True]), "site"), (dict(time=0.25), "exact scalar"),
            (dict(time="1/0"), "rational"), (dict(diagonal="1e3"), "rational"),
            (dict(digits=True), "precision"), (dict(domain="periodic"), "domain"),
            (dict(pairs=[[[1], 1, 0], [[-1], 1, 0]]), "duplicate pair"),
            (dict(pairs=[[[0], 1, 0]]), "diagonal"), (dict(pairs=[[[1], 0, 0]]), "zero pair"),
            (dict(ignored=False), "request shape"), (dict(convention="auto"), "convention"),
        ]:
            with self.assertRaisesRegex(Invalid, why):
                solve(dict(example(), **edit))
        for raw, why in [(rb'{"x":1,"\u0078":2}', "duplicate key"),
                         (b'{"x":NaN}', "noninteger"), (b" "*65537, "byte limit"),
                         (b"9"*65, "integer length"), (b"["*20+b"]"*20, "nesting"),
                         (b"["*3000+b"]"*3000, "nesting"), (bytes([255]), "invalid JSON")]:
            with self.assertRaisesRegex(Invalid, why):
                decode(raw)

    def test_cli(self):
        def run(status, *args):
            proc = subprocess.run([sys.executable, "-IBS", series.__file__, *args],
                                  capture_output=True, timeout=15)
            self.assertEqual(proc.returncode, status, proc.stderr)
            if status:
                self.assertEqual(proc.stdout, b"")
                return proc.stderr
            self.assertEqual(proc.stderr, b"")
            return proc.stdout

        with TemporaryDirectory() as work:
            request, result = Path(work)/"request.json", Path(work)/"result.json"
            run(1, "solve", request)
            request.write_bytes(wire(example()))
            result.write_bytes(run(0, "solve", request))
            replay = decode(run(0, "check", request, result))
            self.assertEqual(replay, dict(status="REPLAY_MATCH", output=solve(example())["output"]))
            result.write_bytes(b" "*65536 + b"{}")
            self.assertEqual(decode(run(2, "check", request, result))["reason"], "byte limit")
            request.write_bytes(wire(dict(example(), pairs=[[[i], 1, 0] for i in (1, 2, 3)])))
            self.assertEqual(decode(run(3, "solve", request))["status"], "UNRESOLVED")

    def test_limits(self):
        with self.assertRaisesRegex(Limit, "more than one"):
            solve(dict(example(), pairs=[[[i], 1, 0] for i in (1, 2, 3)]))
        with self.assertRaisesRegex(Limit, "scaled rate"):
            solve(dict(example(), time=100))
        with self.assertRaisesRegex(Limit, "coefficient order"):
            solve(dict(example(), source=[0, 0], detector=[80, -80],
                       pairs=[[[1, 0], 1, 0], [[8, 1], 1, 0]]))


if __name__ == "__main__":
    unittest.main()
