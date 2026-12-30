# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Exact controls for phase.py. All scans are synthetic."""

from fractions import Fraction as F
import hashlib
from itertools import permutations, product
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import phase

RETRY = b"attempt,slot,power_uW\n0,0,LOST\n1,0,3\n2,1,3\n"


def record(values):
    rows = "".join(f"{i},{i},{v}\n" for i, v in enumerate(values))
    return ("attempt,slot,power_uW\n" + rows).encode("ascii")


def scan(values, q="1/2", d="0"):
    return phase.read(q, d, "0", str(len(values)), record(values), attest=True, exact=True)


def center(report):
    a, b = report["estimate_ratio_hex"]
    return F(int(a, 16), int(b, 16))


def interval(q, d, values):
    """Enumerate regular subsets directly, using rational arithmetic."""
    m = len(values)
    candidates = []
    for stride in range(1, m + 1):
        if m % stride:
            continue
        n = m // stride
        ratio = (1 + q**n) / (1 - q**n)
        for start in range(stride):
            mean = sum(map(F, values[start::stride])) / n
            candidates.append((mean / ((1 + d) * ratio), mean * ratio / (1 - d)))
    return max(a for a, _ in candidates), min(b for _, b in candidates)


class Planner(unittest.TestCase):
    def test_exact_budget(self):
        for target, paid in [("8/17", 3), ("0.470588235294117647058823529411", 4),
                             ("0.470588235294117647058823529412", 3)]:
            plan = phase.plan("1/2", "0", "1", target)
            self.assertEqual(plan["max_attempts"], paid)
            self.assertEqual(plan["raw_min_attempts"], 4)
        self.assertEqual(phase.plan("1/2", "0.01", "1", "0.05")["successes"], 6)

    def test_direct_search(self):
        for q, d, margin in product(map(F, ("0", "1/8", "1/2", "4/5")),
                                    map(F, ("0", "1/20")), map(F, ("1/100", "1/10", "1/2"))):
            tol = d + margin
            p = phase.plan(str(q), str(d), "2", str(tol))
            for raw, field in [(False, "max_attempts"), (True, "raw_min_attempts")]:
                for n in range(1, 100):
                    h = (1 + d) * (1 + q**n) / (1 - q**n)
                    lo = (1 - d*d) / h
                    loss = h - 1 if raw else (h - lo) / (h + lo)
                    if loss <= tol:
                        break
                self.assertLessEqual(loss, tol)
                self.assertEqual(p[field], n + 2)

    def test_floor_and_capacity(self):
        for args in [("1/2", "0", "0", "0"), ("0", "0.1", "0", "0.09")]:
            self.assertEqual(phase.plan(*args)["status"], "IMPOSSIBLE")
        self.assertEqual(phase.plan("0", "0.1", "4095", "0.1")["max_attempts"], 4096)
        self.assertEqual(phase.plan("0", "0", "4096", "0")["status"], "CAP")
        self.assertEqual(phase.plan("0.99999", "0", "0", "0.1")["status"], "CAP")
        p = phase.plan("1/2", "0", "4094", "8/17")
        self.assertEqual((p["max_attempts"], p["raw_min_attempts"]), (4096, ">4096"))


class Bounds(unittest.TestCase):
    def test_retry_and_decimal_loss(self):
        answer = phase.read("1/2", "0", "1", "2", RETRY, attest=True, exact=True)
        self.assertEqual(answer["sha256"], hashlib.sha256(RETRY).hexdigest())
        self.assertEqual((answer["low_uW"], answer["high_uW"]), ("1.8", "5"))
        self.assertEqual(center(answer), F(45, 17))
        self.assertGreater(1 - F(answer["estimate_uW"]) / 5, F(8, 17))
        self.assertGreaterEqual(F(answer["printed_error_up"]), 1 - F(answer["estimate_uW"]) / 5)
        other = phase.read("0", "0", "1", "2", RETRY, attest=True, exact=True)
        self.assertEqual(other["sha256"], answer["sha256"])
        self.assertEqual(center(other), 3)

    def test_intervals(self):
        for n in range(1, 13):
            for q in map(F, ("0", "1/4", "2/3")):
                for d in map(F, ("0", "1/10")):
                    values = [10 + (i % 3 - 1 if d else 0) for i in range(n)]
                    low, high = interval(q, d, values)
                    out = scan(values, str(q), str(d))
                    self.assertLessEqual(F(out["low_uW"]), low)
                    self.assertGreaterEqual(F(out["high_uW"]), high)
                    self.assertEqual(center(out), 2 * low * high / (low + high))
                    self.assertLessEqual(low, 10)
                    self.assertGreaterEqual(high, 10)
                    for endpoint in (low, high):
                        loss = abs(F(out["estimate_uW"]) / endpoint - 1)
                        self.assertGreaterEqual(F(out["printed_error_up"]), loss)

    def test_regular_sources(self):
        # Aligned q=1/2 sources and a reflected pair with cos(offset) = -5/8.
        for values, mass in [([45, 9, 5, 9], 15), ([63, 21, 9, 7, 9, 21], 21),
                             ([7, 1, 1], F(7, 3)), ([6, 25, 25], 15)]:
            for i in range(len(values)):
                v = values[i:] + values[:i]
                for order in (v, v[::-1]):
                    a = scan(order)
                    self.assertLessEqual(F(a["low_uW"]), mass)
                    self.assertGreaterEqual(F(a["high_uW"]), mass)
        self.assertEqual(center(scan(["0.9", "1.1"], "0", "0.1")), 1)

    def test_conflicts(self):
        out = scan([2, "0.5", 2, "0.5"])
        self.assertEqual((out["subgrid_size"], out["first_slot"]), (2, 1))
        self.assertEqual(scan([9, 1])["status"], "OUTER_BOUND")
        self.assertEqual(scan([9, "0.999999999999999999999999999999"])["status"], "CONFLICT")
        for q, d, row in [("1/2", "0", (9, 1, "1.5")), ("1/2", "0", (1, 5, 5)),
                          ("1/4", "0", (5, 7, 12)), ("1/5", "0", (7, 11, 13)),
                          ("1/5", "1/3", (7, 23, 25))]:
            for v in permutations(row):
                self.assertEqual(scan(v, q, d)["reason"], "incompatible triple")
        self.assertEqual(scan([1, 1, 8], d="1/5")["status"], "OUTER_BOUND")
        self.assertEqual(scan([1, 1, 8])["status"], "CONFLICT")
        self.assertEqual(scan([7, 1, 4, 4, 4, 4, 4, 4])["reason"], "incompatible mass intervals")
        self.assertEqual(scan([4, 1] + ["2.5"]*5)["reason"], "adjacent contrast")

    def test_incomplete_outer_test(self):
        # Equality forces both odd slots to be equal. The current tests miss it.
        out = scan([50, 17, 50, 19])
        self.assertEqual((out["status"], out["low_uW"], out["high_uW"]),
                         ("OUTER_BOUND", "30", "30"))


class Interface(unittest.TestCase):
    def test_invalid(self):
        for s in ["", "+1", "-0", "0.", "00", "1e-2", " 0", "0\n", "1/0", "1/02",
                  "NaN", "０", "0." + "1"*31, 0, False, None]:
            with self.assertRaises(ValueError):
                phase.plan(s, "0", "0", "1/2")
        for args in [("1", "0", "0", "0"), ("0", "1", "0", "0"),
                     ("0", "0", "4097", "0"), ("0", "0", "0", "1")]:
            with self.assertRaises(ValueError):
                phase.plan(*args)
        for data in [b"", RETRY[:-1], RETRY.replace(b"\n", b"\r\n"),
                     RETRY + b"3,2,1\n", RETRY.replace(b"1,0,", b"1,1,"),
                     RETRY.replace(b"2,1,", b"3,1,"), record(["1/2"]), record([0]),
                     record(["1e3"]), b"\xff", b"0"*400001, bytearray(RETRY)]:
            with self.assertRaises(ValueError):
                phase.read("1/2", "0", "1", "2", data, attest=True)
        for args in [dict(attest=1), dict(exact=0)]:
            with self.assertRaises(ValueError):
                phase.read("1/2", "0", "1", "2", RETRY, **args)

    def test_cli(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "attempts.csv"
            path.write_bytes(RETRY)

            def run(code, status, *args):
                proc = subprocess.run([sys.executable, "-IBS", str(HERE / "phase.py"), *args],
                                      cwd=work, capture_output=True, timeout=30)
                self.assertEqual((proc.returncode, proc.stderr), (code, b""), proc)
                answer = json.loads(proc.stdout)
                self.assertEqual(answer["status"], status)
                return answer

            args = ["ratio", "1/2", "0", "1", "2", path.name]
            flag = "--calibrated"
            self.assertEqual(center(run(0, "OUTER_BOUND", *args, flag)), F(45, 17))
            self.assertEqual(run(3, "ABSTAIN", *args)["reason"], "missing calibration")
            run(2, "INVALID", *args, flag, flag)
            run(2, "INVALID", *args, "--calibrate")
            run(1, "IMPOSSIBLE", "plan", "1/2", "0", "0", "0")
            run(3, "CAP", "plan", "1/2", "0", "4096", "0.9")
            run(0, "PLAN", "plan", "1/2", "0", "1", "8/17")
            link = path.with_suffix(".link")
            link.symlink_to(path)
            run(2, "INVALID", *args[:-1], link.name, flag)
            path.write_bytes(RETRY[:-6])
            self.assertEqual(run(3, "ABSTAIN", *args, flag)["reason"], "incomplete")
            path.write_bytes(RETRY[:-6] + b"2,1,LOST\n")
            self.assertEqual(run(3, "ABSTAIN", *args, flag)["reason"], "loss budget")
            # A terminal excess loss is an abstention. Continuing is a roster error.
            early = b"attempt,slot,power_uW\n0,0,LOST\n"
            zero = ["read", "1/2", "0", "0", "2", path.name]
            path.write_bytes(early)
            self.assertEqual(run(3, "ABSTAIN", *zero, flag)["reason"], "loss budget")
            path.write_bytes(early + b"1,0,3\n")
            self.assertEqual(run(2, "INVALID", *zero, flag)["reason"], "roster")
            run(2, "INVALID", *zero)
            missing = "absent-local-experiment.csv"
            out = run(2, "INVALID", *zero[:-1], missing, flag)
            self.assertNotIn(missing, out["reason"])
            path.write_bytes(record([9, 1, "1.5"]))
            run(1, "CONFLICT", "read", "1/2", "0", "0", "3", path.name, flag)


if __name__ == "__main__":
    unittest.main()
