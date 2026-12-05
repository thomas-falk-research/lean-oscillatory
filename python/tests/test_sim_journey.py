# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""The example examples/python/sim_entry_journey.py runs; level 1 is labelled a development calculation and meets its
tolerance, its centres equal the exact level-2 centres, and the level-2 numbers equal the frozen endpoints (level 1's
intervals are wider and need not equal them). A candidate in the opposite time convention makes the script fail.

Run from the python/ directory:  python3 -m unittest -v tests.test_sim_journey
"""
import importlib.util
import io
import os
import subprocess
import sys
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "examples/python/sim_entry_journey.py"


class SimJourney(unittest.TestCase):
    def test_runs_and_matches_the_frozen_endpoints(self):
        env = dict(os.environ, PYTHONPATH=str(ROOT / "python"))
        p = subprocess.run([sys.executable, str(SCRIPT)], capture_output=True, text=True, env=env, timeout=600)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn("SimEntryTwoStatement: endpoints equal the level-2 numbers", p.stdout)
        self.assertIn("SimEntryEightStatement: endpoints equal the level-2 numbers", p.stdout)
        self.assertIn("N=2: centre 0 + 1/10 i, radius 1/750, probability in [1369/140625, 1444/140625]", p.stdout)
        for N in (2, 8):
            self.assertRegex(p.stdout, rf"N={N}: development-calculation; probability in \[[0-9.]+, [0-9.]+\] "
                                       r"\(rounded outward\), width \S+; tolerance 1/1000: met")
        self.assertEqual(p.stdout.count("level-1 centre equal"), 2)
        self.assertNotIn("CERTIFIED", p.stdout.upper().replace("UNCERTIFIED", ""))

    def test_opposite_time_convention_fails(self):
        sys.path.insert(0, str(ROOT / "python"))
        try:
            spec = importlib.util.spec_from_file_location("sim_entry_journey_planted", SCRIPT)
            J = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(J)
        finally:
            sys.path.remove(str(ROOT / "python"))
        honest = J.taylor_candidate
        # planted: the candidate of u' = -iHu (time reversed: coefficient of s^k times (-1)^k)
        J.taylor_candidate = lambda N: {x: [(c[0] * (-1) ** k, c[1] * (-1) ** k) for k, c in enumerate(row)]
                                        for x, row in honest(N).items()}
        with redirect_stdout(io.StringIO()) as out:
            self.assertEqual(J.main(), 1)
        self.assertIn("level-1 centre DIFFERS", out.getvalue())


if __name__ == "__main__":
    unittest.main()
