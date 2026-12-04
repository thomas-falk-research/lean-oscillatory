# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""The example examples/python/sim_entry_journey.py runs, and its three levels agree on the frozen endpoints.

Run from the python/ directory:  python3 -m unittest -v tests.test_sim_journey
"""
import os
import subprocess
import sys
import unittest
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


if __name__ == "__main__":
    unittest.main()
