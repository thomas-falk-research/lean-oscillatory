# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0

"""Check archived assertions independently of FLINT and the planner."""
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import unittest

from models import exact, fingerprint, parse
from obstructions import check_obstruction
from reference import check

ROOT = Path(__file__).resolve().parent


class ArchiveTests(unittest.TestCase):
    def test_exact_input(self):
        self.assertEqual(exact("1.25e-1"), Fraction(1, 8))
        for value in (True, 0.125, "1/0", "0e1000", "0E-1000", "1e999", "1e1_000"):
            with self.subTest(value=value), self.assertRaises(ValueError):
                exact(value)

    def test_decisions(self):
        ids = set()
        statuses = Counter()
        for line in (ROOT / "evidence/campaign.jsonl").read_text().splitlines():
            row = json.loads(line)
            with self.subTest(case=row["id"]):
                self.assertNotIn(row["id"], ids)
                ids.add(row["id"])
                req, result = row["request"], row["report"]
                parse(req)
                self.assertEqual(result["request_sha256"], fingerprint(req))
                status = result["status"]
                statuses[status] += 1
                ref = check(req, result)
                lower = check_obstruction(req, result)
                self.assertEqual(ref, row["reference"])
                self.assertEqual(lower, row["obstruction_reference"])
                if status == "PLAN":
                    self.assertTrue(ref["meets_target"])
                elif status != "UNRESOLVED":
                    self.assertTrue(lower["verified"])
        self.assertEqual(statuses, {"PLAN": 46, "UNRESOLVED": 33, "BUDGET_IMPOSSIBLE": 33,
                                    "SINGLE_SETTING_BLIND": 1, "INDISTINGUISHABLE": 5})


if __name__ == "__main__":
    unittest.main()
