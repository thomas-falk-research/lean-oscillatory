# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Differential and negative controls for the polygon calculation."""

from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
import random
import shutil
import tempfile
import unittest

if __package__:
    from . import check_windows as geom
else:
    import check_windows as geom


EPS = Q(1, 10**24)


def threshold(triple):
    """Alternative calculation using a contrast annihilating the affine drift."""
    i, j, k = triple
    c = (k[0] - j[0], i[0] - k[0], j[0] - i[0])
    delta = abs(sum(w * row[1] for w, row in zip(c, triple)))
    base = sum(abs(w) * row[2] for w, row in zip(c, triple))
    scale = sum(abs(w) * row[3] for w, row in zip(c, triple))
    return max(0, (delta - base) / scale)


class TestPolygons(unittest.TestCase):
    def test_exact_contrasts(self):
        rng = random.Random(741852)
        positive = 0
        for trial in range(500):
            with self.subTest(trial=trial):
                times = sorted(rng.sample(range(40), rng.randrange(3, 11)))
                rows = [
                    (
                        10**22 + Q(t, 7),
                        Q(rng.randrange(-25, 26), rng.randrange(1, 8)),
                        Q(rng.randrange(20), rng.randrange(1, 6)),
                        Q(rng.randrange(1, 16), rng.randrange(1, 8)),
                    )
                    for t in times
                ]
                triples = [
                    (c[2][0] - c[0][0], threshold(c)) for c in combinations(rows, 3)
                ]
                expected = max(limit for _, limit in triples)
                geom.minimum(rows, expected)
                self.assertTrue(geom.feasible(rows, expected + EPS))
                if expected > 0:
                    positive += 1
                    self.assertFalse(geom.feasible(rows, expected - EPS))
                    radius = expected / 2
                    span = min(dt for dt, limit in triples if limit > radius)
                    geom.check_shorter(rows, radius, span)
                    with self.assertRaisesRegex(
                        ValueError, "a shorter window separates"
                    ):
                        geom.check_shorter(rows, radius, span + EPS)
        self.assertTrue(0 < positive < 500)

    def test_mutated_evidence(self):
        src = Path(__file__).resolve().parent / "oscint-field" / "evidence"
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            for path in [
                *src.glob("*.csv"),
                src / "designs.json",
                src / "windows.json",
            ]:
                shutil.copyfile(path, folder / path.name)
            geom.audit(folder)
            for change, message in [
                ("over", "minimum is too high"),
                ("under", "minimum is infeasible"),
                ("flip", "classification"),
                ("span", "axes"),
                ("drop", "missing or extra campaign"),
                ("index", "out of bounds"),
            ]:
                with self.subTest(change=change):
                    entries = json.loads((src / "windows.json").read_bytes())
                    case = entries["optics-neighbors"]
                    first = case["observations"]["first"]
                    if change in ("over", "under"):
                        offset = EPS if change == "over" else -EPS
                        first["minimum_radius"] = str(
                            Q(first["minimum_radius"]) + offset
                        )
                    elif change == "flip":
                        first["compatible"] = not first["compatible"]
                    elif change == "span":
                        case["design"]["span"] = str(Q(case["design"]["span"]) - EPS)
                    elif change == "drop":
                        del entries["peg-rival"]
                    elif change == "index":
                        case["design"]["indices"][0] = -1
                    (folder / "windows.json").write_text(json.dumps(entries))
                    with self.assertRaisesRegex(ValueError, message):
                        geom.audit(folder)


if __name__ == "__main__":
    unittest.main(buffer=True)
