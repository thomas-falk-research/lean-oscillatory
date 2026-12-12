# SPDX-License-Identifier: Apache-2.0
"""Screen proposed five-line power fractions with independent hard error boxes."""

from fractions import Fraction as Q
import argparse
import csv
import json
from pathlib import Path
from .inputs import check, number


def classify(v, eta, power, gap, leak):
    check(len(v) == 5 and all(0 <= x <= 1 for x in v), "five normalized fractions required")
    check(all(0 <= a <= 1 for a in (eta, power, gap, leak)), "limits must be fractions")
    left = [max(Q(0), x - eta) for x in v]
    h = [min(Q(1), x + eta) for x in v]
    worst_gap = max(h[0] - left[1], h[1] - left[0])
    guaranteed = min(left[:2]) >= power and worst_gap <= gap and sum(h[2:]) <= leak
    possible = (
        min(h[:2]) >= power
        and max(max(left[0], power) - h[1], max(left[1], power) - h[0]) <= gap
        and sum(left[2:]) <= leak
    )
    return dict(
        status="inside" if guaranteed else "uncertain" if possible else "excluded",
        minimum_useful=str(min(left[:2])),
        maximum_imbalance=str(worst_gap),
        maximum_other_three=str(sum(h[2:])),
    )


def process(path, eta, power, gap, leak):
    out = []
    with Path(path).open() as f:
        rows = csv.reader(f)
        check(
            next(rows, None) == ["axis", "carrier", "plus1", "minus1", "plus2", "minus2"],
            "unexpected columns",
        )
        prev = None
        for row in rows:
            check(len(row) == 6 and len(out) < 20000, "row size")
            x, *z = map(number, row)
            check(prev is None or x > prev, "coordinate order")
            prev = x
            out.append(dict(axis=str(x), **classify(z, eta, power, gap, leak)))
    check(out, "empty")
    return {
        "inside": [r["axis"] for r in out if r["status"] == "inside"],
        "uncertain": [r["axis"] for r in out if r["status"] == "uncertain"],
        "settings": out,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv")
    for x in ("radius", "min-useful", "max-gap", "max-other"):
        parser.add_argument("--" + x, required=True, type=number)
    a = parser.parse_args()
    try:
        vals = process(a.csv, a.radius, a.min_useful, a.max_gap, a.max_other)
        print(json.dumps(vals, indent=2))
        return 0 if vals["inside"] else 2
    except (ValueError, ArithmeticError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    raise SystemExit(main())
