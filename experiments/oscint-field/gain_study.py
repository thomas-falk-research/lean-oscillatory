# SPDX-License-Identifier: Apache-2.0
"""Replay retrospective minimum spans and check the newly selected readings."""

import csv
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import tempfile

from check_gains import verify
from oscint_field import gains
from oscint_field.design import read_grid

ROOT = Path(__file__).resolve().parent / "evidence"


def baseline(curves, radius, g, mode):
    start, end = min(curves), max(curves)
    rows = []
    for t, (a, b, e, s) in curves.items():
        if mode == "shared":
            a, b = a * (1 - g), b * (1 - g)
        else:
            if mode == "chord":
                w = (t - start) / (end - start)
                a, b = [
                    v - (1 - w) * curves[start][j] - w * curves[end][j]
                    for j, v in enumerate((a, b))
                ]
            e += g * (abs(a) + abs(b))
        rows.append(gains.Row(t, a, b, e + 2 * radius * s))
    if "span" in gains.cover(rows, Q(0), False):
        return gains.schedule(rows, Q(0), False)["span"]
    return "-"


def selected(path, source, plan, radius, g, loss):
    axis = plan["schedule"]["axis"]
    with (ROOT / source).open() as stream:
        values = {Q(t): y for t, y, *_ in list(csv.reader(stream))[1:]}
    with tempfile.TemporaryDirectory() as work:
        observations = Path(work) / "observed.csv"
        observations.write_text("axis,value\n" + "".join(f"{t},{values[Q(t)]}\n" for t in axis))
        result = gains.plan(path, radius, g, one_loss=loss, observed=observations)
        verify(path, result, radius, g, loss, observations)
        if result["schedule"] != plan["schedule"]:
            raise ValueError("schedule changed with measurements")
        return [key for key in ("first", "second") if "overlap" in result["observations"][key]]


def triples(curves, radius, g):
    spans = []
    for (x, r), (y, s), (z, t) in combinations(curves.items(), 3):
        w = (y - x) / (z - x)
        a, b = (s[j] - (1 - w) * r[j] - w * t[j] for j in (0, 1))

        def error(row):
            return row[2] + 2 * radius * row[3]

        if abs(a - b) > g * (abs(a) + abs(b)) + error(s) + (1 - w) * error(r) + w * error(t):
            spans.append(z - x)
    return len(spans), min(spans, default="-")


def main():
    print("grid gain coherent one_loss shared raw_box chord_box")
    for name, r in (
        ("peg-rival", "20"),
        ("peg-literature", "2"),
        ("tide-no_M2", ".2"),
        ("tide-locked", ".2"),
        ("optics-neighbors", ".002"),
    ):
        path = ROOT / (name + ".csv")
        curves = {}
        read_grid(path, curves)
        radius = Q(r)
        for g in map(Q, ("0", ".01", ".05", ".1", ".25", ".4")):
            plans = []
            for loss in (False, True):
                plan = gains.plan(path, radius, g, one_loss=loss)
                verify(path, plan, radius, g, loss)
                plans.append(plan)
            print(
                name,
                g,
                *(p.get("schedule", {}).get("span", "-") for p in plans),
                *(baseline(curves, radius, g, k) for k in ("shared", "raw", "chord")),
                flush=True,
            )
            if name == "peg-rival" and g == Q(".1"):
                print(
                    "  one loss, all scheduled readings fit",
                    selected(path, "peg-compare.csv", plans[1], radius, g, True),
                )
            if name == "optics-neighbors" and g in (Q(".1"), Q(".25")):
                print("  qualifying triples and minimum span", *triples(curves, radius, g))
                print(
                    "  no loss, scheduled readings fit",
                    selected(path, "lines-observed.csv", plans[0], radius, g, False),
                )


if __name__ == "__main__":
    main()
