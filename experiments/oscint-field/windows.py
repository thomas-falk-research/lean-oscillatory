# SPDX-License-Identifier: Apache-2.0
"""Check campaign length independently against all triples of each grid."""

from pathlib import Path
from math import lcm, comb
from fractions import Fraction as Q
import csv
import sys
from oscint_field.design import shortest, read_grid, compare, solve
from oscint_field.inputs import check, canonical
from plans import audit


def exhaustive(grid, limit):
    check(all(s == 1 for t, d, b, s in grid), "unit scales for this audit")
    # Common integer lattices eliminate floating-point tie handling.
    unit = lcm(*(x.denominator for x, *_ in grid))
    scale = lcm(limit.denominator, *(v.denominator for row in grid for v in row[1:3]))
    xs = [int(x * unit) for x, *_ in grid]
    ys = [int(d * scale) for _, d, *_ in grid]
    widths = [int(scale * (b + 2 * limit)) for _, _, b, _ in grid]
    best = None
    count = 0
    for i, x in enumerate(xs):
        for k in range(i + 2, len(xs)):
            length = xs[k] - x
            for j in range(i + 1, k):
                count += 1
                u = xs[j] - x
                v = length - u
                if (
                    abs(v * ys[i] + u * ys[k] - length * ys[j])
                    > v * widths[i] + u * widths[k] + length * widths[j]
                ):
                    if best is None or length < best:
                        best = length
    check(count == comb(len(xs), 3) and best is not None, "enumeration")
    return Q(best, unit), count


def run(folder):
    results = {}
    for case, radius in [
        ("peg-rival", "20"),
        ("peg-literature", "2"),
        ("tide-no_M2", ".2"),
        ("optics-neighbors", ".002"),
    ]:
        curves = {}
        grid = read_grid(folder / (case + ".csv"), curves)
        r = Q(radius)
        plan = shortest(grid, r)
        observed_span, count = exhaustive(grid, r)
        check(
            Q(plan["span"]) == observed_span and Q(plan["threshold"]) > r,
            "shortest-window discrepancy",
        )
        # Only now read observed values. Rules and grid are retrospective.
        name = "peg" if case.startswith("peg") else case.split("-")[0]
        with (folder / (name + "-compare.csv")).open() as f:
            obs = {
                Q(v.get("axis", v.get("volts"))): v["observed"]
                for v in csv.DictReader(f)
                if v.get("line", "carrier") == "carrier"
            }
        target = folder / (case + "-short.csv")
        with target.open("w") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(["axis", "value"])
            w.writerows((v, obs[Q(v)]) for v in plan["axis"])
        actual = compare(curves, target, r)
        check(actual["subset_threshold"] == plan["threshold"], "short design")
        for idx, key in enumerate(("first", "second")):
            sub = [
                (t, curves[t][idx] - Q(obs[t]), curves[t][2] / 2, curves[t][3] / 2)
                for t in map(Q, plan["axis"])
            ]
            audit(sub, solve(sub))
        results[case] = {
            "radius": str(r),
            "design": plan,
            "observations": actual,
            "triples_checked": count,
        }
        print(
            case,
            plan["span_approx"],
            float(Q(plan["threshold"])),
            count,
            actual["first"]["approx"],
            actual["second"]["approx"],
        )
    (folder / "windows.json").write_bytes(canonical(results))


if __name__ == "__main__":
    run(Path(sys.argv[1]))
