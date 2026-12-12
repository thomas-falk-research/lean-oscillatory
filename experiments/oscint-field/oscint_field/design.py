# SPDX-License-Identifier: Apache-2.0
"""Exact discrimination on a finite grid allowing an unknown affine drift."""

import argparse
import csv
import json
import sys
from itertools import combinations
from pathlib import Path
from fractions import Fraction as Q
from .inputs import check, number


def read_grid(path, curves=None):
    with Path(path).open() as f:
        rows = csv.reader(f, strict=True)
        check(next(rows, None) == ["axis", "first", "second", "base", "scale"], "grid header")
        grid = []
        for row in rows:
            check(len(row) == 5 and len(grid) < 20000, "grid size")
            t, a, b, e, s = map(number, row)
            check(e >= 0 and s > 0, "combined base error >= 0, individual scale > 0")
            check(not grid or grid[-1][0] < t, "axis order")
            grid.append((t, a - b, e, s))
            if curves is not None:
                curves[t] = (a, b, e, s)
    check(len(grid) >= 3, "at least three settings required")
    return grid


def contrast(grid, ids):
    i, j, k = sorted(ids)
    x, y, z = [grid[row][0] for row in (i, j, k)]
    c = (z - y, x - z, y - x)
    # This contrast annihilates both constant and linear terms.
    d = sum(u * grid[row][1] for row, u in zip((i, j, k), c))
    base, scale = [sum(abs(u) * grid[row][m] for row, u in zip((i, j, k), c)) for m in (2, 3)]
    return (abs(d) - base) / (2 * scale), tuple(u / (z - x) for u in c)


def mimic(grid, ids, radius):
    # Eliminate the intercept by intersecting the pairwise slope intervals.
    data = [
        (grid[i][0] - grid[0][0], grid[i][1], grid[i][2] + 2 * radius * grid[i][3])
        for i in sorted(ids)
    ]
    lower, upper = zip(
        *(
            ((b - a - e - h) / (y - x), (b - a + e + h) / (y - x))
            for (x, a, e), (y, b, h) in combinations(data, 2)
        )
    )
    check(max(lower) <= min(upper), "infeasible slope")
    m = (max(lower) + min(upper)) / 2
    lo = max(d - e - m * t for t, d, e in data)
    hi = min(d + e - m * t for t, d, e in data)
    check(lo <= hi, "infeasible intercept")
    return (lo + hi) / 2, m


def solve(grid):
    # Constraint generation. The working optimum never decreases. A feasible
    # full-grid line at that lower bound certifies exact optimality.
    chosen = []
    add = [0, len(grid) // 2, len(grid) - 1]
    radius = Q(0)
    support = None
    t0 = grid[0][0]
    while add:
        j = add.pop()
        check(j not in chosen and len(chosen) < 96, "working set budget")
        for a, b in combinations(chosen, 2):
            r, _ = contrast(grid, (a, b, j))
            if r > radius:
                radius = r
                support = sorted((a, b, j))
        chosen.append(j)
        if add:
            continue
        intercept, slope = mimic(grid, chosen, radius)
        error, i = max(
            ((abs(d - intercept - slope * (t - t0)) - e) / s, i)
            for i, (t, d, e, s) in enumerate(grid)
        )
        if error > 2 * radius:
            add.append(i)
    out = {
        "status": "separable_below_threshold" if radius else "overlap_at_zero",
        "rows": len(grid),
        "working_rows": len(chosen),
        "threshold": str(radius),
        "threshold_approx": float(radius),
        "affine_at_threshold": {
            "origin": str(t0),
            "intercept": str(intercept),
            "slope": str(slope),
        },
    }
    if support:
        r, c = contrast(grid, support)
        check(r == radius, "contrast")
        out.update(
            indices=support, axis=[str(grid[i][0]) for i in support], contrast=list(map(str, c))
        )
    return out


def compare(curves, observations, requested):
    measured = []
    with Path(observations).open() as f:
        rows = csv.reader(f, strict=True)
        check(next(rows, None) == ["axis", "value"], "expected axis,value")
        for r in rows:
            check(len(r) == 2, "observation width")
            t, v = map(number, r)
            check(
                t in curves and (not measured or measured[-1][0] < t),
                "ordered subset of grid required",
            )
            measured.append((t, v))
    check(len(measured) >= 3, "at least three observations required")
    sub = [(t, curves[t][0] - curves[t][1], *curves[t][2:]) for t, _ in measured]
    out = {"count": len(measured), "subset_threshold": solve(sub)["threshold"]}
    for m, key in enumerate(("first", "second")):
        fit = solve(
            [(t, curves[t][m] - v, curves[t][2] / 2, curves[t][3] / 2) for t, v in measured]
        )
        v = Q(fit["threshold"])
        out[key] = {
            "minimum_radius": str(v),
            "approx": float(v),
            "drift": fit["affine_at_threshold"],
        }
        if requested is not None:
            out[key]["compatible"] = v <= requested
    return out


def shortest(grid, radius):
    """Minimum coordinate span at a specified individual error budget."""
    check(0 <= radius and 3 <= len(grid) <= 512, "shortest needs nonnegative radius, 3 to 512 rows")
    left = 0
    best = None
    calls = 0
    for right in range(2, len(grid)):
        while right - left >= 2:
            cert = solve(grid[left : right + 1])
            calls += 1
            r = Q(cert["threshold"])
            if r <= radius:
                break
            ids = [j + left for j in cert["indices"]]
            span = grid[ids[-1]][0] - grid[ids[0]][0]
            key = (span, -r, ids)
            if best is None or key < best[0]:
                best = (key, cert)
            left += 1
    if best is None:
        return {"status": "no_disjoint_window", "solves": calls}
    (span, negative, ids), cert = best
    return {
        "status": "disjoint",
        "solves": calls,
        "span": str(span),
        "span_approx": float(span),
        "axis": cert["axis"],
        "indices": ids,
        "threshold": str(-negative),
        "contrast": cert["contrast"],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("grid", help="CSV with axis,first,second,base,scale")
    parser.add_argument("--radius", type=number, help="individual hard bound multiplier")
    parser.add_argument("--observations", help="ordered subset CSV axis,value, equal split of base")
    parser.add_argument(
        "--shortest",
        action="store_true",
        help="also minimize coordinate span at --radius (up to 512 rows)",
    )
    a = parser.parse_args()
    try:
        curves = {}
        grid = read_grid(a.grid, curves)
        r = solve(grid)
        if a.radius is not None:
            check(a.radius >= 0, "radius")
            r["at_requested_radius"] = (
                "disjoint" if a.radius < Q(r["threshold"]) else "overlap_possible"
            )
        if a.shortest:
            check(a.radius is not None, "shortest requires --radius")
            r["shortest"] = shortest(grid, a.radius)
        if a.observations:
            r["observations"] = compare(curves, a.observations, a.radius)
        print(json.dumps(r, indent=2))
        return (
            0
            if r["status"] == "separable_below_threshold"
            and r.get("at_requested_radius") != "overlap_possible"
            else 2
        )
    except (ValueError, ArithmeticError, OSError, csv.Error) as e:
        print("Invalid grid or inconclusive:", e, file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
