# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Recheck archived design thresholds by clipping rational polygons.

Standalone, standard library only. No imports from the planner or fit code.
"""

from bisect import bisect_left
import csv
from fractions import Fraction as Q
import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def clip(vertices, a, b, limit):
    """Intersect a convex polygon (possibly a segment or point) with ax+by <= limit."""
    out = []
    for (x, y), (u, v) in zip(vertices, vertices[1:] + vertices[:1]):
        left, right = a * x + b * y - limit, a * u + b * v - limit
        if left <= 0:
            out.append((x, y))
        if left * right < 0:
            t = Q(left, left - right)
            out.append((x + t * (u - x), y + t * (v - y)))
    return out


def feasible(rows, radius):
    """Each row (t, d, e, s) requires |line(t) - d| <= e + radius*s."""
    strips = [(t, d - e - radius * s, d + e + radius * s) for t, d, e, s in rows]
    # Parameterize the unknown line by its heights at both ends of this window.
    t0, lo, hi = strips[0]
    tn, bottom, top = strips[-1]
    poly = [(lo, bottom), (hi, bottom), (hi, top), (lo, top)]
    for t, low, high in strips[1:-1]:
        a, b = tn - t, t - t0
        poly = clip(poly, a, b, high * (tn - t0))
        poly = clip(poly, -a, -b, -low * (tn - t0))
        if not poly:
            return []
    # Check a concrete common drift in the original coordinates.
    x, y = poly[0]
    slope = Q(y - x, tn - t0)
    for t, d, e, s in rows:
        require(abs(x + slope * (t - t0) - d) <= e + radius * s, "bad line")
    return poly


def minimum(rows, radius):
    """At a positive minimum the feasible polygon is nonempty with zero area."""
    require(radius >= 0, "negative radius")
    poly = feasible(rows, radius)
    require(poly, "claimed minimum is infeasible")
    if radius:
        # A smaller feasible radius would leave strict slack in every strip,
        # hence an open neighborhood at this radius. All scales are positive.
        area2 = sum(x * v - y * u for (x, y), (u, v) in zip(poly, poly[1:] + poly[:1]))
        require(area2 == 0, "claimed minimum is too high")


def check_shorter(rows, radius, span):
    times = [r[0] for r in rows]
    for i, t in enumerate(times):
        end = bisect_left(times, t + span)
        # Any shorter subset starting here lies inside this entire block.
        if end - i >= 2:
            require(feasible(rows[i:end], radius), "a shorter window separates")
        # A singleton admits a constant line.


def triple(rows, indices):
    require(len(indices) == 3 and all(type(i) is int for i in indices), "indices")
    i, j, k = indices
    require(0 <= i < j < k < len(rows), "triple out of order or out of bounds")
    return [rows[i], rows[j], rows[k]]


def table(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream))


def controls():
    # At times 0,1,2 the endpoint values allow [-r, r] and the middle
    # value requires [2-r, 2+r]. The only possible line at r=1 is constant.
    rows = [(10**20 + t, d, 0, 1) for t, d in enumerate([0, 2, 0])]
    eps = Q(1, 10**30)
    minimum(rows, Q(1))
    require(not feasible(rows, 1 - eps), "missed strict separation")
    check_shorter(rows, 1 - eps, 2)
    for fn, args, expected in [
        (minimum, (rows, 1 - eps), "claimed minimum is infeasible"),
        (minimum, (rows, 1 + eps), "claimed minimum is too high"),
        (check_shorter, (rows, 1 - eps, 2 + eps), "a shorter window separates"),
    ]:
        try:
            fn(*args)
        except ValueError as exc:
            if str(exc) != expected:
                raise
        else:
            raise RuntimeError(f"failed to reject control for {expected}")


def audit(folder):
    designs = json.loads((folder / "designs.json").read_text())
    windows = json.loads((folder / "windows.json").read_text())
    # Native data units, including proportions for optics and metres for tides.
    limits = {
        "peg-rival": Q(20),
        "peg-literature": Q(2),
        "optics-neighbors": Q(1, 500),
        "tide-no_M2": Q(1, 5),
    }
    require(windows.keys() == limits.keys(), "missing or extra campaign")
    require(
        designs.keys() == limits.keys() | {"tide-locked"}, "missing or extra design"
    )
    for name, full in designs.items():
        grid = table(folder / f"{name}.csv")
        rows = [
            (
                Q(r["axis"]),
                Q(r["first"]) - Q(r["second"]),
                Q(r["base"]),
                2 * Q(r["scale"]),
            )
            for r in grid
        ]
        times = [r[0] for r in rows]
        require(len(rows) == full["rows"] and times == sorted(set(times)), "grid")
        require(all(e >= 0 and s > 0 for _, _, e, s in rows), "invalid tolerances")
        minimum(rows, Q(full["threshold"]))
        minimum(triple(rows, full["indices"]), Q(full["threshold"]))
        if name not in windows:
            print(name, "full grid and strongest triple checked")
            continue

        report = windows[name]
        r = limits[name]
        plan = report["design"]
        require(Q(report["radius"]) == r and plan["status"] == "disjoint", "plan")
        chosen = triple(rows, plan["indices"])
        axes = [row[0] for row in chosen]
        span = axes[-1] - axes[0]
        require(list(map(Q, plan["axis"])) == axes and Q(plan["span"]) == span, "axes")
        require(
            report["observations"]["count"] == 3
            and Q(report["observations"]["subset_threshold"]) == Q(plan["threshold"]),
            "inconsistent observation report",
        )
        minimum(chosen, Q(plan["threshold"]))
        require(not feasible(chosen, r), "chosen settings cannot separate")
        check_shorter(rows, r, span)

        # Recover observations independently from the full comparison table.
        domain = name.split("-")[0]
        data = [
            v
            for v in table(folder / f"{domain}-compare.csv")
            if v.get("line", "carrier") == "carrier"
        ]
        observations = {
            Q(v.get("axis", v.get("volts"))): Q(v["observed"]) for v in data
        }
        require(
            len(data) == len(observations) and sorted(observations) == times,
            "measurement grid mismatch",
        )
        subset = table(folder / f"{name}-short.csv")
        require(
            [(Q(v["axis"]), Q(v["value"])) for v in subset]
            == [(t, observations[t]) for t in axes],
            "observations",
        )
        for key in ("first", "second"):
            result = report["observations"][key]
            residuals = [
                (t, Q(grid[i][key]) - observations[t], e / 2, s / 2)
                for i, (t, _, e, s) in zip(plan["indices"], chosen)
            ]
            minimum(residuals, Q(result["minimum_radius"]))
            require(
                bool(feasible(residuals, r)) is result["compatible"], "classification"
            )
        print(name, "checked thresholds, minimum span and compatibility of both models")


if __name__ == "__main__":
    controls()
    audit(Path(__file__).resolve().parent / "oscint-field" / "evidence")
