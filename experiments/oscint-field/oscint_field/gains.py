# SPDX-License-Identifier: Apache-2.0
"""Minimum-span discrimination with bounded, constant gains and affine drift."""

import argparse
import csv
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
import sys
from typing import NamedTuple

from . import design
from .inputs import check, number


class Row(NamedTuple):
    t: Q
    a: Q
    b: Q
    error: Q  # total post-gain allowance for this comparison


def project(rows, c):
    a = sum(w * r.a for w, r in zip(c, rows, strict=True))
    b = sum(w * r.b for w, r in zip(c, rows, strict=True))
    e = sum(abs(w) * r.error for w, r in zip(c, rows, strict=True))
    return a, b, e


def triple(rows):
    x, y, z = (r.t for r in rows)
    return z - y, x - z, y - x


def separating(pool, gain, measured):
    """Look for a strict dual witness among at most six settings."""

    check(type(gain) in (int, Q) and 0 <= gain < 1, "exact gain required")
    check(type(measured) is bool, "boolean measurement flag required")
    check(all(type(x) in (int, Q) for r in pool for x in r), "exact rows required")

    def contrasts(rows):
        if len(rows) == 3:
            yield triple(rows)
        else:
            # Alternating 3x3 minors annihilate 1, t and one gain column.
            minors = [project(r, triple(r)) for r in combinations(rows, 3)]
            for j in range(1 if measured else 2):
                yield tuple((-1) ** i * p[j] for i, p in enumerate(reversed(minors)))

    for size in (3, 4):
        for rows in combinations(sorted(pool), size):
            for c in contrasts(rows):
                a, b, e = project(rows, c)
                if abs(a - b) > e + gain * (abs(a) + (0 if measured else abs(b))):
                    return {"separation": [[str(r.t), str(w)] for w, r in zip(c, rows) if w]}
    raise ArithmeticError("no strict contrast recovered")


def test(rows, gain, *, measured=False):
    """Return one feasible line and gains, or a sparse separating contrast.

    When measured is true b contains data and its multiplier is exactly one.
    """
    gain = number(gain)
    check(type(measured) is bool, "boolean measurement flag required")
    check(all(type(x) in (int, Q) for r in rows for x in r), "exact rows required")
    rows = [Row(*map(Q, row)) for row in rows]
    check(all(r.error >= 0 for r in rows), "negative allowance")
    check(all(r.t < s.t for r, s in zip(rows, rows[1:])), "axis order")
    check(0 <= gain < 1 and len(rows) >= 3, "need 3+ rows and 0 <= gain < 1")
    low, high = 1 - gain, 1 + gain
    lo, hi = (low, high) if measured else (low / high, high / low)
    left = right = ()
    # z = u/v. At a fixed ratio, the smallest admissible gain pair
    # minimizes every absolute contrast simultaneously.
    for _ in range(96):
        z = min(hi, max(lo, Q(1)))
        v = Q(1) if measured else max(low, low / z)
        u = z * v
        fit = design.solve([(r.t, u * r.a - v * r.b, r.error, Q(1)) for r in rows])
        if "indices" not in fit:
            return {"overlap": {"u": str(u), "v": str(v), **fit["affine_at_threshold"]}}
        cut = tuple(rows[i] for i in fit["indices"])
        a, b, e = project(cut, triple(cut))
        # Enforce |z a - b| <= e/v as linear bounds p*z <= q.
        limits = [(Q(0), e)] if measured else [(Q(0), e / low), (e / low, Q(0))]
        before = lo, hi
        for m, k in limits:
            for sign in (-1, 1):
                p, q = sign * a - m, sign * b + k
                if p == 0 and q < 0:
                    return separating(cut, gain, measured)
                if p > 0 and q / p < hi:
                    hi, right = q / p, cut
                if p < 0 and q / p > lo:
                    lo, left = q / p, cut
        if lo > hi:
            return separating(set(left + right), gain, measured)
        check((lo, hi) != before, "gain interval did not shrink")
    raise ArithmeticError("gain cut budget")


def axes(witness):
    return {Q(t) for t, _ in witness}


def common(family):
    return set.intersection(*(axes(w) for w in family))


def cover(rows, gain, one_loss):
    """A cover of erasures, or one erasure with a primal overlap witness."""
    check(type(one_loss) is bool, "boolean loss flag required")
    result = test(rows, gain)
    if "overlap" in result:
        return result
    family = [result["separation"]]
    if one_loss:
        if len(rows) == 3:
            return {"too_few_after_loss": True}
        while shared := common(family):
            missing = min(shared)
            again = test([r for r in rows if r.t != missing], gain)
            if "overlap" in again:
                return {"missing": str(missing), **again}
            family.append(again["separation"])
        # Keep an inclusion-minimal family with empty intersection.
        for w in family.copy():
            rest = [item for item in family if item != w]
            if rest and not common(rest):
                family = rest
    dates = sorted(set.union(*(axes(w) for w in family)))
    return {"span": str(dates[-1] - dates[0]), "axis": list(map(str, dates)), "contrasts": family}


def schedule(rows, gain, one_loss):
    """Minimize the span scheduled before any loss. Ties are arbitrary."""
    check(type(one_loss) is bool, "boolean loss flag required")
    left = 0
    best = None
    for end in range(3 + int(one_loss), len(rows) + 1):
        while end - left >= 3 + int(one_loss):
            result = cover(rows[left:end], gain, one_loss)
            if "span" not in result:
                break
            if best is None or Q(result["span"]) < Q(best["span"]):
                best = result
            left += 1
    return best


def shorter_windows(rows, gain, one_loss, span):
    """Supply an overlap witness at each start for every strictly shorter choice."""
    end = 0
    for i, first in enumerate(rows):
        while end < len(rows) and rows[end].t - first.t < span:
            end += 1
        if end - i >= 3 + int(one_loss):
            result = cover(rows[i:end], gain, one_loss)
            check("overlap" in result, "shorter schedule exists")
            yield {"start": str(first.t), **result}


def observations(path, rows, gain):
    lookup = {r.t: r for r in rows}
    pairs = []
    with Path(path).open(newline="") as stream:
        data = csv.reader(stream, strict=True)
        check(next(data, None) == ["axis", "value"], "expected axis,value")
        for line in data:
            check(len(line) == 2, "observation width")
            t, value = map(number, line)
            check(t in lookup and (not pairs or t > pairs[-1][0].t), "ordered subset required")
            pairs.append((lookup[t], value))
    chosen = [r for r, _ in pairs]
    out = {"axis": [str(r.t) for r in chosen], "pair": test(chosen, gain)}
    for j, name in enumerate(("first", "second"), 1):
        out[name] = test([Row(r.t, r[j], y, Q(r.error) / 2) for r, y in pairs], gain, measured=True)
    return out


def plan(grid, radius, gain, *, one_loss=False, observed=None):
    """Read an OscInt Field prediction grid. Use exact strings or Fractions."""
    radius, gain = number(radius), number(gain)
    check(radius >= 0 and 0 <= gain < 1, "need radius >= 0 and 0 <= gain < 1")
    check(type(one_loss) is bool, "one_loss must be boolean")
    curves = {}
    design.read_grid(grid, curves)
    check(len(curves) <= 512, "at most 512 settings")
    rows = [Row(t, a, b, e + 2 * radius * s) for t, (a, b, e, s) in curves.items()]
    out = {"radius": str(radius), "gain": str(gain), "one_loss": one_loss}
    full = cover(rows, gain, one_loss)
    if "span" in full:
        best = schedule(rows, gain, one_loss)
        check(best is not None, "missing window")
        out["schedule"] = best
        out["shorter_windows"] = list(shorter_windows(rows, gain, one_loss, Q(best["span"])))
    else:
        out["no_schedule"] = full
    if observed is not None:
        out["observations"] = observations(observed, rows, gain)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("grid")
    parser.add_argument("--gain", required=True, help="fractional gain uncertainty in [0,1)")
    parser.add_argument("--radius", required=True, help="individual post-gain error multiplier")
    parser.add_argument("--one-loss", action="store_true", help="allow any one missing reading")
    parser.add_argument("--observations", help="ordered subset CSV with columns axis,value")
    a = parser.parse_args()
    try:
        out = plan(a.grid, a.radius, a.gain, one_loss=a.one_loss, observed=a.observations)
        print(json.dumps(out, indent=2))
        return 0 if "schedule" in out else 2
    except (ValueError, ArithmeticError, csv.Error, OSError) as exc:
        print("Invalid or inconclusive:", exc, file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
