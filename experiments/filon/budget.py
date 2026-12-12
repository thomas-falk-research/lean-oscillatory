# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Conditional absolute error bounds for uniform linear Filon meshes."""

from fractions import Fraction as Q
import json
import re
import sys

MONOTONE = Q(3819370331, 10**10)
AFFINE = Q(362306, 10**6)
LIMIT = 10**12
FIELDS = ("phase", "length", "omega", "floor", "curvature", "allowance", "tolerance", "panels")
USAGE = (
    "python3 -IBS budget.py phase=monotone length=6 omega=-1 floor=1 "
    "curvature=1 allowance=1/10 tolerance=2.4 panels=1"
)


def number(value):
    """Use bounded text at both interfaces. Never infer a bound from a float."""
    if type(value) is not str or len(value) > 40 or not re.fullmatch(
        r"-?[0-9]+(?:[.][0-9]+|/[0-9]+)?", value
    ):
        raise ValueError("use integer, decimal or fraction strings of at most 40 characters")
    try:
        return Q(value)
    except ZeroDivisionError:
        raise ValueError("zero denominator") from None


def envelopes(phase, h, k):
    """Upper bounds per unit curvature mass, for the validated arguments."""
    length = h * k
    area = h * h / 8
    # In the split bound the maximum moves to the endpoint for L <= 5/2.
    t = max(Q(2), length - Q(1, 2))
    bounds = {
        "area": area,
        "levels": area if length < 2 else (length - 1) / (2 * k**2),
        "monotone": MONOTONE * h / k,
        "variation": (length / 4 + 2) / k**2,
        "split": (t / 4 + 1 + 1 / t) / k**2,
    }
    if phase == "affine":
        bounds.update(affine=AFFINE * h / k, chord=Q(2) / k**2)
    return bounds


def plan(*, phase, length, omega, floor, curvature, allowance, tolerance, panels):
    """All arguments are strings. Read README.md for the functional assumptions."""
    if type(phase) is not str or phase not in ("monotone", "affine"):
        raise ValueError("phase must be monotone (derivative monotone) or affine")
    if type(panels) is not str or len(panels) > 13 or not re.fullmatch(r"[1-9][0-9]*", panels):
        raise ValueError("panels must be a positive integer in range")
    n = int(panels)
    if n > LIMIT:
        raise ValueError(f"panels exceeds {LIMIT}")
    d, w, v, c, e, tol = map(number, (length, omega, floor, curvature, allowance, tolerance))
    if d <= 0 or w == 0 or v <= 0:
        raise ValueError("length and speed floor must be positive, omega nonzero")
    if min(c, e, tol) < 0:
        raise ValueError("curvature, allowance and tolerance must be nonnegative")
    k = abs(w) * v

    def evaluate(count):
        values = envelopes(phase, d / count, k)
        bound = c * min(values.values())
        return {
            "panels": count,
            "per_mass": {key: str(x) for key, x in values.items()},
            "interpolation": str(bound),
            "total": str(e + bound),
            "status": "sufficient" if e + bound <= tol else "inconclusive",
        }

    def passes(count):
        return c * min(envelopes(phase, d / count, k).values()) <= tol - e

    result = {
        "inputs": dict(phase=phase, length=length, omega=omega, floor=floor,
                       curvature=curvature, allowance=allowance, tolerance=tolerance, panels=panels),
        "assumption": "exact weighted interpolant" if not e else "whole allowance valid at each count",
        "requested": evaluate(n),
        "least_sufficient": None,
        "limit": LIMIT,
    }
    if e > tol or (e == tol and c > 0):
        result["search"] = "no_count_by_bound"
    elif not passes(LIMIT):
        result["search"] = "beyond_limit"
    else:
        lo, hi = 0, LIMIT
        while hi - lo > 1:
            mid = (hi + lo) // 2
            if passes(mid):
                hi = mid
            else:
                lo = mid
        result["search"] = "found"
        result["least_sufficient"] = evaluate(hi)
    return result


def main(args):
    if args == ["--help"]:
        print(USAGE)
        print("Read README.md before use. The speed floor and the global derivative")
        print("condition must hold. The allowance must cover every mesh you use.")
        return 0
    try:
        params = {}
        for arg in args:
            key, sep, value = arg.partition("=")
            if not sep or key not in FIELDS or key in params:
                raise ValueError("unknown, duplicate or malformed argument")
            params[key] = value
        if params.keys() != set(FIELDS):
            raise ValueError("missing required inputs")
        result = plan(**params)
    except ValueError as exc:
        print(f"invalid input — {exc}\n{USAGE}", file=sys.stderr)
        return 2
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
