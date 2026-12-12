# SPDX-License-Identifier: Apache-2.0
"""Verify a gain plan against separately supplied inputs without the planner."""

import argparse
from copy import deepcopy
import csv
from fractions import Fraction as F
import json
from pathlib import Path
import sys


def require(ok, why):
    if not ok:
        raise ValueError(why)


def unique(pairs):
    require(len(pairs) == len(dict(pairs)), "duplicate key")
    return dict(pairs)


def rational(text):
    require(isinstance(text, str) and 0 < len(text) <= 4096, "number length")
    # Witnesses are integers or ratios. Bound exponents on decimal inputs.
    if "e" in text.lower():
        require(abs(int(text.lower().split("e", 1)[1])) <= 99, "exponent")
    return F(text)


def read(path, header):
    with Path(path).open(newline="") as stream:
        reader = csv.reader(stream, strict=True)
        require(next(reader, None) == header.split(), "header")
        result = {}
        for row in reader:
            require(len(result) < 512 and len(row) == len(header.split()), "grid size")
            t, *data = map(rational, row)
            require(not result or t > next(reversed(result)), "axis order")
            result[t] = data
    require(len(result) >= 3, "too few rows")
    return result


def exact_inputs(rows, gain, measured):
    require(type(gain) in (int, F) and 0 <= gain < 1, "exact gain required")
    require(type(measured) is bool, "boolean measurement flag required")
    require(
        all(type(t) in (int, F) and all(type(x) in (int, F) for x in r) for t, r in rows.items()),
        "exact data required",
    )


def line(rows, witness, gain, measured=False):
    exact_inputs(rows, gain, measured)
    require(set(witness) == {"u", "v", "origin", "intercept", "slope"}, "line fields")
    u, v, t0, p, m = (rational(witness[k]) for k in ("u", "v", "origin", "intercept", "slope"))
    require(abs(u - 1) <= gain and abs(v - 1) <= (0 if measured else gain), "gain bounds")
    for t, (a, b, e) in rows.items():
        require(abs(u * a - v * b - p - m * (t - t0)) <= e, "infeasible line")


def dual(rows, weights, gain, measured=False):
    exact_inputs(rows, gain, measured)
    require(isinstance(weights, list) and 3 <= len(weights) <= 4, "support size")
    require(all(isinstance(pair, list) and len(pair) == 2 for pair in weights), "contrast pairs")
    c = {rational(t): rational(w) for t, w in weights}
    require(len(c) == len(weights) and all(c.values()) and c.keys() <= rows.keys(), "support")
    require(sum(c.values()) == 0 and sum(t * w for t, w in c.items()) == 0, "drift")
    # Test the four vertices directly, with one consistent orientation.
    a, b = (sum(w * rows[t][j] for t, w in c.items()) for j in (0, 1))
    e = sum(abs(w) * rows[t][2] for t, w in c.items())
    bounds = (1 - gain, 1 + gain)
    values = [u * a - v * b for u in bounds for v in ((1,) if measured else bounds)]
    require(min(values) > e or max(values) < -e, "nonseparating contrast")
    return set(c)


def obstruction(rows, result, gain, loss):
    if "missing" in result:
        require(loss and set(result) == {"missing", "overlap"}, "unallowed erasure")
        rows = rows.copy()
        del rows[rational(result["missing"])]
    else:
        require(set(result) == {"overlap"}, "overlap fields")
    line(rows, result["overlap"], gain)


def verify(grid, result, radius, gain, loss=False, observed=None):
    require(type(radius) in (int, F) and type(gain) in (int, F), "exact budgets required")
    require(type(loss) is bool, "boolean loss flag required")
    radius, gain = F(radius), F(gain)
    result = deepcopy(result)
    raw = read(grid, "axis first second base scale")
    require(radius >= 0 and 0 <= gain < 1, "budgets")
    require(all(e >= 0 and s > 0 for a, b, e, s in raw.values()), "allowances")
    rows = {t: (a, b, e + 2 * radius * s) for t, (a, b, e, s) in raw.items()}
    require(
        result.pop("one_loss") is loss
        and rational(result.pop("radius")) == radius
        and rational(result.pop("gain")) == gain,
        "request mismatch",
    )
    if observed is not None:
        data = read(observed, "axis value")
        o = result.pop("observations")
        require(isinstance(o.get("axis"), list), "observation list")
        require(list(map(rational, o.pop("axis"))) == list(data), "observation coordinates")
        for j, key in enumerate(("first", "second", "pair")):
            sub = {
                t: rows[t] if j == 2 else (rows[t][j], y, rows[t][2] / 2)
                for t, (y,) in data.items()
            }
            finding = o.pop(key)
            if set(finding) == {"overlap"}:
                line(sub, finding["overlap"], gain, j != 2)
            else:
                require(set(finding) == {"separation"}, "observation decision")
                dual(sub, finding["separation"], gain, j != 2)
        require(not o, "unexpected observations")
    if set(result) == {"no_schedule"}:
        failed = result["no_schedule"]
        if set(failed) == {"too_few_after_loss"} and failed["too_few_after_loss"] is True:
            require(loss and len(rows) == 3, "false shortage")
        else:
            obstruction(rows, failed, gain, loss)
        return
    require(set(result) == {"schedule", "shorter_windows"}, "plan fields")
    plan = result["schedule"]
    require(set(plan) == {"axis", "span", "contrasts"}, "schedule fields")
    require(isinstance(plan["contrasts"], list) and isinstance(plan["axis"], list), "plan lists")
    family = [dual(rows, w, gain) for w in plan["contrasts"]]
    require(1 <= len(family) <= (5 if loss else 1), "support count")
    dates = sorted(set.union(*family))
    require(len(dates) <= 9, "too many scheduled settings")
    require(dates == list(map(rational, plan["axis"])), "scheduled dates")
    require(not loss or not set.intersection(*family), "uncovered erasure")
    span = dates[-1] - dates[0]
    require(rational(plan["span"]) == span, "wrong span")
    blocks = result["shorter_windows"]
    require(isinstance(blocks, list), "missing blocks")
    i = 0
    for t in rows:
        block = {x: r for x, r in rows.items() if t <= x < t + span}
        if len(block) >= 3 + loss:
            require(i < len(blocks) and rational(blocks[i].pop("start")) == t, "block start")
            obstruction(block, blocks[i], gain, loss)
            i += 1
    require(len(blocks) == i, "unexpected block")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("grid")
    parser.add_argument("report")
    parser.add_argument("--gain", required=True)
    parser.add_argument("--radius", required=True)
    parser.add_argument("--one-loss", action="store_true")
    parser.add_argument("--observations")
    args = parser.parse_args()
    try:
        path = Path(args.report)
        require(path.stat().st_size <= 16_000_000, "report size")
        result = json.loads(path.read_bytes(), object_pairs_hook=unique)
        verify(
            args.grid,
            result,
            rational(args.radius),
            rational(args.gain),
            args.one_loss,
            args.observations,
        )
    except (
        ValueError,
        TypeError,
        KeyError,
        AttributeError,
        IndexError,
        ArithmeticError,
        RecursionError,
        csv.Error,
        OSError,
    ) as exc:
        print("Rejected:", exc, file=sys.stderr)
        return 1
    print(
        "Verified against supplied inputs:",
        "no schedule" if "no_schedule" in result else "minimum span",
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
