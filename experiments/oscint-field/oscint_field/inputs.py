# SPDX-License-Identifier: Apache-2.0
"""Exact inputs with explicit units and independent training selection."""

from dataclasses import dataclass
from fractions import Fraction as Q
import csv
import io
import hashlib
import json
from pathlib import Path
import re


def check(ok, why):
    if not ok:
        raise ValueError(why)


def number(s):
    check(type(s) in (str, int, Q), "expected a decimal or fraction, no binary floats")
    if type(s) is str:
        check(
            len(s) <= 80
            and re.fullmatch(
                r"[+-]?(?:[0-9]+/[0-9]+|(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]{1,2})?)",
                s,
            ),
            "invalid number",
        )
    try:
        v = Q(s)
    except ZeroDivisionError as e:
        raise ValueError("zero denominator") from e
    check(abs(v) <= 10**20 and v.denominator <= 10**50, "number outside supported range")
    return v


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(o):
    return (json.dumps(o, sort_keys=True, allow_nan=False, indent=2) + "\n").encode()


def readjson(p):
    def pairs(xs):
        check(len(xs) == len(dict(xs)), "duplicate key")
        return dict(xs)

    raw = Path(p).read_bytes()
    check(len(raw) < 8_000_000, "oversized JSON")
    return json.loads(raw, object_pairs_hook=pairs)


@dataclass(frozen=True)
class Problem:
    units: tuple
    bands: tuple
    fixed: tuple
    rows: tuple
    gap: Q

    @property
    def train(self):
        return tuple(v[:3] for v in self.rows if v[3] == "train")

    @property
    def span(self):
        return self.train[-1][0] - self.train[0][0]

    @property
    def center(self):
        return (self.train[0][0] + self.train[-1][0]) / 2

    @property
    def identifier(self):
        return digest(
            canonical(
                [
                    list(self.units),
                    [[str(a), str(b)] for a, b in self.bands],
                    list(map(str, self.fixed)),
                    str(self.gap),
                    [list(map(str, r)) for r in self.train],
                ]
            )
        )


def problem(cfg, rows):
    check(
        type(cfg) is dict
        and set(cfg) == {"axis_unit", "value_unit", "period_bands", "fixed_periods", "gap"},
        "configuration keys",
    )
    units = cfg["axis_unit"], cfg["value_unit"]
    check(
        all(
            type(u) is str and re.fullmatch(r"[A-Za-z0-9/_. %()-]{1,40}", u) and u.strip()
            for u in units
        ),
        "units",
    )
    check(
        type(cfg["period_bands"]) is list and type(cfg["fixed_periods"]) is list,
        "expected lists of periods",
    )
    check(
        all(type(z) is list and len(z) == 2 for z in cfg["period_bands"]), "two endpoints per band"
    )
    periods = [tuple(map(number, z)) for z in cfg["period_bands"]]
    check(
        1 <= len(periods) <= 2 and all(0 < a < b for a, b in periods),
        "one or two increasing period bands",
    )
    bands = tuple((1 / b, 1 / a) for a, b in periods)
    fixed = tuple(map(number, cfg["fixed_periods"]))
    check(
        len(fixed) <= 5 and all(x > 0 for x in fixed) and len(set(fixed)) == len(fixed),
        "fixed periods",
    )
    fixed = tuple(1 / t for t in fixed)
    if len(bands) == 2:
        (a, b), (c, d) = bands
        check(b < c or d < a, "bands may not touch")
    check(all(not a <= q <= b for q in fixed for a, b in bands), "fixed frequency in search")
    gap = number(cfg["gap"])
    check(Q("1e-14") <= gap <= Q("1e-2"), "normalized gap outside [1e-14,1e-2]")
    values = []
    for row in rows:
        check(len(row) == 4, "row width")
        t, y, s = map(number, row[:3])
        check(s > 0 and row[3] in ("train", "test"), "positive sigma and train or test")
        check(not values or values[-1][0] < t, "axis must be strictly increasing")
        values.append((t, y, s, row[3]))
    pr = Problem(units, bands, fixed, tuple(values), gap)
    train = pr.train
    check(len(values) <= 20000 and len(train) >= 2 + 2 * (len(bands) + len(fixed)), "row count")
    check(len(set(y for _, y, _ in train)) > 1, "constant training signal")
    check(all((b - a) * pr.span <= 2000 for a, b in bands), "band too wide")
    return pr


def read(config, file):
    raw = Path(file).read_bytes()
    check(len(raw) < 4_000_000, "oversized CSV")
    rows = csv.reader(io.StringIO(raw.decode("utf8")), strict=True)
    check(next(rows, None) == ["axis", "value", "sigma", "role"], "CSV header")
    return problem(readjson(config), rows)
