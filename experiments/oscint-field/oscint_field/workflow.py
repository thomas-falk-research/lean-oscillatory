# SPDX-License-Identifier: Apache-2.0
"""Replay is bound to the exact input rows and both optimization paths."""

import csv
import io
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
from flint import arb as R, ctx
from .inputs import check, canonical, digest, readjson, number
from .proof import cover, real
from .refine import isolate
from .fit import suggest, evaluate
from .sensitivity import radius


def overlap(a, b):
    if a["status"] != "isolated" or b["status"] != "isolated":
        return False
    with ctx.workprec(196):
        for key in ("period", "coefficients", "weighted_sse"):
            x, y = a[key], b[key]
            if key == "weighted_sse":
                x, y = [x], [y]
            check(
                len(x) == len(y) and all(R(v).overlaps(R(w)) for v, w in zip(x, y)),
                "root disagreement",
            )
    return True


def analyze(p, trial=None, guard=None, budget=60000, competitors=None):
    if trial is None:
        trial = suggest(p)[0]
    primary = cover(p, trial, "spectral", budget)
    other = cover(p, trial, "direct", budget)
    result = {
        "format": "oscint-field-report/1",
        "training_sha256": p.identifier,
        "data_sha256": digest(canonical([list(map(str, row)) for row in p.rows])),
        "basis_center": str(p.center),
        "fixed_periods": list(map(str, (1 / x for x in p.fixed))),
        "units": list(p.units),
        "trial": list(map(str, trial)),
        "budget": budget,
        "primary": primary,
        "repeat": other,
        "status": "unresolved",
    }
    if primary["status"] != "bounded" or other["status"] != "bounded":
        return result
    check(primary["normalized_sse"] == other["normalized_sse"], "objective disagreement")
    result["status"] = "bounded"
    a = isolate(p, primary)
    b = isolate(p, other)
    result.update(root=a, alternate=b)
    if overlap(a, b):
        result["status"] = "isolated"
    if guard is not None:
        result["guard"] = str(number(guard))
        result["sensitivity"] = radius(p, primary, number(guard), competitors, budget)
    return result


def model(p, r, xs):
    """Enclose model values at exact points. Does not enclose new observations."""
    check(r["status"] == "isolated", "prediction needs isolated solution")
    with ctx.workprec(196):
        f = [real(q) for q in p.fixed] + [1 / R(q) for q in r["root"]["period"]]
        b = list(map(R, r["root"]["coefficients"]))
        out = []
        for x in xs:
            t = 2 * real(x - p.center)
            v = b[0]
            for j, u in enumerate(f):
                s, c = (u * t).sin_cos_pi()
                v += b[2 * j + 1] * c + b[2 * j + 2] * s
            check(
                v.is_finite() and v.rad() < R("1e-10") * (1 + abs(v)),
                "prediction precision insufficient",
            )
            out.append((float(v.mid()), v.str(16)))
        return out


def prediction_csv(p, r):
    values = model(p, r, [row[0] for row in p.rows])
    b = io.StringIO()
    w = csv.writer(b, lineterminator="\n")
    w.writerow(
        ["axis", "role", "observed", "sigma", "model", "observed_minus_model", "numeric_enclosure"]
    )
    for (x, y, s, role), (est, ball) in zip(p.rows, values):
        w.writerow(
            [
                str(x),
                role,
                str(y),
                str(s),
                format(est, ".15g"),
                format(float(y) - est, ".15g"),
                ball,
            ]
        )
    return b.getvalue().encode()


def score(p, r):
    if r["status"] != "isolated":
        return None
    vals = np.array([v[0] for v in model(p, r, [t for t, *_ in p.rows])])
    with ctx.workprec(196):
        f = p.fixed + tuple(1 / Q(str(float(R(t).mid()))) for t in r["root"]["period"])
    result, y = evaluate(p, f)
    check(np.allclose(y, vals, atol=2e-8, rtol=2e-8), "fit cross-check")
    return result


def write(p, folder, guard=None, budget=60000):
    folder = Path(folder)
    check(not folder.exists(), "choose a new output directory")
    r = analyze(p, guard=guard, budget=budget)
    if r["status"] == "isolated":
        csvdata = prediction_csv(p, r)
        r["rows_sha256"] = digest(csvdata)
        metrics = score(p, r)
    folder.mkdir(parents=True)
    (folder / "report.json").write_bytes(canonical(r))
    if r["status"] == "isolated":
        (folder / "rows.csv").write_bytes(csvdata)
        (folder / "metrics.json").write_bytes(canonical(metrics))
    return r


def verify(p, folder):
    folder = Path(folder)
    r = readjson(folder / "report.json")
    check(
        r["training_sha256"] == p.identifier and r["status"] in ("bounded", "isolated"),
        "wrong data or unresolved",
    )
    anchors = [d["witness"] for d in r.get("sensitivity", {}).get("outside", [])] or None
    ref = analyze(p, tuple(number(u) for u in r["trial"]), r.get("guard"), r["budget"], anchors)
    if ref["status"] == "isolated":
        ref["rows_sha256"] = digest(prediction_csv(p, ref))
        check(
            digest((folder / "rows.csv").read_bytes()) == ref["rows_sha256"], "model CSV mismatch"
        )
        saved = readjson(folder / "metrics.json")

        def compare(x, y):
            if type(x) is dict:
                check(type(y) is dict and x.keys() == y.keys(), "metrics fields")
                for key in x:
                    compare(x[key], y[key])
            elif type(x) is list:
                check(type(y) is list and len(x) == len(y), "metrics array")
                for a, b in zip(x, y):
                    compare(a, b)
            elif type(x) is int:
                check(type(y) is int and x == y, "metrics count")
            else:
                check(
                    type(y) in (float, int) and abs(x - y) <= 1e-9 * (1 + abs(x)),
                    "metrics discrepancy",
                )

        compare(score(p, ref), saved)
    check(canonical(r) == canonical(ref), "report replay mismatch")
    return ref


def read_axes(axis):
    with Path(axis).open() as f:
        rows = csv.reader(f, strict=True)
        check(next(rows, None) == ["axis"], "expected axis column")
        xs = []
        for v in rows:
            check(len(v) == 1 and len(xs) < 20000, "expected one column and at most 20,000 rows")
            xs.append(number(v[0]))
    check(xs, "no evaluation points")
    return xs


def forecast(p, folder, axis):
    xs = read_axes(axis)
    r = verify(p, folder)
    return [(str(t), format(x, ".15g"), s) for t, (x, s) in zip(xs, model(p, r, xs))]


def design_grid(first, first_folder, second, second_folder, axis, roundoff):
    """Compare two replayed models at new settings without reading future responses."""
    check(first.units == second.units, "models must have the same axis and response units")
    budget = number(roundoff)
    check(budget > 0, "positive per-model rounding budget required")
    base = str(2 * budget)
    number(base)  # Ensure the downstream CSV reader can represent the combined budget.
    xs = read_axes(axis)
    check(
        len(xs) >= 3 and all(a < b for a, b in zip(xs, xs[1:])),
        "need three or more ordered settings",
    )
    curves = []
    for problem, folder in ((first, first_folder), (second, second_folder)):
        report = verify(problem, folder)
        values = model(problem, report, xs)
        centers = []
        with ctx.workprec(196):
            for t, (mid, ball) in zip(xs, values):
                center = format(mid, ".15g")
                check(
                    abs(real(number(center)) - R(ball)) <= real(budget),
                    f"rounding budget insufficient at {t}",
                )
                centers.append(center)
        curves.append(centers)
    return [(str(t), a, b, base, "1") for t, a, b in zip(xs, *curves)]
