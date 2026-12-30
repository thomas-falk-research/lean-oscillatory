# SPDX-License-Identifier: Apache-2.0
"""Retrospective experimental designs. Response values enter after selection."""

import sys
import csv
from fractions import Fraction as Q
from pathlib import Path
from flint import arb as R, ctx
from scipy.optimize import linprog
import numpy as np
from oscint_field.design import read_grid, solve
from oscint_field.inputs import check, canonical
from oscint_field.proof import real


def table(name):
    with (Path("evidence") / (name + ".csv")).open() as f:
        return list(csv.DictReader(f))


def audit(grid, result):
    x, d, e, s = ([z[i] for z in grid] for i in range(4))
    q = Q(result["threshold"])
    a = result["affine_at_threshold"]
    # Re-evaluate the primal witness, then derive a dual vector from the output.
    for t, y, b, w in grid:
        check(
            abs(y - Q(a["intercept"]) - Q(a["slope"]) * (t - Q(a["origin"]))) <= b + 2 * q * w,
            "affine witness",
        )
    if q:
        c = [Q(0)] * len(x)
        for i, v in zip(result["indices"], result["contrast"]):
            c[i] = Q(v)
        check(sum(c) == sum(a * b for a, b in zip(c, x)) == 0, "drift cancellation")
        check(
            abs(sum(a * b for a, b in zip(c, d)))
            == sum(abs(a) * (b + 2 * q * w) for a, b, w in zip(c, e, s))
            > 0,
            "dual witness",
        )
    # Independent inequality LP, unknowns (offset,slope,radius).
    t = np.array([float((u - x[0]) / (x[-1] - x[0])) for u in x])
    mat = np.column_stack([np.ones(len(t)), t])
    delta, base, scale = [np.array(z, dtype=float) for z in (d, e, s)]
    cols = np.column_stack([np.vstack((mat, -mat)), np.tile(-2 * scale, 2)])
    lp = linprog(
        [0.0, 0.0, 1.0],
        cols,
        np.r_[base + delta, base - delta],
        bounds=[(None, None), (None, None), (0, None)],
        options={
            "threads": 1,
            "primal_feasibility_tolerance": 1e-10,
            "dual_feasibility_tolerance": 1e-10,
        },
    )
    check(lp.success and abs(lp.fun - float(q)) < 1e-8, "HiGHS LP")


def one(name, rows, out, base="0"):
    path = out / (name + ".csv")
    with path.open("w") as f:
        wr = csv.writer(f, lineterminator="\n")
        wr.writerow(["axis", "first", "second", "base", "scale"])
        wr.writerows([t, a, b, base, 1] for t, a, b, _ in rows)
    grid = read_grid(path)
    r = solve(grid)
    audit(grid, r)
    if name == "peg-rival":
        with (out / "measured.csv").open("w") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(["axis", "value"])
            w.writerows((rows[i][0], rows[i][3]) for i in r["indices"])
    # Minimum individual hard radius needed to include actual outcomes with arbitrary drift.
    for label, idx in (("first", 1), ("second", 2)):
        for mode, ids in (("selected", r["indices"]), ("all", range(len(grid)))):
            g = [(Q(rows[i][0]), Q(rows[i][idx]) - Q(rows[i][3]), Q(0), Q(1, 2)) for i in ids]
            k = solve(g)
            audit(g, k)
            r[label + "_" + mode + "_observed_min_bound"] = float(Q(k["threshold"]))
    print(
        name,
        r["threshold_approx"],
        [float(Q(a)) for a in r["axis"]],
        [v for k, v in r.items() if "observed" in k],
    )
    return r


def run(out):
    a, b = ([r for r in table(name + "/rows") if r["role"] == "test"] for name in ("peg", "rival"))
    check(len(a) == len(b) == 46, "size")
    with ctx.workprec(196):
        for i, j in zip(a, b):
            check(i["axis"] == j["axis"] and i["observed"] == j["observed"], "row mismatch")
            for v in (i, j):
                check(
                    abs(real(Q(v["model"])) - R(v["numeric_enclosure"])) < R("5e-12"),
                    "center error",
                )
    result = {
        "peg-rival": one(
            "peg-rival",
            [(i["axis"], i["model"], j["model"], i["observed"]) for i, j in zip(a, b)],
            out,
            "1e-11",
        )
    }
    for case, other in (
        ("tide", "locked"),
        ("tide", "no_M2"),
        ("optics", "neighbors"),
        ("peg", "literature"),
    ):
        v = table(case + "-compare")
        key = case + "-" + other
        result[key] = one(
            key,
            [
                (r.get("axis", r.get("volts")), r["fit"], r[other], r["observed"])
                for r in v
                if r.get("line", "carrier") == "carrier"
            ],
            out,
        )
    (out / "designs.json").write_bytes(canonical(result))


if __name__ == "__main__":
    run(Path(sys.argv[1]))
