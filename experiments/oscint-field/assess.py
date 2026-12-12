# SPDX-License-Identifier: Apache-2.0
"""Retrospective domain comparisons and independent classical controls."""

from pathlib import Path
from fractions import Fraction as Q
import csv
import sys
from itertools import product
import numpy as np
from scipy.optimize import least_squares
from scipy.signal import lombscargle
from flint import arb as R, ctx
from oscint_field.inputs import check, read, readjson, canonical
from oscint_field.fit import arrays, evaluate, metrics, suggest
from prepare import optical, speeds


def predictions(name, p, opts, out):
    test = np.array([r[3] == "test" for r in p.rows])
    y = arrays(p.rows, p.center)[1]
    with (out / (name + "-compare.csv")).open("w") as f:
        wr = csv.writer(f, lineterminator="\n")
        wr.writerow(["axis", "observed", *opts])
        for j in np.nonzero(test)[0]:
            wr.writerow([str(p.rows[j][0]), y[j], *(v[j] for v in opts.values())])
    return {k: metrics(y[test], v[test]) for k, v in opts.items()}


def one(name, p, trial, search, out):
    t, y, s = arrays(p.train, p.center)
    span = float(p.span)
    d = np.sum(((y - np.average(y, weights=1 / s**2)) / s) ** 2)
    if name in ("peg", "optics"):
        freq = [float(trial[0])] + [
            float(1 / Q(r["periods"][0])) for r in search.values() if isinstance(r, dict)
        ]
        power = lombscargle(
            t, y, 2 * np.pi * np.array(freq), weights=1 / s**2, floating_mean=True, normalize=True
        )
        for f, v in zip(freq, power):
            check(
                abs(v - (1 - evaluate(p, [f])[0]["weighted_sse"] / d)) < 1e-10, "Scipy Lomb-Scargle"
            )
    if name == "peg":
        ref = Q(1) / Q("4.230785")
        coarse = 1 / Q(search["coarse"]["periods"][0])
        opts = {
            k: evaluate(p, f)[1]
            for k, f in [("fit", trial), ("mean", ()), ("grid", [coarse]), ("literature", [ref])]
        }
        left, h = p.bands[0]
        u = np.linspace(float(left), float(h), 6001)
        v = lombscargle(t, y, 2 * np.pi * u, weights=1 / s**2, floating_mean=True, normalize=True)
        check(max(v) < 1 - evaluate(p, trial)[0]["weighted_sse"] / d + 1e-10, "third search")
        with (out / "scan.csv").open("w") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(["cycles_per_day", "explained_fraction"])
            w.writerows(zip(u, v))
        return {
            "test": predictions(name, p, opts, out),
            "train_span": span,
            "gap_to_test": float(p.rows[210][0] - p.rows[209][0]),
            "last_horizon": float(p.rows[-1][0] - p.rows[209][0]),
            "phase_slip_cycles_over_horizon": float(
                (trial[0] - ref) * (p.rows[-1][0] - p.rows[209][0])
            ),
        }
    if name == "tide":
        ref = speeds()["M2"]
        opts = {
            k: evaluate(p, p.fixed + f)[1]
            for k, f in [("fit", trial), ("no_M2", ()), ("locked", (ref,))]
        }
        opts["last_day"] = np.resize(y[-24:], len(p.rows))
        return {"test": predictions(name, p, opts, out), "M2_hours": float(1 / ref)}
    if name == "optics":
        raw, th = optical()
        table = np.array(raw, dtype=float)
        train = table[::2, 1:]
        actual = table[1::2, 1:]
        v = table[1::2, 0]
        theory = np.array(th, dtype=float)[4::8]
        check(np.max(abs(theory[:, 0] - v)) < 1e-13, "model grid")
        pred = np.column_stack([evaluate(p, trial, col)[1][1::2] for col in table[:, 1:].T])
        methods = {
            "fit": pred,
            "neighbors": (train[1:] + train[:-1]) / 2,
            "supplied": theory[:, 1:],
        }

        def choose(x):
            return min(range(len(v)), key=lambda j: (abs(x[j, 0] - x[j, 1]), sum(x[j, 2:])))

        def value(j):
            return dict(
                V=v[j],
                observed_difference=abs(actual[j, 0] - actual[j, 1]),
                other_three=float(sum(actual[j, 2:])),
                carrier=actual[j, 0],
                plus=actual[j, 1],
            )

        def summarize(x):
            j = choose(x)
            return dict(
                metrics(actual, x),
                min_prediction=float(x.min()),
                negative_cells=int((x < 0).sum()),
                picked=value(j),
                regret=abs(actual[j, 0] - actual[j, 1])
                - value(choose(actual))["observed_difference"],
            )

        with (out / "optics-compare.csv").open("w") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(["volts", "line", "observed", *methods])
            for i, a in enumerate(v):
                for j, label in enumerate(["carrier", "plus1", "minus1", "plus2", "minus2"]):
                    w.writerow([a, label, actual[i, j], *(z[i, j] for z in methods.values())])
        return {
            "test": {k: summarize(x) for k, x in methods.items()},
            "best_observed": value(choose(actual)),
            "half_period_V": float(1 / (2 * trial[0])),
        }
    # Fit the 9 original parameters on the original (uncentered) time axis.
    data = Path("data/raw/ENSO.dat").read_text().splitlines()
    ref = np.array([r.split()[2:5] for r in data[40:49]], dtype=float)
    t0 = t + float(p.center)
    x = 2 * np.pi * t0

    def err(b):
        return (
            b[0]
            + b[1] * np.cos(x / 12)
            + b[2] * np.sin(x / 12)
            + b[4] * np.cos(x / b[3])
            + b[5] * np.sin(x / b[3])
            + b[7] * np.cos(x / b[6])
            + b[8] * np.sin(x / b[6])
            - y
        )

    def local(z):
        sol = least_squares(err, z, jac="cs", xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=1000)
        return {
            "periods": sol.x[[3, 6]].tolist(),
            "rss": float(sol.fun @ sol.fun),
            "converged": bool(sol.success),
        }

    std = [local(start) for start in ref[:, :2].T]
    for v in std:
        check(abs(v["rss"] - 788.53978668) < 1e-6, "NIST fit")
    stress = []
    for q, r in product((35, 48, 70), (20, 25, 31)):
        z = ref[:, 0].copy()
        z[3], z[6] = q, r
        stress.append(dict(local(z), start=[q, r]))
    beta = evaluate(p, p.fixed + trial)[0]["coefficients"]
    orig = [beta[0]]
    for j, f in enumerate(p.fixed + trial):
        u = 2 * np.pi * float(f * p.center)
        a, b = beta[2 * j + 1 : 2 * j + 3]
        if j:
            orig.append(float(1 / f))
        orig.extend([a * np.cos(u) - b * np.sin(u), a * np.sin(u) + b * np.cos(u)])
    check(np.max(abs(np.array(orig) - ref[:, 2])) < 1e-8, "NIST reference values")
    return {
        "original_parameters": orig,
        "reference": ref[:, 2].tolist(),
        "starts": std,
        "stress": stress,
    }


def run(out):
    result = {}
    for name in ("peg", "tide", "optics", "enso"):
        p = read("examples/" + name + ".json", "examples/" + name + ".csv")
        root = readjson(Path("evidence") / name / "report.json")["root"]
        with ctx.workprec(196):
            trial = tuple(1 / Q(str(float(R(v).mid()))) for v in root["period"])
        controls = suggest(p)[1]
        q = one(name, p, trial, controls, out)
        result[name] = dict(q, periods=[float(1 / v) for v in trial], control=controls)
    (out / "assessment.json").write_bytes(canonical(result))
    return result


if __name__ == "__main__":
    for key, v in run(Path(sys.argv[1])).items():
        print(key, v.get("test", v.get("stress")))
