# SPDX-License-Identifier: Apache-2.0
"""Alternate accounting and numerical cross-checks. Does not import prediction code."""

from fractions import Fraction as Q
import csv
import json
import math
from datetime import datetime, timedelta
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
import numpy as np
from scipy.linalg import lstsq
from flint import arb as R, ctx


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def close(a, b, tol=2e-8):
    check(
        np.all(np.isfinite(a)) and np.allclose(a, b, rtol=0, atol=tol),
        ("difference", np.max(abs(np.array(a) - b))),
    )


def table(p):
    with open(p) as f:
        return list(csv.DictReader(f, skipinitialspace=True))


def read(p):
    return json.loads(Path(p).read_text())


def col(rows, key):
    return np.array([float(Q(v[key])) for v in rows])


def fit(t, y, w, fs, axis, penalty=None):
    # Pivoted QR, sine before cosine, relative to a different phase origin.
    def a(x):
        cols = [np.ones(len(x))]
        for f in fs:
            phase = (x - t[0]) * (2 * math.pi * f)
            cols.extend((np.sin(phase), np.cos(phase)))
        return np.array(cols).T

    X = a(t) * w[:, None]
    rhs = w * y
    if penalty is not None:
        X = np.concatenate((X, np.diag(np.r_[0, np.repeat(penalty, 2)])))
        rhs = np.append(rhs, np.zeros(X.shape[1]))
    beta, _, rank, _ = lstsq(X, rhs, lapack_driver="gelsy")
    check(rank == X.shape[1], "rank")
    return a(axis) @ beta


def scores(observed, pred, stats):
    d = [x - y for x, y in zip(pred, observed)]
    n = len(d)
    close(
        [
            math.sqrt(math.fsum(x * x for x in d) / n),
            math.fsum(map(abs, d)) / n,
            max(map(abs, d)),
            math.fsum(d) / n,
        ],
        [stats[k] for k in ("rmse", "mae", "worst", "bias")],
    )


def station():
    res = read("evidence/stations.json")
    begin = datetime(2025, 7, 13)
    for st, row in res.items():
        path = "data/stations/" + st
        gauge = table(path + ".csv")
        ext = table(path + "-noaa.csv")
        stored = table("evidence/" + st + ".csv")
        freq = read(path + ".json")["HarmonicConstituents"]
        obs = col(gauge, "Water Level")
        ref = col(ext, "Prediction")
        ok = np.array([v["I"] == "0" and v["L "] == "0" for v in gauge])
        for i, v in enumerate(gauge):
            check(
                v["Date Time"]
                == ext[i]["Date Time"]
                == (begin + timedelta(hours=i)).strftime("%Y-%m-%d %H:%M"),
                "clock",
            )
        check(len(stored) == 672 and row["days"] == 28, "days retained")
        close(obs[-672:], col(stored, "height"))
        preds = {k: [] for k in row["methods"]}
        for day in range(28):
            i = (60 + day) * 24
            tt = np.arange(i - 1440, i)
            target = np.arange(i - 24, i + 24)
            check(all(ok[target]) and float(np.mean(ok[tt])) >= 0.95, "quality")
            tt = tt[ok[tt]]
            check(stored[day * 24]["utc"] == gauge[i]["Date Time"], "verification date")
            preds["yesterday"].extend(obs[i - 24 : i])
            for mode in ("noaa", "all", "regularized", "five"):
                if mode == "noaa":
                    p = ref[target]
                else:
                    if mode == "five":
                        lines = [r for r in freq if r["name"] in ("O1", "M2", "N2", "S2", "K1")]
                    else:
                        lines = [r for r in reversed(freq) if r["speed"] > 2 and r["amplitude"] > 0]
                    pen = (
                        [math.sqrt(24 * (0.08 / x["amplitude"]) ** 2) for x in lines]
                        if mode == "regularized"
                        else None
                    )
                    p = fit(
                        tt,
                        obs[tt],
                        np.ones(len(tt)),
                        [x["speed"] / 360 for x in lines],
                        target,
                        pen,
                    )
                preds[mode].extend(p[-24:])
                offset = math.fsum(obs[i - 24 : i] - p[:24]) / 24
                preds[mode + "_adjusted"].extend(p[-24:] + offset)

        def daily(x):
            return np.sum((np.array(x) - obs[-672:]).reshape(28, 24) ** 2, axis=1)

        comparison = daily(preds["regularized_adjusted"])
        for k, v in preds.items():
            close(v, col(stored, k))
            stats = row["methods"][k]
            scores(obs[-672:], v, stats)
            check(
                int((daily(v) < comparison).sum())
                == stats["days_better_than_adjusted_regularized"],
                "wins",
            )
        print(st, len(stored), "hours, nine paths and daily scores agree")


def rolling():
    frozen = table("evidence/frozen.csv")
    stored = table("evidence/rolling.csv")
    stats = read("evidence/rolling.json")
    h = np.r_[
        col(table("data/raw/9414290.csv"), "Water Level")[-24:],
        col(table("data/raw/next.csv"), "Water Level"),
    ]
    close(h[24:], col(stored, "observed"))
    close(h[:-24], col(stored, "yesterday"))
    err = {}
    for k in stats:
        if k != "yesterday":
            base = col(frozen, k.split("_")[0])
            p = base[24:].copy()
            if "adjusted" in k:
                for i in range(len(p)):
                    j = 24 * (i // 24)
                    p[i] += math.fsum(h[j : j + 24] - base[j : j + 24]) / 24
            close(p, col(stored, k))
        x = col(stored, k)
        scores(h[24:], x, stats[k])
        err[k] = (h[24:] - x) ** 2
        close(np.sqrt(np.mean(err[k].reshape(4, -1), axis=1)), stats[k]["weekly_rmse"])
    for k in stats:

        def daily(name):
            return np.mean(err[name].reshape(-1, 24), axis=1)

        check(
            sum(daily(k) < daily("estimated_adjusted")) == stats[k]["days_beat_estimated_adjusted"],
            "rolling wins",
        )
    print("672 earlier hours and all five paths agree")


def regression():
    result = read("evidence/assessment.json")
    for case in ("optics", "peg", "tide", "enso"):
        rows = table("examples/" + case + ".csv")
        cfg = read("examples/" + case + ".json")
        meta = read("evidence/" + case + "/report.json")
        data = table("evidence/" + case + "/rows.csv")
        t = col(rows, "axis")
        y = col(rows, "value")
        w = 1 / col(rows, "sigma")
        tr = np.array([r["role"] == "train" for r in rows])
        if case == "peg":
            rival = read("evidence/rival/report.json")["root"]
            rp = float(R(rival["period"][0]).mid())
            rv = fit(t[tr], y[tr], w[tr], [1 / rp], t)
            close(rv, col(table("evidence/rival/rows.csv"), "model"), 1e-7)
            close(
                float(np.sum(((y[tr] - rv[tr]) * w[tr]) ** 2)),
                float(R(rival["weighted_sse"]).mid()),
                1e-6,
            )
            scores(y[~tr], rv[~tr], read("evidence/rival/metrics.json")["test"])
            print("rival band independent QR fit matched")
        opt = result[case]["periods"]
        fs = [1 / float(Q(x)) for x in cfg["fixed_periods"]] + [1 / u for u in opt]

        def pred(f, v=y):
            return fit(t[tr], v[tr], w[tr], f, t)

        fitted = pred(fs)
        close(fitted, col(data, "model"), 1e-7)
        err = (y - fitted)[tr] * w[tr]
        close(float(err @ err), float(R(meta["root"]["weighted_sse"]).mid()), 1e-6)
        total = np.sum((w[tr] * (y[tr] - np.average(y[tr], weights=w[tr] ** 2))) ** 2)
        out = meta["sensitivity"]["outside"]
        floor = min(float(Q(j["normalized_sse"][0])) for j in out)
        high = float(Q(meta["primary"]["normalized_sse"][1]))
        radius = (math.sqrt(floor * total) - math.sqrt(high * total)) / (2 * np.linalg.norm(w[tr]))
        close(radius, float(Q(meta["sensitivity"]["strict_weighted_rms_limit"])), 1e-11)
        for side in out:
            px = [1 / float(Q(x)) for x in cfg["fixed_periods"]] + [
                float(Q(x)) for x in side["witness"]
            ]
            res = (y - pred(px))[tr] * w[tr]
            close(res @ res / total, float(Q(side["normalized_sse"][1])), 1e-8)
        if case in ("peg", "tide"):
            control = table("evidence/" + case + "-compare.csv")
            opts = {"fit": fitted}
            if case == "peg":
                opts.update(
                    mean=pred([]),
                    literature=pred([1 / 4.230785]),
                    grid=pred([1 / float(Q(result["peg"]["control"]["coarse"]["periods"][0]))]),
                )
                source = np.loadtxt("data/raw/51peg.tbl", skiprows=21)
                close(t, source[:, 0])
                close(y, source[:, 1])
                close(1 / w, source[:, 2])
            else:
                opts.update(
                    no_M2=pred(fs[:-1]),
                    locked=pred(fs[:-1] + [28.984104 / 360]),
                    last_day=y[1416 + (np.arange(len(t)) - 1440) % 24],
                )
                close(y, col(table("data/raw/9414290.csv"), "Water Level"))
            for k, v in opts.items():
                close(v[~tr], col(control, k), 1e-7)
                scores(y[~tr], v[~tr], result[case]["test"][k])
        if case == "enso":
            ref = np.loadtxt("data/raw/ENSO.dat", skiprows=60)
            close(t, ref[:, 1])
            close(y, ref[:, 0])
            check(abs(err @ err - 788.53978668) < 1e-7, "NIST RSS")
        if case == "optics":
            with ZipFile("data/raw/dataset_fig3a_231002.xlsx") as f:
                sheet = ET.fromstring(f.read("xl/worksheets/sheet1.xml"))
            cells = {e.attrib["r"]: e.findtext("{*}v") for e in sheet.findall(".//{*}c")}

            def grab(cols, ids):
                return np.array([[float(cells[c + str(i)]) for c in cols] for i in ids])

            a = grab("ABCDEF", range(2, 35))
            close(t, a[:, 0])
            close(y, a[:, 1])
            vals = a[:, 1:]
            test = vals[~tr]
            interp = np.array([np.interp(t[~tr], t[tr], u[tr]) for u in vals.T]).T
            opts = {
                "fit": np.array([pred(fs, u) for u in vals.T]).T[~tr],
                "neighbors": interp,
                "supplied": grab("HIJKL", range(6, 131, 8)),
            }

            def balance(x):
                return abs(x[:, 0] - x[:, 1])

            for k, v in opts.items():
                stats = result["optics"]["test"][k]
                scores(test.ravel(), v.ravel(), stats)
                j = np.argmin(balance(v))
                close(t[~tr][j], stats["picked"]["V"])
                close(balance(test)[j] - min(balance(test)), stats["regret"])
                close(test[j, 2:].sum(), stats["picked"]["other_three"])
        print(case, "source rows, period fit, sensitivity and controls agree")


if __name__ == "__main__":
    with ctx.workprec(180):
        regression()
    rolling()
    station()
