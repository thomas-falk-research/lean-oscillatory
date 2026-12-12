# SPDX-License-Identifier: Apache-2.0
"""Station transfer experiment. No network, clock or instrument access."""

from datetime import datetime, timedelta
from pathlib import Path
import csv
import sys
import json
import numpy as np
from oscint_field.inputs import check, canonical, Q
from oscint_field.fit import matrix, metrics

BASE = datetime(2025, 7, 13)
STATIONS = ("9414290", "9447130", "8518750")
DAILY = 24
WINDOW = 60 * 24
TOTAL = WINDOW + 28 * 24


def read(path, prediction):
    out = np.full(TOTAL, np.nan)
    rows = csv.reader(path.read_text().splitlines())
    header = [s.strip() for s in next(rows)]
    check(
        header[:2] == ["Date Time", "Prediction" if prediction else "Water Level"],
        "column convention",
    )
    seen = set()
    for row in rows:
        t = datetime.strptime(row[0], "%Y-%m-%d %H:%M")
        i = (t - BASE) // timedelta(hours=1)
        check(t.minute == 0 and 0 <= i < TOTAL and i not in seen, "unexpected time")
        seen.add(i)
        if not prediction and row[3:] != ["0", "0"]:
            continue
        if row[1].strip():
            out[i] = float(Q(row[1]))
    return out


def load(st):
    folder = Path("data/stations")
    root = folder / st
    obs = read(root.with_suffix(".csv"), False)
    pred = read(folder / (st + "-noaa.csv"), True)
    h = json.loads(root.with_suffix(".json").read_text())
    check(h["units"] == "meters", "harmonic units")
    lines = {r["name"]: (r["speed"] / 360, r["amplitude"]) for r in h["HarmonicConstituents"]}
    return obs, pred, lines


def design(lines, model):
    keys = (
        ["M2", "K1", "O1", "N2", "S2"]
        if model == "five"
        else [k for k, (v, a) in lines.items() if a > 0 and v * 360 > 2]
    )
    x = matrix(np.arange(-WINDOW, 24), [lines[k][0] for k in keys])
    pen = np.r_[0, np.repeat([np.sqrt(24) * 0.08 / lines[k][1] for k in keys], 2)]
    return x, pen


def local(train, lines, model):
    d, r = design(lines, model)
    ok = np.isfinite(train)
    x = d[:WINDOW][ok]
    y = train[ok]
    if model == "regularized":
        x = np.vstack((x, np.diag(r)))
        y = np.r_[y, np.zeros(len(r))]
    b, _, rank, _ = np.linalg.lstsq(x, y, rcond=None)
    check(rank == d.shape[1], "design rank")
    return d[-48:] @ b


def one(st, folder):
    y, noaa, lines = load(st)
    blocks = []
    skipped = []
    for i in range(WINDOW, TOTAL, 24):
        train = y[i - WINDOW : i]
        observed = y[i : i + 24]
        if (
            np.mean(np.isfinite(train)) < 0.95
            or not np.isfinite(y[i - 24 : i + 24]).all()
            or not np.isfinite(noaa[i - 24 : i + 24]).all()
        ):
            skipped.append(i)
            continue
        v = {"yesterday": train[-24:]}
        for name in ("five", "all", "regularized", "noaa"):
            a = noaa[i - 24 : i + 24] if name == "noaa" else local(train, lines, name)
            v[name] = a[24:]
            v[name + "_adjusted"] = a[24:] + np.mean(train[-24:] - a[:24])
        blocks.append(np.column_stack((np.arange(i, i + 24), observed, *v.values())))
    check(blocks, "no qualifying days")
    rows = np.vstack(blocks)
    with (folder / (st + ".csv")).open("w") as f:
        wr = csv.writer(f, lineterminator="\n")
        wr.writerow(["utc", "height", *v])
        for h, a, *vals in rows:
            wr.writerow([(BASE + timedelta(hours=int(h))).strftime("%Y-%m-%d %H:%M"), a, *vals])
    daily = np.mean((rows[:, 2:] - rows[:, 1:2]).reshape(len(blocks), 24, len(v)) ** 2, axis=1)
    ref = daily[:, list(v).index("regularized_adjusted")]
    return {
        "days": len(blocks),
        "skipped_day_start_hours": skipped,
        "lines": len(design(lines, "regularized")[1]) // 2,
        "methods": {
            k: dict(
                metrics(rows[:, 1], rows[:, j + 2]),
                days_better_than_adjusted_regularized=int(sum(daily[:, j] < ref)),
            )
            for j, k in enumerate(v)
        },
    }


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    out = {s: one(s, folder) for s in STATIONS}
    (folder / "stations.json").write_bytes(canonical(out))
    for s, row in out.items():
        print(s, row["days"], {k: round(m["rmse"], 5) for k, m in row["methods"].items()})
