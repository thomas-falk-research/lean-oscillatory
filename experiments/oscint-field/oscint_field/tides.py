# SPDX-License-Identifier: Apache-2.0
"""Retrospective day-ahead baseline for verified hourly NOAA GMT heights in metres MLLW."""

from datetime import datetime, timedelta
from pathlib import Path
import argparse
import csv
import sys
import math
import numpy as np
from scipy.linalg import lstsq
from .inputs import check, readjson, number


def history(path, origin):
    y = np.full(1440, np.nan)
    seen = set()
    with Path(path).open() as f:
        rows = csv.reader(f, strict=True)
        check(
            [v.strip() for v in next(rows, [])] == ["Date Time", "Water Level", "Sigma", "I", "L"],
            "expected NOAA hourly_height header",
        )
        for r in rows:
            t = datetime.strptime(r[0], "%Y-%m-%d %H:%M")
            h = (t - origin) // timedelta(hours=1)
            if h >= 0 or h < -1440:
                continue
            check(
                t.minute == 0 and h not in seen and len(r) == 5,
                "duplicate, partial or off-hour record",
            )
            seen.add(h)
            if r[3:] == ["0", "0"] and r[1].strip():
                check(number(r[2].strip()) >= 0, "sigma")
                y[h] = float(number(r[1].strip()))
    check(
        np.isfinite(y).sum() >= 1368 and np.all(np.isfinite(y[-24:])),
        "need 95% of 60 days and every hour yesterday",
    )
    return y


def predict(path, constants, date):
    origin = datetime.strptime(date, "%Y-%m-%d")
    y = history(path, origin)
    h = readjson(constants)
    check(h["units"] == "meters", "expected metric constituents")
    lines = {}
    for v in h["HarmonicConstituents"]:
        f, a = v["speed"], v["amplitude"]
        check(
            all(type(q) in (float, int) and math.isfinite(q) and q >= 0 for q in (f, a))
            and v["name"] not in lines,
            "invalid constituents",
        )
        if f > 2 and a > 0:
            check(f < 180, "above hourly Nyquist")
            lines[v["name"]] = f
    check(
        5 <= len(lines) <= 60 and len(set(lines.values())) == len(lines),
        "missing, duplicate or excessive lines",
    )
    data = {"yesterday": y[-24:]}
    ok = np.isfinite(y)
    seq = np.arange(-1440, 24) + 720
    for name, keys in (("five", ["M2", "K1", "O1", "N2", "S2"]), ("all", sorted(lines))):
        angle = np.deg2rad(np.outer(seq, [lines[k] for k in keys]))
        x = np.column_stack([np.ones(len(seq)), np.sin(angle), np.cos(angle)])
        b, _, rank, _ = lstsq(x[:-24][ok], y[ok], lapack_driver="gelsy", cond=1e-11)
        check(rank == x.shape[1], "rank or conditioning")
        p = x[-48:] @ b
        data[name] = p[24:]
        data[name + "_adjusted"] = p[24:] + math.fsum(y[-24:] - p[:24]) / 24
    return [
        {
            "utc": (origin + timedelta(hours=i)).strftime("%Y-%m-%d %H:%M"),
            "history_hours": int(ok.sum()),
            "constituents": len(lines),
            **{k: float(v[i]) for k, v in data.items()},
        }
        for i in range(24)
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__ + " Research only. No operational use.")
    parser.add_argument("hourly")
    parser.add_argument("constants")
    parser.add_argument("date", help="YYYY-MM-DD UTC forecast day")
    a = parser.parse_args()
    try:
        rows = predict(a.hourly, a.constants, a.date)
        w = csv.DictWriter(sys.stdout, fieldnames=rows[0].keys(), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
        return 0
    except (ValueError, TypeError, KeyError, IndexError, ArithmeticError, OSError, csv.Error) as e:
        print("Input or fit error:", e, file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
