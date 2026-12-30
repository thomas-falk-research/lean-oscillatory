# SPDX-License-Identifier: Apache-2.0
"""Frozen open-loop predictions, then a day-at-a-time replay."""

from datetime import datetime, timedelta
from pathlib import Path
import csv
import sys
import numpy as np
from oscint_field.inputs import read, check, canonical, Q
from oscint_field.fit import matrix, evaluate, metrics, suggest
from prepare import speeds


def stamp(i):
    return (datetime(2025, 8, 14) + timedelta(hours=i)).strftime("%Y-%m-%d %H:%M")


def freeze(folder):
    p = read("examples/tide.json", "examples/tide.csv")
    f = suggest(p)[0][0]
    rows = list(range(1752, 1776 + 28 * 24))
    raw = []
    for freq in (f, speeds()["M2"]):
        fs = p.fixed + (freq,)
        beta = evaluate(p, fs)[0]["coefficients"]
        raw.append(matrix(np.array(rows) - float(p.center), fs) @ beta)
    with (folder / "frozen.csv").open("w") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(["utc", "estimated", "locked"])
        w.writerows((stamp(h - 1776), a, b) for h, a, b in zip(rows, *raw))


def score(folder):
    before = Path("evidence/frozen.csv")
    with before.open() as f:
        fixed = list(csv.reader(f))[1:]
    check(
        len(fixed) == 29 * 24 and all(t == stamp(i - 24) for i, (t, *_) in enumerate(fixed)),
        "frozen times",
    )
    curves = np.array([list(map(float, row[1:])) for row in fixed])
    history = np.array(
        [float(r[1]) for r in read("examples/tide.json", "examples/tide.csv").rows[-24:]]
    )
    rows = list(csv.reader(Path("data/raw/next.csv").read_text().splitlines()))[1:]
    check(len(rows) == 28 * 24, "unexpected data count")
    obs = []
    pred = []
    for j in range(28):
        k = 24 * j
        adjustment = np.mean(history[:, None] - curves[k : k + 24], axis=0)
        base = curves[k + 24 : k + 48]
        pred.extend(np.column_stack([base, base + adjustment, history]))
        new = []
        for i, (t, h, s, f1, f2) in enumerate(rows[k : k + 24]):
            check(stamp(k + i) == t and f1 == f2 == "0" and Q(s) >= 0, "time or flag")
            new.append(float(Q(h)))
        history = np.array(new)
        obs.extend(new)
    cols = ["estimated", "locked", "estimated_adjusted", "locked_adjusted", "yesterday"]
    obs, pred = np.array(obs), np.array(pred)
    with (folder / "rolling.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["utc", "observed"] + cols)
        w.writerows((stamp(i), x, *y) for i, (x, y) in enumerate(zip(obs, pred)))
    daily = np.mean((obs[:, None] - pred).reshape(28, 24, 5) ** 2, axis=1)
    result = {
        n: dict(
            metrics(obs, y),
            days_beat_estimated_adjusted=int(sum(daily[:, j] < daily[:, 2])),
            weekly_rmse=[metrics(u, v)["rmse"] for u, v in zip(np.split(obs, 4), np.split(y, 4))],
        )
        for j, (n, y) in enumerate(zip(cols, pred.T))
    }
    (folder / "rolling.json").write_bytes(canonical(result))
    print(result)


if __name__ == "__main__":
    check(sys.argv[1] in ["freeze", "score"], "command")
    (freeze if sys.argv[1] == "freeze" else score)(Path(sys.argv[2]))
