# SPDX-License-Identifier: Apache-2.0
"""Import the four pinned source formats without binary rounding."""

from datetime import datetime, timedelta
from fractions import Fraction as Q
import csv
import json
import sys
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
from oscint_field.inputs import check, canonical, read, digest

raw = Path("data/raw")


def optical():
    with ZipFile(raw / "dataset_fig3a_231002.xlsx") as z:
        doc = ET.fromstring(z.read("xl/worksheets/sheet1.xml"))
    d = {c.get("r"): c.findtext("{*}v") for c in doc.findall(".//{*}c") if c.get("t", "n") == "n"}

    def group(cols, n):
        return [[d[c + str(i)] for c in cols] for i in range(2, n + 2)]

    obs, curve = group("ABCDEF", 33), group("GHIJKL", 129)
    check(all(abs(Q(x[0]) - Q(i - 1, 5)) < Q("1e-14") for i, x in enumerate(obs)), "bias grid")
    return obs, curve


def speeds():
    return {
        r["name"]: Q(r["speed"]) / 360
        for r in json.loads((raw / "constituents.json").read_text(), parse_float=str)[
            "HarmonicConstituents"
        ]
    }


def prepare(out):
    for line in Path("data/RAW.sha256").read_text().splitlines():
        h, p = line.split()
        check(digest(Path(p).read_bytes()) == h, "raw bytes changed " + p)
    out.mkdir(exist_ok=True, parents=True)

    def write(name, rows, axis, value, periods, fixed=()):
        with (out / (name + ".csv")).open("w") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(["axis", "value", "sigma", "role"])
            w.writerows(rows)
        cfg = dict(
            axis_unit=axis,
            value_unit=value,
            period_bands=periods,
            fixed_periods=list(map(str, fixed)),
            gap="1e-9",
        )
        file = out / (name + ".json")
        file.write_bytes(canonical(cfg))
        p = read(file, out / (name + ".csv"))
        print(name, len(p.train), len(p.rows) - len(p.train), p.identifier)

    rv = (raw / "51peg.tbl").read_text().splitlines()
    check(len(rv) == 277 and rv[0].endswith('"51 Peg"') and "m/s" in rv[20], "RV header")
    rows = [line.split() for line in rv[21:]]
    write(
        "peg",
        [(t, y, s, "train" if i < 210 else "test") for i, (t, y, s) in enumerate(rows)],
        "JD days",
        "m/s",
        [[3, 6]],
    )

    def clock(i):
        return (datetime(2025, 6, 1) + timedelta(hours=i)).strftime("%Y-%m-%d %H:%M")

    tide = list(csv.reader((raw / "9414290.csv").read_text().splitlines()))
    check(
        len(tide) == 1777
        and [s.strip() for s in tide[0]] == ["Date Time", "Water Level", "Sigma", "I", "L"],
        "NOAA header",
    )
    rows = []
    for i, (t, h, s, flag1, flag2) in enumerate(tide[1:]):
        check(t == clock(i) and flag1 == flag2 == "0" and Q(s) >= 0, "NOAA time or flags")
        rows.append((i, h, 1, "train" if i < 1440 else "test"))
    sp = speeds()
    write(
        "tide",
        rows,
        "hour UTC",
        "m MLLW",
        [["12.25", "12.55"]],
        [1 / sp[n] for n in ("K1", "O1", "N2", "S2")],
    )

    lines = (raw / "ENSO.dat").read_text().splitlines()[60:]
    vals = [r.split() for r in lines]
    check(
        len(vals) == 168 and all(Q(t) == j + 1 for j, (_, t) in enumerate(vals)), "pressure dates"
    )
    write(
        "enso",
        [(t, y, 1, "train") for y, t in vals],
        "month",
        "source units",
        [[34, 72], [19, 32]],
        [12],
    )
    obs, _ = optical()
    write(
        "optics",
        [(x, y, 1, "train" if i % 2 == 0 else "test") for i, (x, y, *_) in enumerate(obs)],
        "V",
        "power fraction",
        [[4, 10]],
    )


if __name__ == "__main__":
    prepare(Path(sys.argv[1] if len(sys.argv) > 1 else "examples"))
