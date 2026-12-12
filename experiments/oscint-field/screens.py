# SPDX-License-Identifier: Apache-2.0
"""Illustrative post-hoc policy sweep on previously scored settings."""

from pathlib import Path
from fractions import Fraction as Q
from itertools import product
import sys
import csv
from oscint_field.inputs import canonical, check
from oscint_field.screen import process


def run(folder):
    data = list(csv.DictReader((folder / "optics-compare.csv").open()))
    results = {}
    p, g, leakage = map(Q, (".1", ".06", ".05"))
    for key in ["fit", "neighbors", "observed"]:
        f = folder / ("lines-" + key + ".csv")
        with f.open("w") as stream:
            w = csv.writer(stream, lineterminator="\n")
            w.writerow(["axis", "carrier", "plus1", "minus1", "plus2", "minus2"])
            for i in range(0, len(data), 5):
                w.writerow([data[i]["volts"]] + [d[key] for d in data[i : i + 5]])
        results[key] = {}
        for e in [Q(0), Q(".002"), Q(".014")]:
            x = process(f, e, p, g, leakage)
            # Directly enumerate all corners for unconditional feasibility.
            for j, r in enumerate(x["settings"]):
                vals = [Q(t[key]) for t in data[5 * j : 5 * j + 5]]
                v = product(*[(max(Q(0), a - e), min(Q(1), a + e)) for a in vals])
                good = all(
                    a >= p and b >= p and abs(a - b) <= g and sum(d) <= leakage for a, b, *d in v
                )
                check(good == (r["status"] == "inside"), "box corner discrepancy")
            results[key][str(e)] = {k: x[k] for k in ("inside", "uncertain")}
    (folder / "screens.json").write_bytes(canonical(results))
    print(results)


if __name__ == "__main__":
    run(Path(sys.argv[1]))
