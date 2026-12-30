# SPDX-License-Identifier: Apache-2.0
import argparse
import csv
import json
import sys
from .inputs import read
from .workflow import design_grid, write, verify, forecast


def main():
    parser = argparse.ArgumentParser(description="OscInt experimental bounded harmonic regression")
    sub = parser.add_subparsers(dest="action", required=True)
    for name in ("fit", "check", "predict", "grid"):
        p = sub.add_parser(name)
        p.add_argument("config")
        p.add_argument("csv")
        p.add_argument("folder")
        if name == "fit":
            p.add_argument(
                "--guard",
                help="also bound perturbations leaving this many cycles per training span",
            )
            p.add_argument(
                "--budget", type=int, default=60000, help="maximum boxes per covering calculation"
            )
        if name == "grid":
            p.add_argument("other_config")
            p.add_argument("other_csv")
            p.add_argument("other_folder")
            p.add_argument(
                "--roundoff", required=True, help="numeric error allowed per exported model value"
            )
        if name in ("predict", "grid"):
            p.add_argument("axis", help="CSV with a single axis column")
    a = parser.parse_args()
    try:
        job = read(a.config, a.csv)
        if a.action == "grid":
            other = read(a.other_config, a.other_csv)
            data = design_grid(job, a.folder, other, a.other_folder, a.axis, a.roundoff)
            w = csv.writer(sys.stdout, lineterminator="\n")
            w.writerow(["axis", "first", "second", "base", "scale"])
            w.writerows(data)
            return 0
        if a.action == "predict":
            data = forecast(job, a.folder, a.axis)
            w = csv.writer(sys.stdout, lineterminator="\n")
            w.writerow(["axis", "model", "numeric_enclosure"])
            w.writerows(data)
            return 0
        r = write(job, a.folder, a.guard, a.budget) if a.action == "fit" else verify(job, a.folder)
        out = {"status": r["status"], "folder": a.folder, "training_sha256": r["training_sha256"]}
        if r["status"] == "isolated":
            out.update(periods=r["root"]["period"], weighted_sse=r["root"]["weighted_sse"])
        elif r["status"] == "bounded":
            out.update(possible_periods=r["primary"]["possible_periods"])
        else:
            out.update(reason=[r[k].get("reason") for k in ("primary", "repeat")])
        if "sensitivity" in r:
            z = r["sensitivity"]
            out.update(
                guard=z["status"], strict_weighted_rms_limit=z.get("strict_weighted_rms_limit")
            )
        print(json.dumps(out, indent=2))
        return (
            0 if r["status"] == "isolated" and out.get("guard", "separated") == "separated" else 2
        )
    except (OSError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, csv.Error) as e:
        print("Input or verification error:", e, file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
