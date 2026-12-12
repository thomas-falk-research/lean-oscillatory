# SPDX-License-Identifier: Apache-2.0
"""Offline replay of the archived packet in the pinned environment."""

import csv
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


os.environ.update(
    OPENBLAS_NUM_THREADS="1",
    MKL_NUM_THREADS="1",
    OMP_NUM_THREADS="1",
    PYTHONDONTWRITEBYTECODE="1",
    PYTHONNOUSERSITE="1",
)
os.chdir(Path(__file__).resolve().parent)


def require(cond, why):
    if not cond:
        raise RuntimeError(why)


def manifest(p):
    rows = Path(p).read_text().splitlines()
    for row in rows:
        digest, name = row.split("  ", 1)
        file = Path(name)
        frozen = Path("notes/frozen") / name
        if p in ("notes/forward.sha256", "notes/stations.sha256") and frozen.is_file():
            file = frozen
        require(hashlib.sha256(file.read_bytes()).hexdigest() == digest, f"digest mismatch {file}")
    return len(rows)


def run(*args, code=0):
    p = subprocess.run([sys.executable, "-B", *args], capture_output=True)
    if p.returncode != code:
        print(p.stdout.decode(), p.stderr.decode())
        raise RuntimeError(f"status {p.returncode} for {args}")
    if args[0] == "-m" and args[1] == "unittest":
        print(p.stderr.decode().strip())
    if args[0] == "independent.py":
        print(p.stdout.decode().strip())
    return p.stdout


def same(a, b):
    require(a.read_bytes() == b.read_bytes(), f"file mismatch {a} versus {b}")


def main():
    count = manifest("SHA256SUMS")
    print(f"{count} file hashes match")
    for p in list(sorted(Path("notes").glob("*.sha256"))) + [Path("data/RAW.sha256")]:
        print(p, manifest(str(p)), "matched")
    from oscint_cert import kernels, rational

    for module in (kernels, rational):
        same(
            Path(module.__file__),
            Path("../../python/oscint_cert") / (module.__name__.split(".")[-1] + ".py"),
        )
    print("Imported OscInt kernels match the pinned repository files")
    run("-m", "unittest", "discover", "-s", "tests")
    run("independent.py")
    with tempfile.TemporaryDirectory() as name:
        tmp = Path(name)
        run("prepare.py", tmp)
        for f in tmp.iterdir():
            same(f, Path("examples") / f.name)
        print("Source conversion matched")
        evidence = Path("evidence")
        for key in ("optics", "peg", "tide", "enso", "rival"):
            args = [f"examples/{key}.json", f"examples/{'peg' if key == 'rival' else key}.csv"]
            flags = [] if key == "rival" else ["--guard", "1/4"]
            report = json.loads(run("-m", "oscint_field", "fit", *args, tmp / key, *flags))
            for f in (evidence / key).iterdir():
                same(f, tmp / key / f.name)
            print(key, "fresh fit matched", report["periods"], flush=True)
            run("-m", "oscint_field", "check", *args, evidence / key)
            print(key, "replay matched", flush=True)
        # Re-run the exact code saved before the two additional data pulls.
        original = tmp / "original"
        original.mkdir()
        run("notes/frozen/prepare.py", original / "examples")
        for f in (original / "examples").iterdir():
            same(f, Path("examples") / f.name)
        run("notes/frozen/forward.py", "freeze", original)
        run("notes/frozen/forward.py", "score", original)
        run("notes/frozen/stations.py", original)
        for f in original.iterdir():
            if f.is_file():
                same(f, evidence / f.name)
        print("Original station and forward scripts matched")
        dst = tmp / "new"
        dst.mkdir()
        (dst / "future.csv").write_bytes(
            run(
                "-m",
                "oscint_field",
                "predict",
                "examples/tide.json",
                "examples/tide.csv",
                evidence / "tide",
                "examples/future.csv",
            )
        )
        (dst / "day.csv").write_bytes(
            run(
                "-m",
                "oscint_field.tides",
                "data/stations/9414290.csv",
                "data/stations/9414290.json",
                "2025-09-11",
            )
        )
        for args in [
            ["forward.py", "freeze"],
            ["forward.py", "score"],
            ["stations.py"],
            ["assess.py"],
            ["screens.py"],
            ["plans.py"],
            ["windows.py"],
            ["figures.py"],
        ]:
            run(*args, dst)
            print(*args, "ran")
        for path in evidence.iterdir():
            if path.is_file():
                same(path, dst / path.name)
        grid_args = [
            "-m",
            "oscint_field",
            "grid",
            "examples/peg.json",
            "examples/peg.csv",
            tmp / "peg",
            "examples/rival.json",
            "examples/peg.csv",
            tmp / "rival",
            "examples/peg-candidates.csv",
            "--roundoff",
        ]
        require(run(*grid_args, "1e-30", code=3) == b"", "partial output after failed export")
        grid = tmp / "grid.csv"
        grid.write_bytes(run(*grid_args, "5e-12"))
        with grid.open() as actual, (dst / "peg-rival.csv").open() as reference:
            from fractions import Fraction

            def numeric_rows(f):
                return [tuple(map(Fraction, row)) for row in list(csv.reader(f))[1:]]

            require(numeric_rows(actual) == numeric_rows(reference), "exported grid")
        campaign = json.loads(
            run(
                "-m",
                "oscint_field.design",
                grid,
                "--radius",
                "20",
                "--shortest",
                "--observations",
                dst / "peg-rival-short.csv",
            )
        )
        archive = json.loads((dst / "windows.json").read_text())["peg-rival"]
        require(campaign["shortest"] == archive["design"], "shortest campaign")
        require(campaign["observations"] == archive["observations"], "campaign measurements")
        print("Verified fits to candidate grid to shortest campaign and observed responses matched")
        for radius, code in ((".002", 0), (".014", 2)):
            out = json.loads(
                run(
                    "-m",
                    "oscint_field.screen",
                    dst / "lines-fit.csv",
                    "--min-useful",
                    ".1",
                    "--max-gap",
                    ".06",
                    "--max-other",
                    ".05",
                    "--radius",
                    radius,
                    code=code,
                )
            )
            require(out["inside"] == (["22/5", "24/5"] if code == 0 else []), "screen")
        for radius, code in ((5, 0), (20, 0), (80, 2)):
            out = json.loads(
                run(
                    "-m",
                    "oscint_field.design",
                    dst / "peg-rival.csv",
                    "--radius",
                    str(radius),
                    "--observations",
                    dst / "measured.csv",
                    code=code,
                )
            )
            m = out["observations"]
            require(m["subset_threshold"] == out["threshold"], "support")
            require(
                m["first"]["compatible"] == (radius >= 20)
                and m["second"]["compatible"] == (radius >= 80),
                "compatibility",
            )
        with (dst / "measured.csv").open() as f:
            require(len(list(csv.DictReader(f))) == 3, "design")
        print(
            "Every top-level evidence file matched, including measurement designs, forecasts and figure"
        )
    require(manifest("SHA256SUMS") == count, "manifest")
    print("Offline replay passed, all listed files unchanged")


if __name__ == "__main__":
    main()
