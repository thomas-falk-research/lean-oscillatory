# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Offline, single-process-at-a-time checks for the numerical studies."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def main():
    env = dict(
        os.environ,
        PYTHON=sys.executable,
        PYTHONPATH=str(ROOT.parent / "python"),
        PYTHONDONTWRITEBYTECODE="1",
        PYTHONNOUSERSITE="1",
        OPENBLAS_NUM_THREADS="1",
        OMP_NUM_THREADS="1",
        MKL_NUM_THREADS="1",
    )

    def run(folder, *cmd, **kwargs):
        print(f"{folder.name} · {' '.join(cmd)}", flush=True)
        return subprocess.run(cmd, check=True, cwd=folder, env=env, **kwargs)

    run(ROOT / "detector-planner", sys.executable, "-B", "test_archive.py")
    run(ROOT / "sideband-fronts", sys.executable, "-B", "test_bridge_registry.py")
    run(ROOT / "sideband-fronts", "bash", "replay.sh")
    peak = ROOT / "real-lattice-peak"
    run(peak, "sha256sum", "--quiet", "--check", "SHA256SUMS")
    with tempfile.TemporaryDirectory() as work:
        for name in ("certify", "integer_peak", "crosscheck", "audit", "limits"):
            output = Path(work) / (name + ".log")
            with output.open("wb") as stream:
                run(peak, sys.executable, "-B", name + ".py", stdout=stream)
            if output.read_bytes() != (peak / "results" / output.name).read_bytes():
                raise RuntimeError(f"lattice result differs from the archived {output.name}")
    run(ROOT / "envelope-lab", sys.executable, "-B", "-u", "verify.py")
    run(ROOT, sys.executable, "-B", "test_field_replay.py")
    run(ROOT, sys.executable, "-B", "field_replay.py")
    run(ROOT / "oscint-field", sys.executable, "-B", "gain_study.py")
    for script in ("test_ring.py", "test_sparse_series.py", "test_lean_witness.py",
                   "test_order_witness.py", "references.py"):
        run(ROOT / "ring-lab", sys.executable, "-B", script)
    run(ROOT / "triangular-band", sys.executable, "-B", "test_sites.py")
    run(ROOT / "hadamard", sys.executable, "-B", "-I", "exact.py")
    run(ROOT / "hadamard", sys.executable, "-B", "-I", "bounds.py")
    for script in ("check_bound.py", "test_budget.py"):
        run(ROOT / "filon", sys.executable, "-IBS", script)
    run(ROOT / "phase-mean", sys.executable, "-IBS", "test_phase.py")
    run(ROOT / "flat-front", sys.executable, "-B", "-I", "test_flat.py")
    run(ROOT / "flat-front", sys.executable, "-B", "-I", "check_quintic.py")
    run(ROOT / "flat-front", sys.executable, "-B", "-I", "test_quintic.py")
    run(ROOT, sys.executable, "-B", "-I", "check_windows.py")
    run(ROOT, sys.executable, "-B", "test_check_windows.py", "-v")
    print("All numerical studies replayed. No Lean replay or new timing campaign was run.")


if __name__ == "__main__":
    main()
