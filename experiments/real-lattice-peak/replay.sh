#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python_bin="${PYTHON:-python3}"
"$python_bin" -B certify.py
"$python_bin" -B integer_peak.py
"$python_bin" -B crosscheck.py
"$python_bin" -B audit.py
"$python_bin" -B limits.py
if [[ "${1:-}" == "--timings" ]]; then
    "$python_bin" -B benchmark.py
fi
