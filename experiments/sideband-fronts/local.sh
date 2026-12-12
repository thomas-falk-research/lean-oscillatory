#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Use an explicitly selected interpreter or the active Python environment.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHON="${PYTHON:-python3}"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
if [[ $# == 0 ]]; then
    exec nice -n 19 bash replay.sh
fi
exec nice -n 19 "$PYTHON" -B lab.py "$@"
