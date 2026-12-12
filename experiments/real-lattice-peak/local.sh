#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Use an explicitly selected interpreter or the active Python environment.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHON="${PYTHON:-python3}"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
case "${1:-}" in
    ""|--timings) exec nice -n 19 bash replay.sh "$@" ;;
    front|spectrum|envelope) tool="$1.py"; shift; exec nice -n 19 "$PYTHON" -B "$tool" "$@" ;;
    *) echo "Use local.sh [--timings | front ARGS | spectrum ARGS | envelope ARGS]" >&2; exit 2 ;;
esac
