#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
py="${PYTHON:-python3}"
sha256sum -c SHA256SUMS
for part in tail second_tail cover gauss_cover localize phase sampling threshold recheck adversary; do
    echo "Running $part"
    nice -n 19 "$py" -B "$part.py"
done
if [[ "${1:-}" == "--timings" ]]; then
    nice -n 19 "$py" -B timings.py > timing-repeat.jsonl
    "$py" -B timings.py timing-repeat.jsonl
fi
