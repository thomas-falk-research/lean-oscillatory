#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
py=${PYTHON:-python3}
sha256sum --quiet -c FREEZE.sha256
sha256sum --quiet -c INPUTS.sha256
"$py" -B -m unittest -v test_lab
for step in measured design bridge fronts review plot; do
    artifact="$step.json"
    if [[ $step == plot ]]; then artifact=scan.svg; fi
    "$py" -B "$step.py" | cmp "evidence/$artifact" -
    printf '%s reproduced byte-for-byte\n' "$step"
done
