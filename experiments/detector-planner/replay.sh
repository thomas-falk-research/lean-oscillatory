#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0

set -euo pipefail
cd "$(dirname "$0")"
flint_py=${FLINT_PYTHON:-python3}
analysis_py=${ANALYSIS_PYTHON:?supply Python with NumPy, openpyxl and ReportLab}
book=${WAVEGUIDE_BOOK:?supply the Figshare v3 raw_data.xlsx}
workers=${PLACEMENT_WORKERS:-20}
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
sha256sum --quiet -c MANIFEST.sha256
"$flint_py" -B test_archive.py
dest=$(mktemp -d)
trap 'rm -rf -- "$dest"' EXIT
"$flint_py" campaign.py "$dest" --workers "$workers"
"$analysis_py" challenge.py "$dest" --workers "$workers"
"$flint_py" controls.py "$dest/controls.json"
"$analysis_py" published.py "$book" "$dest/published.json" --flint-python "$flint_py"
"$analysis_py" plot_residuals.py "$dest/published.json" "$dest/array-residuals.png"
for name in campaign.jsonl campaign-summary.json challenge.json controls.json published.json array-residuals.png; do
    cmp "evidence/$name" "$dest/$name"
done
for request in examples/*.json; do
    "$flint_py" planner.py "$request" > "$dest/report.json"
    "$flint_py" verify.py "$request" "$dest/report.json" > "$dest/verified.json"
done
"$flint_py" planner.py examples/contrast.json --counts 60 60 > "$dest/classified.json"
"$flint_py" -c 'import json,sys; sys.exit(0 if json.load(open(sys.argv[1]))["observed_label"]=="A" else 1)' "$dest/classified.json"
bash check-lean.sh "$dest/proof"
for name in axioms.txt export.sha256; do
    cmp "evidence/$name" "$dest/proof/$name"
done
echo "Deterministic outputs, worked requests and proof export match."
