# OscInt numerical experiments

These are research tools and reproducibility records. The checks run independently of the Lean replay and cannot issue a numerical certificate under the [checker contract](../docs/contract/certificate-v0.md). The studies below were developed with AI assistance. They have internal cross-checks and await independent review.

| I want to… | Start here | Keep in mind |
|---|---|---|
| Fit periods, compare rival curves, choose observation dates or screen measurements | [OscInt Field](oscint-field/README.md) · [Results and controls](oscint-field/notes/RESULTS.md) | The three-setting result distinguishes two fixed curves under bounded errors. Both can miss the observations. |
| Check a modulator bias sweep or evaluate a two-harmonic quantum walk | [Sidebands and fronts](sideband-fronts/README.md) · [Measured data](sideband-fronts/SOURCES.md) | Calibration assumptions matter. An inconclusive bias test cannot validate the apparatus. |
| Bound a lattice response at a fractional frequency or an integer site | [Real lattice peak](real-lattice-peak/README.md) · [Derivation](real-lattice-peak/PROOF.md) | The integration endpoints matter between integer modes. |
| Choose a sampling grid and evaluate finite-record effects | [Envelope lab](envelope-lab/README.md) · [Benchmark](envelope-lab/BENCHMARK.md) | The grid criterion is asymptotic. The timing comparisons came from a shared machine. |

## Run one example without installing dependencies

From the repository root, evaluate a retrospective measurement plan using archived predictions. The times are in Julian days and 20 m/s is an illustrative total error allowance per curve. The shortest qualifying triple spans 2.910081 days on this grid. The output also gives the three original dates, contrast weights and the minimum tolerances required by the measured velocities.

```sh
cd experiments/oscint-field
python3.14 -B -m oscint_field.design evidence/peg-rival.csv --radius 20 --shortest \
    --observations evidence/peg-rival-short.csv
```

To generate a new grid from two verified fits see the [full workflow](oscint-field/README.md#from-two-fits-to-a-measurement-plan). Check [the error model](oscint-field/notes/MATH.md) before substituting a sensor tolerance. A standard deviation by itself cannot justify a deterministic bound.

## Replay the four studies

Start at the repository root on Linux with Python 3.14, Bash and GNU coreutils. The sideband requirements include the other studies' numerical dependencies and the spreadsheet reader. The replay imports the local Python checker directly. The virtual environment can be provisioned from an index or a local wheel cache.

```sh
python3.14 -m venv .venv-research
. .venv-research/bin/activate
python -m pip install -r experiments/sideband-fronts/requirements.txt
make research-check
```

The target runs offline, sequentially and at low priority. It checks hashes, exercises failure cases, compares deterministic output bytes and recomputes summaries from historical timing records. It never refreshes the reference outputs or benchmarks the current machine. A byte mismatch deserves inspection, particularly if your platform, BLAS implementation or dependency versions differ. The exact data sources and limitations are in each study. The linked [licensing note](../LICENSES/LicenseRef-ScientificData.txt) covers the public scientific records. The optical workbooks have [separate attribution](sideband-fronts/SOURCES.md).

The existing [quantum walk study](ctqw-chain/), [convention checks](convention/) and [positive-comparison drafts](pcw/) have their own scope and are outside this target.
