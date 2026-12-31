# OscInt numerical experiments

These are research tools and reproducibility records. The checks run independently of the Lean replay and cannot issue a numerical certificate under the [checker contract](../docs/contract/certificate-v0.md). The studies below were developed with AI assistance. They have internal cross-checks and await independent review.

| I want to… | Start here | Keep in mind |
|---|---|---|
| Choose detector settings under uncertain calibration | [Detector planner](detector-planner/README.md) · [Independent checks](detector-planner/REPLAY.txt) | The conditional error bounds assume a fixed instrument. The published waveguide data violate some model envelopes. |
| Fit periods, compare rival curves, choose observation dates or screen measurements | [OscInt Field](oscint-field/README.md) · [Results and controls](oscint-field/notes/RESULTS.md) · [Uncertain amplitudes and a missing reading](oscint-field/notes/GAINS.md) | The three-setting result distinguishes two fixed curves under bounded errors. Both can miss the observations. |
| Check a modulator bias sweep or evaluate a two-harmonic quantum walk | [Sidebands and fronts](sideband-fronts/README.md) · [Measured data](sideband-fronts/SOURCES.md) | Calibration assumptions matter. An inconclusive bias test cannot validate the apparatus. |
| Plan a phase average with retries or check a resonance scan | [Phase mean](phase-mean/README.md) · [Error and consistency tests](phase-mean/BOUND.md) | The power mixture and phase grid must stay fixed. A nonempty interval alone cannot validate a scan. |
| Choose a uniform panel count for an oscillatory integral | [Linear Filon planner](filon/README.md) · [Error bound](filon/BOUND.md) | The phase derivative must be monotone and bounded away from zero. Include error in the weighted integrals. |
| Evaluate an odd-order front with up to eight harmonics | [Flat fronts](flat-front/README.md) | The quadrature count is uniform in scale in the stated window. Hopping phases and detunings are restricted. |
| Enclose a signed-time line amplitude or test a Fourier sample budget | [Ring lab](ring-lab/README.md) | The ring is a quadrature grid. The returned intervals include its alias error. |
| Compute a sparse lattice amplitude and probability in one to three dimensions | [Sparse hopping series](ring-lab/README.md#sparse-hopping-series-on-the-infinite-lattice) | Exact rational inputs on an infinite lattice. At most one free order at nonzero time. |
| Bound a discrete Hadamard walk at every time | [Hadamard walk](hadamard/README.md) | The [sharp scalar bound](hadamard/SHARP.md) and [optimal entry constant](hadamard/ENTRY.md) use a contour argument and an exact finite check. |
| Search for a triangular lattice signal or bound its global peak | [Triangular detector band](triangular-band/README.md) | The finite enclosures and the asymptotic paper argument have separate assumptions. |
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

## Check the measurement plans with Python alone

From the repository root, run `python3.14 -I experiments/check_windows.py`. This [standalone check](check_windows.py) reads exported predictions and observations. It checks all five full-grid thresholds against the corresponding strongest triples, then verifies four minimum spans and whether each curve can explain the selected observations. It treats the exported curves as fixed. Replay the studies below to check how those curves were fitted.

The check represents an affine drift by its heights at both ends of a window. Each allowable residual cuts out a strip in this plane. It clips a polygon using exact fractions, keeping boundary points. At a positive minimum error allowance the intersection must be nonempty and have zero area. Any smaller feasible allowance would give strictly positive slack in every strip at the reported minimum, hence a region of positive area. Conversely, an interior point would allow a small decrease because there are only finitely many strips with positive scales.

To check the minimum span, the script tests the proposed triple for separation. For each possible starting point it then fits a common drift to **all** rows strictly inside that span, including the starting point. Every shorter selection is contained in one of these blocks. The fitted line witnesses overlap on each such selection. This argument needs neither the planner's search nor a count of the possible triples.

Run `python3.14 -B experiments/test_check_windows.py -v` for the [adversarial checks](test_check_windows.py). They compare polygon clipping with exact enumeration on 500 seeded grids, then alter copies of the archived evidence. The tests include changes of just $10^{-24}$ to reported bounds and span.

## Budget for a missed phase reading

From the repository root, try this synthetic plan for a fixed positive mixture of resonance profiles.

```sh
python3.14 -IBS experiments/phase-mean/phase.py plan 1/2 0 1 8/17
```

The arguments bound the round-trip field magnitude at 1/2, assume zero reading error, allow one immediately flagged loss and set a relative error target of 8/17. Retry a lost reading at the same phase before advancing. Two readings half a turn apart then take at most **three attempts**. The ordinary mean on an equally spaced grid needs up to **four attempts** for the same guarantee.

The target holds for the exact estimate. Rounding can break it at equality. See the [worked scan](phase-mean/README.md#try-a-plan-and-a-scan) for the `ratio` command and a control that rejects incompatible readings.

## Replay the numerical studies

Start at the repository root on Linux with Python 3.14, Bash and GNU coreutils. The sideband requirements include the other studies' numerical dependencies and the spreadsheet reader. The replay imports the local Python checker directly. The virtual environment can be provisioned from an index or a local wheel cache.

```sh
python3.14 -m venv .venv-research
. .venv-research/bin/activate
python -m pip install -r experiments/sideband-fronts/requirements.txt
make research-check
```

The target runs offline, sequentially and at low priority. It checks hashes, exercises failure cases, compares deterministic output bytes and recomputes summaries from historical timing records. It never refreshes the reference outputs or benchmarks the current machine. A byte mismatch deserves inspection, particularly if your platform, BLAS implementation or dependency versions differ. The exact data sources and limitations are in each study. The linked [licensing note](../LICENSES/LicenseRef-ScientificData.txt) covers the public scientific records. The optical workbooks have [separate attribution](sideband-fronts/SOURCES.md).

For the field study alone, run `python -B experiments/field_replay.py` from the repository root. The [driver](field_replay.py) stages two temporary copies. In the first it restores the original `rational.py` and `kernels.py` by undoing the interval power change in `dc06627` and the LS-D division change in `c34b676`. It checks both source hashes before and after restoration. The second copy uses the current sources and updates both module digests and the enclosing checksum in that copy. Both manifest roots are pinned.

The same verifier must reproduce the archived outputs twice. Running `oscint-field/verify.py` directly still requires the original modules and rejects this checkout. Field fits exercise the Bessel kernel. The interval power and LS-D division optimizations have separate checker tests.

The replay includes the gain sweep and the independent rational checks of the archived detector decisions. The [full detector replay](detector-planner/REPLAY.txt) additionally needs the original workbook, plotting software and Lean tools. Run it separately to regenerate the campaign, measured comparison and proof export.

The existing [quantum walk study](ctqw-chain/), [convention checks](convention/) and [positive-comparison drafts](pcw/) have their own scope and are outside this target.
