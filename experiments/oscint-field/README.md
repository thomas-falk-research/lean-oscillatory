# OscInt Field · experimental scientific workflows

12 December 2026 · [Measured outcomes](notes/RESULTS.md) · [Mathematics](notes/MATH.md) · [Inputs and prior art](notes/SOURCES.md) · [Manifest](SHA256SUMS)

Fit harmonic models, check the whole specified frequency band, compare proposed measurements and test new observations. Four offline commands work on user files. This experimental companion imports the OscInt rational Bessel kernel from the repository’s [Python package](../../python/README.md). The Lean statements and certificate contract are unchanged. The new computations have no Lean certificate or outside peer review.

| Lab question | Entry point | Example output |
|---|---|---|
| Did the search miss a better period between bins? | `oscint-field fit` and `check` | [One free period in velocity data](evidence/peg/report.json), [two in pressure data](evidence/enso/report.json) |
| What does the fitted curve predict at new coordinates? | `oscint-field predict` | [Water level model evaluations](evidence/future.csv) |
| Where can two curves be distinguished despite offset and drift? | `oscint-design` | [Proposed measurement sets](evidence/windows.json) |
| Which measured or modeled settings meet all optical limits? | `oscint-screen` | [Sideband decisions](evidence/screens.json) |
| How well does a local model transfer to other gauges? | `oscint-tide` | [24-hour output](evidence/day.csv), [three-site assessment](evidence/stations.json) |

## Run locally

For an immediate demonstration, run the exact planner from this directory. The planner and optical screen use only the Python standard library. The other tools require the numerical dependencies.

```sh
python3.14 -B -m oscint_field.design evidence/peg-rival.csv --radius 20 --shortest \
    --observations evidence/peg-rival-short.csv
```

To install all four commands in a new virtual environment, start at the repository root. Supply both local projects together so pip can resolve the unpublished checker from this checkout. Only third-party dependencies and build tools need an index or cached wheels.

```sh
python3.14 -m venv .venv-field
. .venv-field/bin/activate
python -m pip install ./python ./experiments/oscint-field
python -m pip check
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
cd experiments/oscint-field
nice -n 19 python -B -u verify.py
```

The remaining recipes run from this directory with the environment active. Use [the combined replay](../README.md) to include the optical and lattice studies. The numerical replay runs offline.

## From two fits to a measurement plan

Choose the axis, reference frame, units and period ranges before fitting. Fit each training record using the instructions below or reuse these two archived reports. The [candidate grid](examples/peg-candidates.csv) contains Julian dates only. The first command checks both reports and emits a grid of predicted values at those dates. The planner reads that grid. Only the last command evaluates the three measured velocities.

```sh
out=$(mktemp -d)
oscint-field grid examples/peg.json examples/peg.csv evidence/peg \
    examples/rival.json examples/peg.csv evidence/rival \
    examples/peg-candidates.csv --roundoff 5e-12 > "$out/candidates.csv"
oscint-design "$out/candidates.csv" --radius 20 --shortest
oscint-design "$out/candidates.csv" --radius 20 --shortest \
    --observations evidence/peg-rival-short.csv
```

For live planning, supply new, available coordinates in an increasing one-column `axis` CSV and keep future responses separate. The model files may include previously evaluated test rows, which are checked during replay but excluded from estimation. The exporter requires identical unit labels. Check that the time reference, calibration and physical meaning agree as well. At each setting the exported center must be within `--roundoff` of every value in its numerical enclosure. Otherwise the command fails without emitting grid rows. The combined `base` column is twice that per-curve bound and `scale` is one. Additional physical uncertainty must be budgeted separately. Treat an exit other than zero as a reason to stop before using the exported file.


## Compare candidate measurements

![Three dates at the limits of the velocity difference after affine adjustment](evidence/field.svg)

In a retrospective test, allowing a different offset and slope for each curve, three of 46 available dates preserve the full-grid discrimination threshold. The strongest triple spans 652 days. The shortest qualifying triple at an illustrative 20 m/s individual error allowance spans **2.910081 days**. The rule only compares the two specified templates. A closer rival gave an example where **neither** template fitted the chosen data within the assumed tolerance.

```sh
oscint-design evidence/peg-rival.csv --radius 20 --shortest
oscint-design evidence/peg-rival.csv --radius 20 --shortest --observations evidence/peg-rival-short.csv
oscint-design evidence/peg-literature.csv --radius 2 --shortest --observations evidence/peg-literature-short.csv
```

Supply `axis,first,second,base,scale` in increasing order for available settings only. The first two curves must be frozen before examining new observations. Each model gets an arbitrary affine drift plus per-row absolute error `base/2 + radius * scale`. Choose `base=0,scale=1` for uniform absolute error. Include template error, timing effects and sensor error in any hard budget. A standard deviation alone is not a hard bound.

* `axis` and `indices` give a strongest triple and zero-based row indices. `threshold` is exact. The two sets are disjoint **strictly below** it. At equality the returned affine line demonstrates possible overlap. A zero threshold means no separation even at zero additional allowance.
* `--shortest` reports a second design minimizing coordinate span at the stated radius. Up to 512 rows for this mode, 20,000 otherwise. A working set above 96 rows fails explicitly. No scheduling constraints beyond the supplied grid.
* `--observations` takes `axis,value`, an ordered subset of at least three rows matching exact coordinates. Compare `observations.subset_threshold` with the requested radius. Each model gets its own minimum compatible radius and fitted drift. Both can fail. The exit code reports **full-grid** separation, independent of the actual outcomes. Code 2 means no separation at the requested bound, 3 an input or solver error. Argument parsing can also exit 2 with diagnostics.

## Fit and reuse a model

```sh
oscint-field fit examples/peg.json examples/peg.csv my-fit --guard 1/4
oscint-field check examples/peg.json examples/peg.csv my-fit
oscint-field predict examples/tide.json examples/tide.csv evidence/tide examples/future.csv
oscint-field fit examples/enso.json examples/enso.csv my-two-period-fit --guard 1/4
```

Use a fresh output directory for each fit. For personal data copy an [example config](examples/tide.json) and supply a CSV like [this small sweep](examples/optics.csv). Headers must be exactly `axis,value,sigma,role`, axis strictly increasing, sigma positive and role `train` or `test`. All rows may be training. Only training data enter estimation. Sigma sets relative inverse-variance weights, use 1 for equal weights. Test scores are unweighted. Numbers can be decimals or signed fractions. Quote noninteger JSON numbers to preserve input precision. Keep units consistent.

Include one or two closed, positive, disjoint increasing `period_bands`, up to five distinct `fixed_periods` outside them, `axis_unit`, `value_unit` and a normalized objective `gap` in [1e-14,1e-2]. A gap of 1e-9 was used here. Large searches have limits of 20,000 rows, 2,000 cycles of width per band over the training span and 60,000 proposal grid points. `--budget` defaults to 60,000 boxes per cover. Near-rank loss, extreme scaling or weak proposals can prevent a result. Use the same input and configuration for replay, including held-out observations. Supply new prediction coordinates separately as a single `axis` column.

* `isolated` means both numerical paths isolate a unique global optimum in the declared bands, subject to the argument and implementation. `bounded` gives objective and possible period intervals only. `unresolved` gives no such assurance. Only isolated fits emit model rows. A guard may separately be unresolved. Exit 0 requires isolation and any requested guard to separate. Exit 2 flags an inconclusive fit or guard. Input and verification errors use 3.
* `--guard 1/4` checks how much the training responses can change in weighted RMS while keeping every optimizing frequency within a quarter cycle per training span of the original witness. Use the exact strict limit in the report. This does not bound future measurement errors.
* `report.json` stores rational witnesses, band bounds, retained boxes, root enclosures, center and units. Coefficients are intercept and then cosine/sine pairs at that center, fixed lines first. `metrics.json` gives conventional fit diagnostics. `rows.csv` has observed minus modeled residuals. Summary bias uses modeled minus observed. `numeric_enclosure` quantifies numerical uncertainty in the model only. Midpoint CSV columns are rounded separately and can fall just outside the last displayed digits of that ball.

## Screen five optical power channels

```sh
oscint-screen evidence/lines-fit.csv --radius .002 --min-useful .10 --max-gap .06 --max-other .05
oscint-screen evidence/lines-fit.csv --radius .014 --min-useful .10 --max-gap .06 --max-other .05
```

Use `axis,carrier,plus1,minus1,plus2,minus2`, a common normalization and fractions in [0,1]. Each line varies independently by ±radius, clipped to [0,1]. Require a minimum for each useful line, a maximum absolute difference between carrier and +1, and an upper bound on the **sum of the other three measured lines**. The result is inside for every point in the box, excluded when none qualify, uncertain otherwise. No power conservation constraint is assumed. The second command intentionally exits 2 because no setting is guaranteed. These are sensitivity scenarios from a single sweep. No hardware commands are issued.

## Run a day-ahead gauge baseline

```sh
oscint-tide data/stations/9414290.csv data/stations/9414290.json 2025-09-11
oscint-tide data/stations/9447130.csv data/stations/9447130.json 2025-09-11
```

Provide matching verified NOAA `hourly_height` CSV in metres, GMT, MLLW and metric `harcon.json` for the same station. Verify these metadata at download. The CSV cannot enforce the station, time zone, units or datum. [Request examples](data/urls.json) show the options. Uses the prior 60 days with at least 95% qualifying hours, no missing preceding-day hour and zero I and L flags on used values. Column `all` fits positive-amplitude lines above 2 degrees/hour, `five` uses five major lines and `_adjusted` adds the previous day's mean residual. Standard output is CSV of 24 hourly levels from midnight UTC. This uses finalized historical observations. Research only. No navigation or warning use.

## Audit

[verify.py](verify.py) checks file hashes, compares imported kernel sources against the pinned checkout, runs tests, converts raw inputs, refits all five band problems including the secondary 51 Peg band, replays both enclosures, and regenerates all evidence tables and the figure. It writes temporary files outside the packet. It also runs the original forecast scripts and checks the fit-to-grid workflow against the separately constructed templates. [Earlier plans](notes/PLAN.md) and hash lists record the sequence. For `forward.sha256` and `stations.sha256` the verifier prefers the original pre-formatting sources under `notes/frozen`. Other paths are relative to the packet root. Local hashes check integrity and have no trusted external timestamp.

The recorded environment was Linux x86-64, Python 3.14.4, NumPy 2.5.5, SciPy 1.18.1, python-flint 0.9.0 with FLINT 3.6.0 and setuptools 84.2.1 to build the wheel. The single-thread option passed through SciPy to HiGHS may emit an OptimizeWarning. Reproducibility checks intentionally compare archived files byte for byte. Different math libraries or processor dispatch can change floating-point outputs. The individual `check` command recomputes from rational witnesses, compares the report and row data exactly and allows a tolerance of $10^{-9}(1+|x|)$ on floating diagnostics. Check the [limitations](notes/RESULTS.md) before interpreting results.
