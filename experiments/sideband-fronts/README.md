# Choosing optical sidebands and computing quantum fronts

Local research experiment • 11 December 2026 • [Methods](METHODS.md) · [Data and prior art](SOURCES.md) · [Replay](REPLAY.md)

**Start the upper-sideband scan at 0.367 Vπ rms on the published grid. Keep the adjacent points and a full spectral measurement.** The ideal model and the experiment pick the same row. The simpler rule of using the grid point nearest the paper's 0.36 Vπ also picks it. The model misses a carrier reading by 3.85 percentage points, and plausible control variation makes its ranking ambiguous. No reduction in actual instrument time has been demonstrated.

## Try it locally

Use an isolated Python environment with the [requirements](requirements.txt) installed. The launcher uses the active Python or the interpreter specified in `PYTHON`. Run from this directory. The [replay guide](REPLAY.md) covers the measured inputs and cross-checks.

```bash
bash local.sh drive
bash local.sh drive --csv examples/grid.csv --minimum 0.29 --pm-radius 0.005
bash local.sh bias --csv examples/bias.csv --epsilon 0.0019
bash local.sh bias --csv examples/bias.csv --epsilon 0.002
bash local.sh walk 131072 -16384 98304 --cap 57
bash local.sh walk 131072 -16384 98304 --route real --cap 57
```

- **drive** ranks PM settings by the lower bound on +1 power, breaking ties in file order. The default grid is Fig. 5a. A CSV has one column named `pm_vpi`. Use RMS voltage divided by the calibrated half-wave voltage at the drive frequency. `--beta` is the MZM index in radians before splitting (default 0.98), `--bias-pi` the differential bias divided by π (default 1/2), and `--harmonic` the fixed signed common second-harmonic phase index in radians (default 0). The default minimum is 0.28 of insertion-loss-corrected input. A result with `separated=false` leaves the identity of the best setting open. Nominal five-line predictions exclude calibration uncertainty. The +1 boxes include it.
- **Uncertainty** uses hard absolute radii. `--pm-radius` has the units of the grid. `--beta-radius`, `--bias-radius` and `--rf-radius` are radians, including bias error even though nominal bias is entered in units of π. Defaults are zero. With radii 0.002, 0.01, 0.01 and 0.01 respectively, the selected +1 interval is [0.28191, 0.29826] rounded outwards. A target of 0.29 is unresolved. These are illustrative boxes. The measurements do not establish them.
- **bias** tests a necessary identity for two fixed, single-frequency arms under a bias sweep. Use the header in [examples/bias.csv](examples/bias.csv) and normalized power fractions. A contradiction at the supplied hard tolerance requires checking the calibration and assumptions. An inconclusive result does not validate the model. This diagnostic is inapplicable to the proposed two-tone waveform.
- **walk** evaluates the signed real amplitude and probability on the infinite lattice. The arguments are the time-integrated first and second sine indices and integer displacement. `--cap` limits paired-node evaluations. The last example deliberately reports a resource limit. It says nothing about physical reachability.
- Use up to 128 distinct settings in ordinary decimal or rational notation. Exit 0 means a completed analysis, including inconclusive results. Read the decision. Exit 2 can indicate a node limit or CLI syntax error and 3 invalid data. No command controls a device or issues an OscInt certificate.

## Measurements versus calculations

The [Strathclyde experiment](https://doi.org/10.15129/613fa5fb-54a5-48c9-b249-81045dc2f92f) sends a carrier through a phase modulator (PM) and Mach–Zehnder modulator (MZM). The task is to maximize the first upper sideband (+1) over 11 measured PM settings. The numbers below are fractions of input corrected for insertion loss. A percentage point (pp) is 0.01 of that input. Regret is the largest observed +1 power minus the observed value at the chosen setting.

| Rule | Chosen rms / Vπ | Regret (pp) | Mean absolute error over 55 cells (pp) | Worst error (pp) |
|---|---:|---:|---:|---:|
| First available | 0.04502 | 18.670 | — | — |
| Nearest to published 0.36 | 0.36688 | 0 | — | — |
| PM alone, MZM omitted | 0.40514 | 0.769 | 11.751 | 63.666 |
| Tabulated model interpolated on voltage | 0.36688 | 0 | 0.618 | 3.727 |
| Frozen two-arm calculation | 0.36688 | 0 | 1.018 | 3.855 |
| Deliberate swap of sideband signs | 0.40514 | 0.769 | 9.937 | 25.986 |

The observed +1 maximum is **0.283311** versus **0.290180** predicted. The choice meets the one-point regret criterion. Even the swapped-sign control meets it. The five-line test distinguishes those cases. The full-array three-point criterion failed at 0.04502 Vπ (carrier 0.34349 measured, 0.38204 predicted). The supplied curve is more accurate on average. Its column L is labelled modulation index, yet interpreted literally in radians it covers only 2/11 rows with a worst error of 28.90 pp. Treating it as the voltage coordinate covers all 11. That comparison is an interpretation, independent of the frozen calculation.

![Measured optical powers and residuals](evidence/scan.svg)

The separately tabulated Fig. 5b spectral peaks agree with Fig. 5a to 0.15 dB on the carrier and the two stronger non-reference sidebands after normalizing to +1. For −2 the peak is −16.35 dB against −22.00 dB from the power table. A maximum in a noisy window and a fitted line height can differ substantially. No noise subtraction or independent acquisition is assumed. Require a fitted repeat and background trace before quoting weak-line suppression.

### An eight-reading check for bias drift

In the 33-setting Fig. 3a scan, fixed two-arm sinusoidal modulation forces the two signed power differences (+1 minus −1 and +2 minus −2) to stay on one line through the origin. Unknown common throughput and an arbitrary voltage-to-phase response cancel. At **2.4 V and 4.2 V**, the eight sideband readings alone require at least **0.194256 pp** absolute movement in some cell to satisfy this relaxed identity. These two rows attain the same threshold as all 33. At 0.19 pp the exact test rejects. At 0.20 pp it becomes inconclusive. The underlying error tolerance is not known. This result cannot separate asymmetric readout, additional harmonics, changing arm parameters and measurement noise. The tabulated bias model itself misses 9/33 settings at the three-point limit, with a worst error of 7.49 pp.

**Next measurement.** Repeat those two voltages in counterbalanced order at fixed RF settings. Record all five fitted lines, matched dark windows, input monitor, line-dependent response and an independent bias reference. Resolve joint per-line uncertainty below 0.194 pp before treating the inconsistency as physical. Repeat on another day and reserve it for evaluation. This takes precedence over omitting any spectral measurements.

## Can one more harmonic improve a balanced pair?

This is a new **model design**, separate from selecting the strongest +1 line. At the same nominal MZM setting, score S is four times the weaker of the carrier and +1 input powers. S=1 means both lines carry 25% of corrected input at quadrature. The common PM has a phase RMS cap of 1.1 rad.

| Waveform or bound | S |
|---|---:|
| Single sine at index 0.943194 rad | 0.9405688 |
| Upper bound over all single-tone amplitudes and phases within cap | ≤ 0.9449610 |
| Two sines at indices 0.981137 and −0.310953 rad | 0.9815555 |
| Same two sines, lower bound under six simultaneous error limits | ≥ 0.9491507 |
| Any common phase, allowing an ideal phase discontinuity and no RMS cap | ≤ 0.9954461 |

The proposed second drive trades bandwidth and higher phase RMS (0.728 vs 0.667 rad for the listed single sine) for balanced output. The global single-tone upper bound uses 1,357 interval boxes. The two-tone lower bound covers 64 boxes with PM amplitude error ±0.002 Vπ and ±0.01 rad for each of five other errors detailed in [Methods](METHODS.md). Under those assumptions the two-tone worst-case score exceeds even the ideal single-tone ceiling. A one-box calculation gave only 0.9413 and would not establish this. Real error correlations, harmonics and frequency response need measurement.

**Hardware limit.** The paper's 6.2 GHz setting needs a 12.4 GHz second tone, above the reported 10 GHz bandwidth. Test with characterized wider-band hardware or a lower fundamental if different line spacing is acceptable. Keep the RMS cap, log actual RF power and compare all unwanted lines. Abandon the design advantage if measured score intervals overlap. No experimental validation of this waveform is claimed.

## Quantum-walk fronts

This experiment isolates two harmonics, not a general fast path for every hopping. At b=−a/8 two saddles coalesce. A contour shift damps nodes away from the critical point. An explicit error bound then permits discarding most of the grid. The [finite calculation](METHODS.md) gives a sufficient **57 paired evaluations** at width 10⁻¹² throughout a specified detuning window in exact arithmetic. The implementation rechecks both error terms and final width using Arb. Bit cost and setup are separate.

| Withheld a | Phase order | Displacement | Real / shifted evaluations | Reduction | Median real / shifted ms |
|---:|---:|---:|---:|---:|---:|
| 32,768 | 3 | 32,768 | 32,934 / 18 | 1,830× | 74.25 / 0.423 |
| 32,768 | 5 | 24,576 | 32,977 / 23 | 1,434× | 75.52 / 0.207 |
| 131,072 | 3 | 131,072 | 131,334 / 18 | 7,296× | 293.56 / 0.446 |
| 131,072 | 5 | 98,304 | 131,403 / 23 | 5,713× | 306.72 / 0.262 |

All 12 comparisons and 24 further detuning/rounding checks agree at width ≤10⁻¹². The six fifth-order comparisons also agree with independent midpoint sums using a Taylor error bound. At the largest withheld point the fifth-order amplitude is in [0.055097638704202055, 0.055097638704326859]. Over the six scales the paired count fell from 25 to 23 while the full shifted grid grew from 90 to 362. Holding the last development count of 23 predicts both withheld counts exactly. Extrapolating it by a^(1/5), a^(1/3) or linearly over the last factor 16 would predict 40, 58 or 368. The scaled amplitude at the largest size is 0.581614 versus the limiting 0.581287. The ordinary cubic front gives 0.447307318 versus 0.447307318. The scaling exponents are established prior art. The tests concern finite accuracy and work. These are shared-host kernel timings with three repeats, no claim of a speed record or comparison to every specialized Bessel routine.

### A failure in the earlier positive-time prototype

At time −1, displacement +1, the earlier B4 ring script selected five nodes for the USER-SIM-1 stencil. Its radius was about 2.62×10⁻¹⁵, yet its complex error exceeds 0.05. It used signed time in an exponential growth bound. Positive-time runs do not expose this. The [reconstruction](review.py) checks |time| in that bound while preserving the original phase. The new walk calculation instead handles signs by exact reflections. Six calls through the existing OscInt workflow agree numerically, including negative time. All six correctly retain the public **UNRESOLVED** verdict because hop-entry is gated.

Read [Replay](REPLAY.md) for environments, controls, failures and limitations. No Lean statement, proof, public certificate contract or checker has been changed.
