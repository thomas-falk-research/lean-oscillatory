# What held up on the archived measurements

12 December 2026 · [Instructions](../README.md) · [Derivations](MATH.md) · [Measurement provenance](SOURCES.md)

These are retrospective computations on public records. I chose the candidate bands, test splits and guard sizes. The [first protocol](PLAN.md) predates the four fits in this packet, with the published periods and the earlier optical analysis already known. The [next month](FORWARD.md) and [station transfer](STATIONS.md) protocols were written in sequence after earlier results. The short campaign, rival band and screening policy are exploratory follow-ups. No new observations were commissioned. All comparisons below keep failures.

## A practical choice of follow-up measurements

**51 Peg velocities.** Compare two curves learned from the earliest 210 points. One minimizes weighted residuals over 3–6 days, the other in the deliberately selected competing lobe 4.26–4.32 days. Their fitted periods are 4.23103221 and 4.29059162 days. For this comparison allow each curve an arbitrary offset and linear drift. The 46 remaining observation dates form the candidate grid. The planner gets the two curves and dates alone. We already knew the test outcomes when designing the experiment. No claim of prospective selection is warranted.

| Selection | Elapsed days | Strict separation below (m/s) | Minimum allowance for first curve (m/s) | For second (m/s) |
|---|---:|---:|---:|---:|
| [All 46](../evidence/peg-rival.csv) | 1,396.09 | 42.392 | 18.311 | 81.870 |
| [Strongest triple](../evidence/measured.csv) | 652.179 | 42.392 | 5.460 | 79.324 |
| [Shortest at 20 m/s](../evidence/peg-rival-short.csv) | 2.910081 | 30.939 | 12.145 | 49.733 |

The strongest triple preserves the **intersection threshold** of the two error sets. It need not preserve the quality of fit, information on other models or precision of estimated parameters. The shortest triple is on Julian dates 2451444.817917, 2451445.795995 and 2451447.727998 with velocities −39.1, −51.0 and 48.7 m/s. At the illustrative 20 m/s bound only the first curve can match those measurements with affine adjustment. That tolerance includes any unmodeled deviations. It is not a measured instrument limit. The dates are in the past and the window starts well after training.

[Full-grid designs](../evidence/designs.json) · [Shortest windows](../evidence/windows.json) · [Figure](../evidence/field.svg)

| Further pair, first versus second | Chosen allowance | Shortest span | Threshold on chosen triple | Minimum needed by first / second |
|---|---:|---:|---:|---:|
| 51 Peg fit versus published-period fit | 2 m/s | 2.034676 d | 2.3384 m/s | 7.960 / 3.283 m/s |
| SF five lines versus omitting M2 | 20 cm | 8 h | 21.394 cm | 11.84 / 54.63 cm |
| Optical carrier fit versus neighboring interpolation | 0.20 pp | 1.6 V | 0.256 pp | 0.085 / 0.597 pp |

The closer 51 Peg comparison **rejects both** at that allowance. For San Francisco, estimating versus locking M2 gives a full-grid threshold of only 0.696 cm, far smaller than either curve's minimum allowance on the whole 336-hour grid (24.10 and 23.66 cm). Removing M2 changes the answer substantially. The optical window spans bias settings, with a possible affine baseline in voltage. It says nothing about drift in clock time without a specified scan order. All plans assume exact axes and independent allowable error intervals per point.

The primary 51 Peg grid uses midpoint values from [the two ball regressions](../evidence/rival/report.json) rounded for export with $5\times10^{-12}$ m/s base allowance per curve checked against every exported numeric enclosure. Other comparisons take the exported decimal templates as given. [plans.py](../plans.py) gives minimum deviations from decimal centers, [windows.py](../windows.py) additionally credits the per-curve base allowance. They agree at displayed precision. Fraction strings are authoritative at a boundary. The minimum span checks visited 15,180 triples for each of the two velocity tests, 6,265,840 for water levels and 560 for optical calibration. All are deterministic counts. No timing comparison is implied.

## Which signal and how stable?

[All baseline scores and stress starts](../evidence/assessment.json) · [Definition of the guard](MATH.md)

| Target | Train / test | Fitted free periods | Conservative strict training perturbation limit | Main boxes visited, spectral / direct |
|---|---:|---|---:|---:|
| [51 Peg](../evidence/peg/report.json) | 210 / 46 | 4.23103221 d | 2.01805 m/s | 1,267 / 1,279 |
| [SF semidiurnal](../evidence/tide/report.json) | 1,440 / 336 | 12.41998064 h | 5.1078 cm | 139 / 127 |
| [Optical carrier](../evidence/optics/report.json) | 17 / 16 | 5.73969235 V | 1.4223 pp | 141 / 115 |
| [NIST ENSO](../evidence/enso/report.json) | 168 / 0 | 44.31108870, 26.88761444 months | 0.019796 source units | 2,403 / 2,647 |

For weighted RMS perturbations strictly below the tabulated limits, all optimizer frequencies stay within 0.25 cycles per training span of the original trial in each coordinate, within the prespecified bands and with fixed weights. Values rounded downward. This is a stability statement about training responses. Do not compare it directly with an error bound on new measurements or a confidence interval. The main cover gap was $10^{-9}$ of the weighted centered training sum of squares. Counts exclude guard passes and local contractions.

**Velocity prediction.** [Observed and predicted velocities](../evidence/peg-compare.csv). A sinusoid with a floating mean and semi-amplitude 55.75 m/s trained over 653.252 days on JD timestamps, using inverse variance weights, gives 13.261 m/s unweighted test RMSE. A constant gave 39.237 and a coarse grid winner at 4.219355 days gave 56.779. This deliberately coarse resolution used at most one cycle per span between grid points. A finer grid and local refinement were used for proposals, so the coarse comparison cannot isolate a benefit from interval checking. The published 4.230785-day period refitted on training gave 10.315 m/s. Its period draws on the historical record including test data. The first held-out velocity was 137.70 days after training. The last was 1,533.79 days later, enough for a relative phase change of −0.02118 cycles against the published period. Test bias was +9.253 m/s. A circular signal and one offset omit other possible systematics. [Sampled spectrum](../evidence/scan.csv) independently uses SciPy's weighted floating-mean Lomb–Scargle scan.

**Optical calibration.** [Five channels at each withheld setting](../evidence/optics-compare.csv). A static phase-dependent interference term motivates a sinusoid in bias. Fit the carrier period on alternate rows and use the same period for separate linear fits of the remaining channels. This is an empirical model of one sweep. Across 80 withheld powers the mean absolute errors were 0.2863 percentage points for the harmonic fit, **0.2442 for neighboring interpolation** and 1.0049 for the supplied theory curve. No negative predictions on these cells. A percentage point is 0.01 input power fraction.

Minimizing carrier versus +1 absolute imbalance picked 0.4 V. The observed pair there was 2.64% and 5.31%, leaving 14.67% in the other three measured lines. The supplied curve picked 4.8 V and missed the minimum imbalance by 1.446 pp. As an alternative design requirement, impose 10% minimum for each useful channel, imbalance at most 6 pp and measured other three totaling at most 5%. At assumed independent ±0.2 pp the predicted 4.4 and 4.8 V rows satisfy the full box. The maximum measured absolute error across the 80 withheld cells was **1.329 pp**, so 0.2 pp cannot be inferred from this calibration. At ±1.4 pp neither row is guaranteed and both remain possible. [Corner checks](../evidence/screens.json) cover all three input sets. Additional unmeasured sidebands, drift and repeatability remain unknown. No device action is justified.

**Atmospheric regression.** The NIST Easter Island–Darwin series has a fixed annual term and two searched periods on [34,72] and [19,32] months. The band-limited result gives RSS 788.5397866829114. After rotating the coefficients back to the original time origin all nine agree with the NIST table to $10^{-8}$ absolute. Both standard starts in an unconstrained nonlinear solver reproduced this RSS. Of nine additional starts, seven ended with higher RSS. Three settled near 957.64 within the chosen bands and four left them. This is a solver diagnostic on a known reference problem. No holdout or claim of climate predictability.

## Coastal transfer with stronger controls

**First split.** San Francisco heights beginning 1 June 2025 UTC. After 60 days, [14-day RMSE](../evidence/tide-compare.csv) was 10.793 cm estimating one period in [12.25,12.55] h with K1, O1, N2, S2 fixed. It was 10.811 cm with M2 locked to station speed, 43.716 cm without M2 and 61.277 cm repeating the final training day. The estimated fit's worst error was 26.73 cm.

**Next 28 days.** [Frozen curves](../evidence/frozen.csv) and [rolling scores](../evidence/rolling.json). The open-loop proposal curves and scoring code were hashed before obtaining the next 672 hourly responses, 14 August through 10 September. Adjust each curve at midnight by the preceding day's mean observed-minus-predicted error. The estimated fit then had 14.650 cm RMSE and the locked one 14.655 cm. The locked fit had lower daily MSE on 15 of 28 days and slightly lower MAE overall. These data offer little practical reason to estimate M2 solely for this forecast.

**Other stations and a later window.** [Nine methods and losses](../evidence/stations.json), [San Francisco](../evidence/9414290.csv), [Seattle](../evidence/9447130.csv), [The Battery](../evidence/8518750.csv). From 11 September through 8 October 2025, refit every midnight from 60 prior days and score the next 24 hours. All 84 station-days qualified, totaling 2,016 predictions per method. Entries are RMSE in cm. “Adjusted” uses the same preceding-day residual rule separately for each model.

| Method | San Francisco | Seattle | The Battery |
|---|---:|---:|---:|
| Repeat yesterday | 19.81 | 37.30 | 23.11 |
| Fixed five | 12.24 | 23.69 | 11.40 |
| Fixed five adjusted | 11.15 | 23.12 | 11.64 |
| Extended ordinary | 6.06 | 8.92 | 9.70 |
| Extended ordinary adjusted | 3.51 | 7.16 | 10.05 |
| Regularized | 6.82 | 9.28 | 9.93 |
| Regularized adjusted | 4.65 | 7.61 | 10.22 |
| NOAA harmonic prediction | 10.01 | 12.74 | 18.87 |
| NOAA harmonic prediction adjusted locally | 3.53 | 7.66 | 9.65 |

The extended models use 30, 31 and 32 fixed lines respectively with positive amplitude and speed above 2 degrees/hour. This stage uses ordinary floating-point fits directly and is separate from the interval frequency search. The proposed regularization lost to ordinary fitting at every site when adjusted. Applying the same recent-observation correction to the NOAA harmonic reference largely closed the San Francisco difference and beat the adjusted ordinary model at The Battery. The correction itself worsened unadjusted ordinary performance at The Battery. No method is selected on test outcomes.

The gauge series are finalized, the station constants may incorporate overlapping observations and the time windows are short and autocorrelated. These are historical harmonic baselines. They are unsuitable for navigation, warnings, flood assessment or any operational decision.

## Verification limits

The scripts and arguments were developed by a single AI assistant. Separate numerical implementations can share conceptual errors. The two covers use distinct basis evaluations, loading calculations, positive-definiteness tests and partitions. They share FLINT/Arb, problem definitions, traversal logic and core inequalities. The local iterations share a derivative implementation. The [independent calculation](../independent.py) uses a separate parser and pivoted QR with a different origin and column layout. It cross-checks predictions, not the global theorem. [Tests](../tests/) include rank loss, aliases, a band edge, zero residual, shifted axes, nonuniform errors, failed solver budgets, altered files, future measurements, and an intentionally truncated moment polynomial. A zero-residual case exposed an overly strict stopping comparison. An endpoint check prompted tighter Bessel coefficient enclosures. Both were fixed before this replay. No outside peer review or formal kernel check has been obtained.
