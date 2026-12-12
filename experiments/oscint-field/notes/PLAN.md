# Tests chosen before fitting

12 December 2026, Europe/Berlin. Local development. The archived records,
periods reported in papers, first rows, station metadata, example timestamps
and the earlier Strathclyde analysis are known. These are retrospective tests.
No genuine blind or independent investigator is involved. Keep the forecast
partitions out of training. Preserve failures and score every held-out row.
Make the raw input hashes stable before fitting. First check the previous
packet and the original optical workbooks. Use one low priority worker.

* 51 Peg, Butler et al. JD sorted, train first 210 of 256 measurements.
  One floating-mean sinusoid, inverse variance weights, period 3 to 6 days.
  Compare held-out m/s RMSE with a training weighted mean, the best coarse
  one-cycle-per-span grid and a fixed 4.230785 d published period fit.
  That published value had access to the record and is a reference.
  Report the best and a competing lobe, the time gap and phase accumulation.
* San Francisco 9414290 hourly verified MLLW heights in UTC. 60 days from
  2025-06-01 for training then all 14 remaining days. Estimate an M2-like
  period inside 12.25 to 12.55 h with fixed K1 O1 N2 S2 from NOAA metadata.
  Compare with the same model with M2 locked to NOAA speed, the other four
  alone and a seasonal replay of the last observed 24 hours. Report RMSE
  in metres and the largest error. Flag missing samples or quality issues.
  No navigation, warnings, flood or operational use.
* Strathclyde Fig 3a. Train zero-based even rows of the 33-position bias sweep
  and test interleaved odd rows. Fit one bias period in 4 to 10 V on the
  carrier. Use that period to fit separate linear coefficients on all five
  channels. Compare withheld power errors to adjacent interpolation and
  the published curve. Rank withheld settings for carrier/+1 balance using
  absolute difference with lower excluded power as a tie break. Report
  power in the other three lines, negative fitted values and wrong rankings.
  This is calibration interpolation within one old sweep. No voltage command.
* NIST ENSO. Use all 168 values to reproduce the nine-parameter regression
  with fixed annual cycle. Compare global weighted residual over periods
  [34,72] and [19,32] months with the published reference. No forecast
  or inference of physical stationarity. Independently solve the original
  regression. Challenge an unconstrained local solver from other starts.

Require a replayable global objective enclosure within each declared band,
or explicitly flag it unresolved. Compare with direct real-space least
squares at the proposed frequencies. Keep optimization precision separate
from model and measurement error. Exercise deliberate aliases, exact boundary
optima, rank loss, poor witnesses, invalid weights, malformed data and
tampered results. Compare more than one numerical representation and split
pattern on real data. Measured predictive value is allowed to be negative.
Do not infer a runtime record or physical discovery from these tests.
