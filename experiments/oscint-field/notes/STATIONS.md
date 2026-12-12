# Transfer test after San Francisco

12 December 2026. Preserve the earlier five-line results. The hypothesis
is that explicitly representing nearby unresolved constituents with
regularized amplitudes may improve on estimating a single M2-like line.
Compare with a stronger external reference. No proposal to replace an
operational product.

Choose San Francisco 9414290 (development site), Seattle 9447130 and The
Battery 8518750. Use verified hourly UTC MLLW heights in metres and the
NOAA station harmonic constants. Evaluate 28 UTC days beginning 2025-09-11
after 60 days of history. Only the earlier San Francisco history and that
station's constants have been observed in this analysis. The initial code
and these rules will be hashed before retrieving the test files.

At each midnight refit from the trailing 60 days. Compare persistence
at 24 h, a five-line M2 K1 O1 N2 S2 reference, full ordinary least squares,
a linearly regularized model with fixed amplitude scales and the NOAA
hourly tide prediction. Include unadjusted and previous-24h mean residual
corrections where applicable. For the extended models include positive
station amplitude lines with speed above 2 degrees per hour. Use a constant
and cosine/sine columns. The regularized objective adds squared coefficient
pairs times 24(0.08/A)^2 in the unnormalized least-squares objective. This
is a design choice allowing 8 cm per independent day, not a sensor noise
model. A is the published station amplitude in m. These amplitudes may
reflect overlapping historic observations. No phase or datum offset is
inferred from the published constants. The external prediction is a
harmonic reference and does not model all weather effects.

Use only simultaneous valid hours. Reject missing heights and nonzero
flags. Skip any UTC evaluation day missing a full forecast day, preceding
day or NOAA prediction window, or with under 95% training coverage. Report
losses and skipped days. Check RMSE, bias, worst absolute error and
paired daily wins. Report site results individually. No error-based model
switching, pooling, early stopping or significance tests. Recheck using
different linear algebra. This is a retrospective replay with finalized
observations, not a simulation of telemetry latency.
