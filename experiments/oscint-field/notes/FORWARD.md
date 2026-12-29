# Follow-on replay with future rows sealed off

12 December 2026. After seeing the first 14-day error of the five-line
model, test the next 28 days using the same API. The new response file
will be fetched after the models, their open-loop predictions and the
evaluation script are hashed. This is a retrospective chronological split.
The station and publication are known. The additional observations have
not yet been fetched by this analysis.

Freeze the first 60 days' fit, including the 4 fixed frequencies and the
M2 estimate from the band. Compare the same model with NOAA M2 locked.
Make five predictions per hour for 2025-08-14 through 2025-09-10 UTC.
Use each unadjusted curve, each curve adjusted by its own mean residual
during the preceding UTC day, and the previous day's observed values
at matching hours. At midnight only the preceding day is available.
Use August 13 to initialize. Exclude no valid hours. Stop for unexpected
flags, missing values or gaps. Never use a new day's values in its own
forecast. Report RMSE, MAE, largest absolute error, mean signed error,
daily wins and four contiguous weekly scores. Score the adjusted fitted
model against all alternatives, including losses. No claim of independent
draws, real-time data availability or superiority to operational forecasts.
A separate implementation will replay the rolling correction offline.
