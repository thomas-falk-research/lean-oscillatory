# Measurement commitments

12 December 2026. Chosen after exploratory point and timing tests. The workload is
deliberately small to limit heat. Timings are descriptive evidence about this host.
Use CPython, FLINT one thread, one low-priority process. Keep every trial. No affinity
or power controls. Capture load, temperature when accessible, wall and process CPU.
No background processes terminated. Startup and imports excluded, method-level
Python caches cleared for cold batches. Warm each path before warm batches.

Nine paired blocks per state, shuffled order with a fixed seed. Report median
wall times, paired ratios, minimum / maximum and sign counts. Show CPU results
as a sensitivity check. Rerun from a fresh extraction. Flag loss or instability.
Do not generalize times to other machines or to ordinary binary64.

1. For t = 4096, 10^6, 10^12, 10^18, return the whole positive-frequency
continuous peak and best quarter-bin magnitude with target scaled tolerance 10^-8.
Compare new joint expansion to (a) the prior pointwise algorithm and (b) a version
that reduces requested precision to win speed. Use the same chord optimizer and
grid scan on all paths. Independently validate with trisection and different integrals.
2. Finite midpoint Fourier coefficient at t=4096, x=4083.5. Sample counts 8167
and 12288 cover two or one active images. Compare the image algorithm with pairing
opposite samples, literal summation, and a summed geometric endpoint integral.
Require finite balls smaller in radius than 10^-11/t and overlapping.
3. Qualification of the new code includes intentionally wrong normalizations,
wrong phases and endpoints, unsupported requests, both parities, boundaries,
near-ties, turning angles and independent oracle evaluations.

