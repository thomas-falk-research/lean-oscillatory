# Replay and audit

From this directory in a checkout, use an isolated Python environment. The replay reads the repository’s Python checker and pinned registry as well as the data in this directory.

```bash
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
bash local.sh
bash local.sh bias --csv examples/bias.csv --epsilon 0.00194256
bash local.sh bias --csv examples/bias.csv --epsilon 0.00194257
bash local.sh walk 131072 -16384 98304 --cap 57
```

With a prepared environment, `PYTHON=/path/to/python bash replay.sh` selects its interpreter. The plotting and verification steps compare in memory. An optional timing run can use a fresh directory.

```bash
out=$(mktemp -d)
python fronts.py --times "$out/times.json" > "$out/values.json"
```

The measured environment was Linux x86-64 on a shared Core Ultra 7 155H, CPython 3.14.4, python-flint 0.9.0 with FLINT 3.6.0, NumPy 2.5.5, SciPy 1.18.1 and openpyxl 3.1.5. The single-process driver limits OpenMP, MKL and OpenBLAS to one thread. Precision is 176 bits in the main amplitude route, 112 in the midpoint checks and 160 in the drive planner and design. Random small rational data use seed 217 and the dispersion-to-field formula check uses seed 20261211.

The replay checks the protocol and source digests, eight adversarial test groups, then byte-compares measured, design, bridge, fronts and review JSON outputs and scan.svg. Timing data are excluded from deterministic comparison. The input digests identify local snapshots, without independently authenticating the data publisher. Machine-specific float or library representation differences may cause a byte comparison to fail. Inspect any difference, including decisions, interval widths, exact margins, signs and integer grids, before interpreting it as rounding. No automatic fuzzy acceptance is implemented.

## Review checklist

1. **Smallest measurement challenge.** Check the two example rows against Fig. 3a, C:F at spreadsheet rows 15 and 24. Exhibit a single through-origin line fitting both difference pairs with absolute per-line error ≤0.00194256 to refute the lower threshold. Repeating with 0.00194257 should become inconclusive. The full 33-row fit gives the same margin. Its scope is the necessary line condition.
2. **Laboratory score.** Inspect Fig. 5a, A2:F12, separately from columns L:Q. The main reader uses XML numeric cells. An independent program uses openpyxl and two complex arm fields sampled at 4,096 points. The largest disagreement with the nominal predictions was 1.11×10⁻¹⁶ in input units. A Bessel calculation checks all 55 nominal cells against outward intervals. Both approaches can share an incorrect model of the instrument. For Fig. 5b use maxima within 0.08 GHz of 0.2n on the interferometer frequency scale, with no background removal.
3. **Design.** The single-tone cover is a deterministic interval computation. The secondary checks are a 321 by 321 numerical screen, 64 field tests, all 64 stress corners and separate real quadrature of the arbitrary-phase bound. Corner minima alone would not prove the box result. The smallest sampled score on the two-tone corners was 0.95858. The full interval bound is weaker. Designs are rounded to six decimals and re-evaluated. Adapting a proposal after seeing these data requires fresh measurements.
4. **Front work.** fronts.py tests the real strip grid against a shifted, pruned one. It times planning and quadrature for one coefficient together with time.perf_counter_ns, alternating the sequence across three repetitions. At the largest fifth-order point real times ranged from 300.77 to 328.70 ms and shifted times from 0.189 to 0.286 ms. These are warm in-process timings excluding interpreter startup, external validation and JSON. Separate numerical FFT discrepancies were below 7.1×10⁻¹³ across the twelve points. They do not prove accuracy. The midpoint Taylor reference uses no strip formula. The two interval methods share FLINT. A third check uses an exact rational recurrence on 24 small signed cases and both routes. The exploratory 10^12 check tests work and interval width only.
5. **Contracts.** bridge.py pins the baseline registry hash, passes requests to prepare_entry and execute_entry and tests the actual numeric recomputation and gated reason. The marker UNRESOLVED remains part of every expected record. Zero, parity, sideband swaps, signed-time, interior quadratic maximum, failed budgets, malformed inputs and out-of-window calls are explicit controls. No script writes to Git or needs GitHub.

## Limits and deviations

The dated plan is a local hash, without a public timestamp. The published best setting was already known. The numerical size holdout concerns work and accuracy of a mathematical algorithm. No measured holdout establishes device-level rates. The model grid ambiguity, lack of a bias transfer calibration and spectral noise limit physical inference. Uncertainty boxes are conditional limits supplied by a user, without a probability of coverage. A deliberately pessimistic one-box stress calculation motivated the exploratory subdivision. The eight-cell witness and the harmonic optimization were discovered retrospectively. The first combined replay looked for the plot under the wrong name after the five JSON comparisons passed. The runner now checks the delivered scan.svg.

On the base checkout the separate direct documentation check passed all six sections. The broader make docs-check invocation reported 405 of 409 release-pin tests passing. The captured tail did not identify the four failures. The release tooling was not changed and its suite remains unresolved. Its temporary fixture repositories use synthetic identities. No project commit or authentication change was made. The hop-entry and workflow suites passed 174 tests after correcting an initial test invocation that also named a nonexistent module. No acceptance replay, kernel compilation, public certificate activation or independent referee review is claimed.

A post-replay resource review found that forming an exact denominator before printing a tiny bound could require memory proportional to its negative exponent. The final implementation rounds dyadic endpoints outwards with signed bit shifts. New controls cover both signs at exponent −10^12 and an order-10^12 request far outside the cone. The numerical reports are unchanged.
