<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
SPDX-License-Identifier: CC-BY-4.0
-->

# How many phases should I measure?

Use this planner to estimate **power averaged over one phase revolution** in µW from a stationary positive mixture of resonance profiles. It gives the least worst-case number of attempts for a relative tolerance when losses are flagged immediately. It counts attempts only. Stage travel, dwell time and the cost of calibration are outside the budget.

The [derivation](BOUND.md) and [tests](test_phase.py) are experimental work developed with AI assistance. They carry no Lean or checker status. All examples are synthetic.

## Try a plan and a scan

From this directory on Linux with Python 3.14 and the standard library, run

```bash
python3 -IBS phase.py plan 1/2 0 1 8/17
```

The inputs are the upper bound Q on round-trip **field** magnitude, the relative error bound δ, the maximum number of losses k and the target relative error τ. The plan needs two successes and at most **three attempts**. The ordinary sample mean needs four attempts for the same worst-case target. With just one success the best guaranteed error is 0.8.

Create this example in a fresh directory. It records a loss, a retry at the same phase and a reading at the opposite phase.

```bash
work=$(mktemp -d) || exit 1
cat > "$work/retry.csv" <<'CSV'
attempt,slot,power_uW
0,0,LOST
1,0,3
2,1,3
CSV
python3 -IBS phase.py ratio 1/2 0 1 2 "$work/retry.csv" --calibrated
```

After k, enter the planned number of successes m. The output gives the interval [1.8,5] µW and the exact estimate 45/17 µW as a pair of hexadecimal integers. To produce these readings at Q=1/2, split mass 1.8 equally between peaks on the two slots, or split mass 5 between peaks a quarter turn away. Both produce the identical record. Only the exact estimate attains 8/17 on both.

Use this Python example from the same directory to decode the result.

```python
from fractions import Fraction
import phase

data = b"attempt,slot,power_uW\n0,0,LOST\n1,0,3\n2,1,3\n"
out = phase.read("1/2", "0", "1", "2", data, attest=True, exact=True)
if out["status"] == "OUTER_BOUND":
    a, b = (int(s, 16) for s in out["estimate_ratio_hex"])
    print(Fraction(a, b))  # 45/17
```

For a negative control try three evenly spaced slots with powers 5, 7 and 12 µW. These pass all pairwise contrast and mean tests at Q=1/4. The three readings cannot come from a single allowed mixture.

```bash
cat > "$work/conflict.csv" <<'CSV'
attempt,slot,power_uW
0,0,5
1,1,7
2,2,12
CSV
python3 -IBS phase.py read 1/4 0 0 3 "$work/conflict.csv" --calibrated
```

Expect CONFLICT with reason `incompatible triple` and exit 1. Run `python3 -IBS test_phase.py -v` for the regression suite.

## Establish these conditions before acquisition

* The signal is a fixed, finite, positive mixture of profiles (1−q²)/|1−q exp(i(θ−φ))|², with 0≤q≤Q<1 and fixed phase offsets φ. A geometric field sum gives this form. Power K/|1−q exp(i(θ−φ))|² has phase mean K/(1−q²). Add component powers only when cross terms vanish. A frequency or wavelength sweep needs its own phase map and averaging weights.
* Independently bound Q and every multiplicative error factor in [1−δ,1+δ]. Include readout rounding. Two consecutive factors with relative bounds a and b permit the conservative bound a+b+ab when below one. A standard deviation alone provides no deterministic bound. Verify stability, backgrounds, power units, detector linearity and absence of saturation separately.
* Save the plan, settings, calibration records and phase origin before measuring. Visit slots j=0,…,m−1 in order at θ₀+2πj/m radians for a common θ₀. A common rotation is harmless. Independent phase errors can invalidate the bound. Two nominally opposite slots both measured at the peak of one unit-mass Q=1/2 profile give the example powers above and incorrectly exclude the true mass.
* Each immediately flagged loss consumes one attempt. Retry that slot before advancing. Stop after m successes, the first excess loss or m+k attempts. Keep every attempt. Any row after the first excess loss is invalid. Do not select surviving readings from an irregular scan. The flag attests the calibration, schedule and loss assumptions. The reader can check only the supplied bytes and labels.
* Preserve the original file and its independent digest. Match Q, δ, k, m and the requested tolerance to the saved plan. The SHA-256 digest in the report covers file bytes alone. For instance, changing Q to zero on the retry example gives [3,3] with the same digest.

## Interpret the answer

An OUTER_BOUND encloses the mean **if the assumptions hold**. It compares all regular subgrid means, adjacent contrasts and every equally spaced triple on the grid. The triple test decides whether some positive mixture fits those three readings with separate error factors. Even a complete triple fit may allow a wider mass interval than necessary. More restrictive models such as a known single pole or a shared gain can have stronger tests.

On longer grids a singleton can still be misleading. With Q=1/2 and δ=0, powers (50,17,50,19) return [30,30]. The two opposite-pair averages 50 and 18 force the mass to be 30. The first pair attains the largest possible average factor 5/3, so every component must have radius 1/2 and peak at one of the two even slots. The odd readings would then be equal, contradicting 17 and 19. CONFLICT rules out the combined assumptions. It cannot identify a fault.

Use `ratio` to obtain the exact harmonic center of the unrounded intersection. The integers can be large and unreduced. The command `read` omits this field. Decimal endpoints round outward and `estimate_uW` rounds down. Use `printed_error_up` for the displayed estimate and `ideal_error_up` for the full-grid guarantee before rounding. At equality even the last decimal place matters. The planner uses exact comparisons, so its upward display can exceed the target.

| Exit | Status | Meaning |
|---|---|---|
| 0 | PLAN or OUTER_BOUND | A budget or a conditional interval |
| 1 | IMPOSSIBLE or CONFLICT | No finite budget attains the target under the model, or these readings contradict the model |
| 2 | INVALID | Malformed request, file or roster |
| 3 | CAP or ABSTAIN | Plan beyond capacity, missing attestation, too many losses or incomplete record |

Model parameters and tolerances are unsigned integers, plain decimals or integer fractions below one, with at most 32 characters and positive denominators. No signs, leading zeroes on multi-digit integers, whitespace or exponents. Counts are decimal integers through 4096, with m positive and m+k≤4096 for a scan. Use a regular ASCII file up to 400000 bytes in the exact format above, including the final LF. The final path component must not be a symlink. Each power is a positive integer or plain decimal in µW with at most 32 characters, or the literal LOST. Attempts and slots start at zero. Each row represents one attempt. Preserve even incomplete valid records. The Python functions take the same scalar strings, with bytes and boolean flags for a scan. Invalid arguments raise ValueError. File checks apply only to the command line.
