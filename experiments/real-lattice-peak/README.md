# How large can a fractional Fourier bin get?

**Research result for review · 12 December 2026**
[Peak proof](PROOF.md) · [Integer control](INTEGER.md) · [Airy correction](FRONT.md) · [Long-time envelopes](LIMITS.md) · [Prior work and open checks](SOURCES.md)

For a centered record of one period of a sinusoidally phase-modulated tone, set
$$
F(t,x)=\frac{1}{2\pi}\int_{-\pi}^{\pi} e^{i(t\cos k+xk)}\,dk .
$$
Here $t$ is the dimensionless phase excursion in radians and $x$ is the signed
frequency offset in cycles per period. The same integral gives a continuous
extension of a lattice propagator. Integer $x$ gives ordinary Fourier lines
or genuine lattice sites. Fractional $x$ probes a rectangular record between
bins. Moving the record boundaries or changing the window can change those
values. A negative Fourier sign gives the same answer by reflection.

### What changed

| Result | Scope |
|---|---|
| $5.049578530471845788\ldots$ | Proposed sharp constant for the unnormalized integral in [OscInt T0E′](../../OscInt/Statements/LatticeCubeRoot.lean). The released Lean bound is $8(1+\sqrt7)/3\simeq9.7220035$. |
| $0.803665383655303094\ldots$ | Sharp normalized score $t^{1/3}\lvert F\rvert$ in the computer-assisted argument. The only peaks are at $t\simeq5.795076136$, $x\simeq\pm4.403053993$. |
| $0.785746870498512861\ldots$ | Classical integer-frequency maximum, recomputed at site zero. Applying this bound between bins fails. |
| $1/\pi$ | Predicted gap between the long-time upper limits of the next-order residuals for real and integer frequencies. A [five-frequency window](FRONT.md) removes the leading endpoint contribution when the observable can be changed. |

The earlier numerical search found the candidate. The addition here is
a global argument with explicit tails, coverage between evaluations,
uniqueness and score enclosures of width $10^{-45}$. Two programs with
different integration methods agree. Both were written by the same
assistant. These are research calculations awaiting independent review.
The repository's formal result is unchanged. No world record, experimental
discovery or priority claim is made.

### Use the results

Run from this directory. The first four examples need only Python 3.11+
and the standard library. The integers and ordinary decimal arguments are
exact. Rational arguments are accepted too.

```bash
python3 certify.py
python3 integer_peak.py
python3 spectrum.py 5.795076136 4 4.403053993 5
python3 envelope.py 0.1
```

- **Spectrum** returns outward-rounded CSV intervals for the normalized
  real and imaginary parts. It accepts $0\le t\le20$ and rational $x$.
  Values close to a spectral zero need an absolute error interpretation.
- **Envelope** accepts a normalized amplitude target in $(0,1)$.
  For target 0.1, the existing Lean constant gives a sufficient integer
  threshold of 3,705, the new uniform constant gives 520, and the bound
  $0.675t^{-1/3}+0.59/t$ for $t\ge64$ gives **325**. These are sufficient
  bounds for all subsequent real $t$ in the ideal model. They are neither
  measured drive requirements nor estimates of the first crossing.
  The tool compares cubes using fractions. For the older constant it
  rounds $\sqrt7$ up at 30 decimals and uses a lower bound for $\pi$.
  For a target power fraction $p$, use an amplitude limit at most $\sqrt p$.
- **Large-time front** uses Python with [python-flint 0.9.0](requirements.txt).
  It accepts $512\le t\le10^{18}$ and $\big||x|-t\big|\le2t^{1/3}$.
  It returns complex ball enclosures for $F$, a power interval and work counts.
  The computed complex radius must be below $10^{-30}$ before text formatting.
  The exact input form matters, especially when adjacent half orders round
  to the same binary64 number. Use `--` before negative rational arguments
  if the shell command parser mistakes them for options.

```bash
python3 front.py 8192 8191.5 8192 8192.5
python3 front.py 1000000000000000000 1000000000000000000.5
python3 front.py 1000000 1000000.5 --window
```

The automatic route tries a raised-precision Bessel value up to 1,024,
then uses a 96-node contour or an Airy expansion when its remainder
is small enough. The endpoint correction is included for all fractional
orders. Use `--route contour` to force the contour, `--route raised` up
to 8,192 or `--route airy` when the expansion suffices. Requests outside
the supported range fail explicitly. The window needs all five shifted
queries in range. For example, at $t=10^6$, $x=t+1/2$, the residual
$\lvert t e^{-i\pi x/2}F-r^2 A-B\rvert$ drops from 0.318309193 to
0.000163705 when changing to the windowed integral. This is a calculation
with exact phase information. A noisy or sampled record needs a separate
error analysis.

### Measured cost

Each row computes six half-integer frequencies $x=t-2.5,\ldots,t+2.5$.
Times are median milliseconds for the whole batch. Ratios compare the
fastest other route tested in that row with automatic routing. The adaptive
and fixed contours are alternative implementations in this experiment.
Raised J uses FLINT with extra precision and the same endpoint expansion.

| $t$ | Automatic, setup included | Fastest comparison | Ratio | Automatic, cached |
|---:|---:|---:|---:|---:|
| 512 | 1.739 | Raised J 1.630 | 0.94× | 1.735 |
| 2,048 | 4.624 | Raised J 6.421 | 1.39× | 2.139 |
| 8,192 | 4.629 | Raised J 32.777 | 7.08× | 2.164 |
| $10^6$ | 4.610 | Adaptive 38.279 | 8.30× | 2.031 |
| $10^9$ | 0.677 | Fixed contour 4.405 | 6.51× | 0.385 |
| $10^{12}$ | 0.385 | Fixed contour 4.379 | 11.37× | 0.270 |
| $10^{18}$ | 0.265 | Fixed contour 4.209 | 15.91× | 0.197 |

The [initial run](results/initial-benchmark.log) exposed setup overhead
at 512. The new selector uses raised J there and still pays a small
dispatch cost. In the compact sweep, 7,872 complex values at radius below
$10^{-45}$ took 113.50 ms with integer series and 168.28 ms with the
four-panel Gauss matrix method. See [final trials](results/benchmark.log)
and [benchmark code](benchmark.py). The case list was chosen for numerical
coverage. It does not represent a production workload.

Measured on a shared Intel Core Ultra 7 155H, one low-priority process,
CPython 3.14.4, python-flint 0.9.0, FLINT 3.6.0. Five shuffled trials,
fixed seed. The first column clears Python-level method caches per batch,
including nodes and coefficient tables. Python startup, imports and
external library caches are excluded. Cached timings follow a warmup.
Every timed output must be finite, meet the radius target and overlap
the reference for that trial group. The raw trials include the slower
methods, including direct original-interval integration through 2,048.
No comparison with unvalidated floating-point libraries or other hardware
is implied.

### Replay and audit

```bash
sha256sum -c SHA256SUMS
bash replay.sh
bash replay.sh --timings
```

Select an existing environment with `PYTHON=/path/to/python bash replay.sh`.
The optional launcher `bash local.sh` uses that same selection or the active
Python environment. For example, run
`bash local.sh front 8192 8192.5`. The numerical replay runs offline.
The package includes the [initial question](SPEC.md) and raw results.

| File | What it checks |
|---|---|
| [certify.py](certify.py) | Exact fractions, 10,466 distinct vertices, analytic cutoffs, strict local concavity and score enclosures |
| [integer_peak.py](integer_peak.py) | Separate integer-site tiling, center and curvature |
| [crosscheck.py](crosscheck.py) | Different integration, mesh, interpolation and derivative calculations, plus 11 tests of the endpoint identity |
| [audit.py](audit.py) | Corrupted witnesses, invalid inputs, 408 Gauss comparisons, derivatives, alternate grid, front and window checks |
| [limits.py](limits.py) | Airy critical point, finite-time inequalities, extremizing examples, bounded shifts and threshold arithmetic |

The hashes identify this local snapshot. They are unsigned. The [mathematical
audit](PROOF.md) states the parts that require human checking. Floating-point
timings vary between runs. No network, credentials, Lean build or Git
operation is needed for replay.
