# How much spectral amplitude can a grid miss?

**OscInt research packet · 12 December 2026 · Computer-assisted arguments for review**

[Sharp constants](CONSTANTS.md) · [Phase limits](PHASE.md) · [Optimal grid](GRID.md) · [Peak solver](ALGORITHM.md) · [Sampled records](RECORDS.md) · [Benchmarks](BENCHMARK.md) · [Prior work and adversarial review](AUDIT.md)

Consider one centered, rectangular period of a sinusoidally phase-modulated
tone, with normalized complex response
$$
 F(t,x)=\frac{1}{2\pi}\int_{-\pi}^{\pi} e^{i(t\cos k+xk)}\,dk .
$$
Here $t>0$ is the phase excursion in radians and $x$ is frequency offset
in cycles per period. At integer $x$ this is also a lattice propagator
in dimensionless time. The distinction between a physical lattice site
and a continuous frequency probe matters at the next order.

### Main findings

1. **Bin placement.** For $q\ge2$ equally spaced samples per frequency
   unit on the positive side, the proposed optimum for the asymptotic
   worst-case amplitude loss puts a bin at every half integer. Use an
   ordinary grid when $q$ is even. When $q$ is odd, shift it by half
   a bin, i.e. by $1/(2q)$ cycles per period. At $q=3$ this reduces the
   coefficient from 0.06719746 to 0.06471834 at unchanged density.
   The improvement depends on the limiting criterion. Check your actual
   input with [offset.py](offset.py).
2. **The quantity matters.** For the continuous maximum $M$ and the
   ordinary integer-bin maximum $M_1$, the proposed value of
   $\limsup_{t\to\infty}t(M-M_1)$ is $0.454740695275036\ldots$.
   The earlier $1/\pi$ compares two upper limits separately. The
   new comparison asks what can be missed **at the same time**.
   The [grid proof](GRID.md) reduces all integer factors and offsets
   for $q\ge2$ to one strictly concave optimization with a fixed bracket.
3. **Sharp two-term bounds.** Hold the classical leading constant
   $b=2^{1/3}\max\operatorname{Ai}=0.674885096430477\ldots$ fixed.
   For $|F|\le b\,t^{-1/3}+C/t$ the [argument](CONSTANTS.md)
   brackets the least $C$ in intervals of width $10^{-44}$.

| Domain | Proposed $C$ rounded for reading | Where the maximum occurs, approximately |
|---|---:|---|
| All real frequencies and $t>0$ | 0.455696954067656 | $t=7.06291949$, $x=\pm5.46973730$ |
| Real frequencies and $t\ge64$ | 0.408329482668898 | $t=66.78419364$, $x=\pm63.49234805$ |
| Integer frequencies and $t>0$ | 0.097962609279870 | $t=0.87481979$, $x=0$ |

The earlier sufficient 0.59 above 64 is reduced by 30.79% in the
**correction**. The leading term still dominates. For target amplitude
0.1, the sufficient integer threshold from the earlier rounded envelope
was 325. It becomes 320. The values in this table are rounded and should
not be used as outward endpoints. The tool uses upward bounds.

### Reproduce the evidence

Run from this directory on Linux with Bash, `nice`, `sha256sum` and Python.
The recorded environment was CPython 3.14.4, python-flint 0.9.0, FLINT
3.6.0. If an environment with these dependencies already exists, use its
Python for the last command directly. No network access is needed for
the replay once python-flint is present.

```bash
sha256sum -c SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -B verify.py
```

[verify.py](verify.py) runs 13 numerical logs, regenerates the figure
and its CSV in a temporary directory, recomputes the historical timing
summaries, counts the winners separately and checks the manifest again.
The log comparison is byte-for-byte. Versions and rounding can change
formatted output. Inspect any discrepancy before relying on a result.
The smaller `PYTHON=python3 bash replay.sh` runs the original ten
numerical checks. Its optional `--timings` adds a fresh benchmark.
[Timing conditions](BENCHMARK.md) explain the two recorded runs and
shared-host limitations. Discovery files [scout.py](scout.py) and
[centers.py](centers.py) are separate from verification. Only the
floating scout needs NumPy and SciPy, recorded as 2.5.5 and 1.18.1.
The [earlier calculation](../real-lattice-peak/README.md) is in a sibling
directory. Its point evaluator is pinned separately for the historical
comparison. The original timing manifest in [review/code.sha256](review/code.sha256)
records the standalone snapshot, including the original archive digest.
That archive is omitted here. The repository replay checks every included
source from that manifest against its original digest and checks the
current [file inventory](SHA256SUMS) before and after the replay.

### Use the tools

Run with the selected Python in this directory. Decimal and fractional
CLI inputs are read as exact rationals. The first two commands use only
the standard library.

```bash
python3 cover.py
python3 threshold.py .1 .05
python3 fast.py 1000000000000 --q 4 --tol 1e-8
python3 offset.py 4096 3 1/2
python3 offset.py 4097 3 1/2
python3 grid.py 3 --shift 1/2
python3 grid.py 4 --kappa 3
python3 record.py 4096 8166 4083
python3 record.py 4096 8167 4083.5
python3 sampling.py
python3 paired.py
```

- **Threshold** prints target, previous long-time threshold, new all-time
  threshold, new long-time threshold, smaller of the two new thresholds,
  and site-only threshold. The envelope suffices for every later real
  $t$. This is an upper guarantee in the model. The actual first
  crossing may be earlier.
- **Fast** returns JSON with the global peak, a near-optimal positive
  frequency, a grid witness and possible competing indices, plus the
  absolute amplitude loss. It accepts $4096\le t\le10^{18}$,
  $1\le q\le256$ and $10^{-11}\le\mathrm{tol}\le10^{-2}$.
  The tolerance applies to the internal peak score $t(M-b/t^{1/3})$.
  Divide by $t$ for the amplitude scale. Propagated differences and
  printed balls have their own radii. A frequency witness identifies
  a near-optimum in value. It need not locate every maximizer.
  **Offset** compares grids at the same $t$ in this integral model.
- **Grid** evaluates the large-time worst-case coefficient at fixed
  $q$ up to $10^{18}$, with offset in bins. Only zero offset is
  implemented for $q=1$. The optional `--kappa` uses the limiting
  ratio of sample count to $t$, strictly greater than two. The
  simultaneous limit of growing $q$ and $t$ is outside this calculation.
- **Record** evaluates a single complex coefficient of a finite midpoint
  record with $k_j=-\pi+2\pi(j+1/2)/M$. It uses the same $t$ range
  as Fast and $1\le M\le10^{21}$. The primary order $|x|$ must be within
  $2t^{1/3}$ of $t$. The reflected order $M-|x|$ must be in that band
  or at least $5t/4$. The returned change is the modulus of the complex
  difference. The [record note](RECORDS.md) explains the distinction
  between sample count $M$ and frequency subdivision $q$.
- **Sampling** runs the earlier, slower all-cell check on a specified
  set of grids. **Paired** recomputes the fastest-alternative ratios
  from the two sets of raw historical trials.

### What changes in a finite record?

At its own half-count frequency an even midpoint record cancels exactly.
An odd record can add two reflected contributions. At $t=4096$, the
8166-sample record has zero response at $4083$. The 8167-sample record
has magnitude about 0.08432668 at $4083.5$. These are different probe
frequencies. At the common frequency $4083.5$ increasing the sample count
from 8167 to 12288 changes the magnitude to about 0.04215853.
[Direct sums and integrals](results/recheck.txt) check all three values.

![Finite midpoint response and parity](results/midpoint.svg)

### Confidence and scope

The observed cold peak speedups were 3.03–5.78 times by paired medians
against the faster of two pointwise implementations. The [benchmark](BENCHMARK.md)
documents the workload, full ranges, warm variation, and one loss in
a separate finite-record task. The computer was shared.

All proofs, implementations and cross-checks here came from one assistant.
They await independent review. There is no Lean verification of these
additions, claim of priority, performance record, or experiment on a device.
Changing the time origin, window, waveform or noise model requires new
analysis. See the [failure log and sources](AUDIT.md). The prior OscInt
materials retain their [attribution](reference/NOTICE), [code license](reference/LICENSE)
and [documentation license](reference/LICENSE-docs).
