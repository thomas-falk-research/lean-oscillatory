<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
SPDX-License-Identifier: CC-BY-4.0
-->

# Triangular lattice detector search

Use [sites.py](sites.py) to compare sites of an infinite lattice, or omit the sites to enclose the **global** peak at modest times. The [paper argument](ARGUMENT.md) suggests a short scan near either exceptional coupling. The finite computations work independently of its asymptotic constants.

This AI-assisted research uses Python and python-flint ball arithmetic, with explicit Fourier tail estimates. It assumes the stated model, derivation and numerical libraries. It has no new Lean proof or released certificate. Time, coupling and site indices are dimensionless. The complex amplitude is the repository's `triKernel` divided by $(2\pi)^2$, with positive phase and hopping symbol $\cos k_1+\cos k_2+\alpha\cos(k_1+k_2)$. Squaring its modulus gives site probability for a unit impulse under this model.

## Reproduce a decision

Use the [research environment](../README.md#replay-the-numerical-studies) from `experiments/triangular-band`. The coupling is `shift + center / sqrt(8)`. Supply an integer or fraction for time and shift, and $-1,0,1$ for center. The JSON endpoints and exterior upper bound are integers in units of `1/scale`.

```sh
python3.14 -IB sites.py --time 4096 --center=-1 --shift=-1/16 \
    --site 2272 -2272 --site 2274 -2270
python3.14 -IB sites.py --time 64 --center 1 --shift 0
python3.14 -IB sites.py --time 8 --shift=-1/3
python3.14 -B test_sites.py -v
```

In the first case set $m=2272$, the closest integer to $t\sqrt{1-4\alpha^2}$. Moving along $(m+j,-m+j)$ from $j=0$ to $j=2$ raises the normalized magnitude from $[491572285465525,491572285465526]$ to $[662270571572395,662270571572396]$, both times $10^{-18}$. The ratio exceeds 1.34. This comparison was selected after scanning. It does not locate the global maximum.

In the second case the largest magnitude lies in $[24378743952351205,24378743952351206]$ times $10^{-18}$. Only $(43,-43)$ and $(-43,43)$ survive. Simultaneous inversion preserves the amplitude, so both maximize. Rounding the velocity would instead give $m=45$. In the third case the only maximizers are $\pm(4,-4)$, also found independently by integer walk enumeration. In general `candidates` retains **all possible ties** at output resolution. Membership alone does not establish a tie.

```python
from sites import enclose

scan = enclose(4096, "-1/16", [(2272+j, -2272+j) for j in range(-6, 7)], center=-1)
best_lower = max(row["magnitude"][0] for row in scan["rows"])
print([row["site"] for row in scan["rows"] if row["magnitude"][1] >= best_lower])
```

The integer grid cap defaults to 32768 per one-dimensional transform and 512 per side for the square. Up to 256 explicit sites are supported. `--cap` can reduce the budget. The program refuses unresolved widths, inadequate grids and inconclusive exterior exclusion. For example, `--time 8 --shift=-1/3 --cap 16` without sites fails the square grid budget. The conservative plan can refuse even an easy case.

## Why the intervals include the omitted sites

Fix strip height $s=1/2$. For selected sites, factor the exponential into $B_t(k_1)B_t(k_2)B_{\alpha t}(k_1+k_2)$ with $B_x(k)=\exp(ix\cos k)$. For the convention $c_p=\int B_x(k)e^{ipk}\,dk/(2\pi)$, shifting the contour by $i\operatorname{sgn}(p)s$ bounds $|c_p|$ by $\exp(|x|\sinh s-|p|s)$. The total absolute mass beyond $|p|\le Q$ is at most

$$
\delta_x=2\exp(|x|\sinh s-(Q+1)s)/(1-e^{-s}).
$$

The normalized inverse transform of $2Q+1$ samples folds each omitted coefficient into one retained mode. Thus the uniform real-axis error of the reconstructed polynomial is at most $2\delta_x$, counting the true omitted tail and its aliases. The code chooses an odd length separately for each argument. With $e=2\delta_t$ and $f=2\delta_{\alpha t}$ the product error is at most $(1+e)^2(1+f)-1$ by expansion and $|B_x|=1$. The same bound holds for every normalized coefficient. Using tildes for sampled coefficients, the finite sum for $(l,r)$ is

$$
\sum_q \widetilde c^{\,\alpha t}_q\,\widetilde c^{\,t}_{l-q}\,\widetilde c^{\,t}_{r-q}
$$

over the intersection of the three retained ranges. An empty sum still incurs the error bound.

For the whole lattice, use a square of side $N$ and put

$$
D=\exp(|t|(1+|\alpha|)\sinh s-Ns/2).
$$

Any true amplitude with either coordinate of magnitude at least $N/2$ has magnitude at most $D$, by shifting that angle alone. Both Nyquist signs belong to this exterior. Inside, telescope the error by replacing one integral at a time with its normalized sum. With the other angle real, each one-dimensional alias series costs at most $2D/(1-e^{-Ns})$, by the same shift for each aliased frequency. The remaining real-angle averages have norm at most one. Widen every interior transform entry by $4D/(1-e^{-Ns})$ per component. The largest lower endpoint must beat the exterior strictly. Keep every interior site whose upper endpoint could reach it. The maximum of all interior upper endpoints bounds the global peak.

Both plans use 176-bit working precision, require $\delta_x$ or the square alias bound below $10^{-21}$ and check absolute output widths below $10^{-12}$ after rounding. [Tests](test_sites.py) compare the two plans, independent direct grids, an integer Taylor expansion through degree 89 with uniform remainder $(56/3)^{90}/90!$ for the third example, complex phase and sign controls, and failures at insufficient budgets. Tests at $t=512,2048,4096$ check selected sites against the Bessel reduction. Opposite $j$ produce the same amplitude. Flipping $\alpha$ conjugates the amplitude and multiplies it by $(-1)^{l+r}$ by shifting both angles by $\pi$. These symmetries limit the number of independent comparisons.

## Explore the detector line

The slower [floating-point probe](probe.py) is optional and outside `make research-check`. Run both grids with one numerical thread.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python3.14 -IB probe.py
python3.14 -IB probe.py --exterior
```

The transverse integral in the [argument](ARGUMENT.md) equals $(-1)^m J_{2m}(2t\cos u)\exp(it\alpha\cos 2u)$ by Fourier expansion. Sample it at $16t$ and $32t$ angles and compare complex coefficients. The first grid uses both centers and shifts $0,\pm0.02,\pm0.1t^{-1/3}$ at $t=8,64,512,4096$. Its largest transition parameter $\epsilon t^{1/3}$ is only 0.32. The second grid adds $\pm0.06,\pm0.08,\pm t^{-1/3}$ at $4096,32768$. The target line is rounded **after** adding `offset` times $d^{-2}/4$, with offsets $0,\pm1$ and also $\pm4$ on the second grid.

`weighted` is the magnitude of the weighted complex average. `peak` scans $|j|\le2(\lceil1/d\rceil-1)$ and `broad` scans $|j|\le\lceil2/d\rceil$. All three and `j0` are scaled by $\sqrt t/d$. In one local run the first 120 rows were all in band. On the second grid 100 of 120 were in band and 20 rounded outside it. The smallest in-band `peak` on the two grids was about 0.13456 and the smallest `weighted` about 0.11870. The largest absolute unscaled complex drift was below $5\cdot10^{-17}$. For the 60 rows at $t\le64$ direct two-angle sampling differed by less than $3\cdot10^{-16}$. The probe fails on disagreement of $10^{-8}$ or more. Grid agreement does not bound common error or determine a uniform constant, radius or threshold time.
