<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
SPDX-License-Identifier: CC-BY-4.0
-->

# Signed propagation and directional Fourier error

[ring.py](ring.py) computes one amplitude on the **infinite line**. It uses a finite ring for sampling, bounds the difference analytically and includes ball arithmetic and output rounding in the returned intervals. It can also evaluate an ideal phase-modulator spectrum. This is AI-assisted research code for review. It trusts the modeling, derivations, Python and python-flint. It has no Lean proof or released certificate kind.

## Lab recipe

Use the [research environment](../README.md#replay-the-numerical-studies), including python-flint 0.9.0. From `experiments/ring-lab` run

```sh
python3.14 -B ring.py 2000 1000 --hop 1 0 --hop 0 0.25 --cap 3000
python3.14 -B ring.py 2000 -1000 --hop 1 0 --hop 0 0.25 --cap 3000
python3.14 -B ring.py -1 1 --hop 1 -0.5 --diagonal=-1/3
python3.14 -B test_ring.py -v
python3.14 -B references.py
```

The first query fits the budget. The second exits 3 because its chosen plan needs 3,616 samples. Remove the cap to evaluate it. The third is a sign control. The output gives inclusive integer endpoint pairs for the real and imaginary parts, each multiplied by the exact rational `unit`. For example, from Python use `ring.enclose(2000, 1000, [(1, 0), (0, "1/4")], cap=3000)`. Accept results only on success. A width or budget refusal leaves the calculation unresolved. The cap counts retained integrand samples including self-paired nodes. Setup, bounds and verification have additional costs.

Use signed time $t$ in seconds and complex hopping rates in radians per second, or consistent scaled units. The site $n$ is target minus source. The initial data are one unit impulse on the infinite integer lattice. The equation is $u'=iHu$, with $(Hu)_j=\sum_z h_z u_{j-z}$. For $i\hbar u'=H_{phys}u$ use $H=-H_{phys}/\hbar$. Supply a real diagonal (default zero) and the real and imaginary components of each successive positive offset starting at 1. Include zeros for gaps. Reverse hops are conjugates. No finite boundaries, gain, dissipation or time dependence are modeled. Bounds refer to the supplied exact inputs. The input limits are eight positive offsets, magnitude at most a million per scalar, denominators through $10^{30}$, site magnitude up to ten million and 1 through 30 requested decimal digits of absolute component width.

## The same coefficient in two experiments

For the first two commands $h_1=1$, $h_2=i/4$. The symbol is $P(k)=2\cos k+\sin(2k)/2$. Substituting $k=\pi/2-x$ gives

$$
 G(t,n)=i^n\left\langle \exp(i[2t\sin x+(t/2)\sin(2x)-nx])\right\rangle.
$$

Brackets mean an average over one period. The quantity after removing $i^n$ is the [two-tone coefficient](../sideband-fronts/METHODS.md) for phase depths $2t,t/2$ radians and sideband order $n$, with $x$ the drive phase. Unit input power and an ideal lossless phase-only device give power fraction $|G|^2$. If an approximate amplitude has complex error at most $d$, the power error is at most $2|G_{approx}|d+d^2$. In particular two component half-widths $w/2$ give $d\le w/\sqrt{2}$. The observed optical data in the neighboring study involve two arms and calibration. This calculation alone cannot predict those powers. The large drives here are numerical stress cases.

| $t$ | $n$ | Symmetric samples | Directional samples | Real part from a separate midpoint sum |
|---:|---:|---:|---:|---:|
| 2,000 | 1,000 | 3,616 | 2,616 | −0.00653754665730 |
| 2,000 | −1,000 | 3,616 | 3,616 | 0.01067256714271 |
| −2,000 | 1,000 | 3,616 | 3,616 | 0.01067256714271 |
| −2,000 | −1,000 | 3,616 | 2,616 | −0.00653754665730 |

Numbers in the last column are rounded. Both plans use the same strip candidates, pairing and $10^{-12}$ width. Use `--triangle` for the symmetric alternative. The [older walk command](../sideband-fronts/lab.py) with `walk 4000 1000 1000 --route real` took 3,619 paired samples. Its default and shifted plans missed width at both orders ±1,000. The real route succeeded at both. The initial generic directional bound used fewer nodes yet took longer than the symmetric calculation on this host. Setup matters. There is no uniform speedup claim.

## Error accounting

The symbol is $P(x)=h_0+2\sum_{j>0}(a_j\cos jx+b_j\sin jx)$ for $h_j=a_j+i b_j$. The normalized amplitude averages $\exp(i[tP(x)+nx])$, as in [FRG-K](../../OscInt/Statements/FiniteRange.lean). See also [FR-P](../../OscInt/Statements/FiniteRing.lean) for the specific Laplacian, [CONE-A](../../OscInt/Statements/FiniteRangeCone.lean) and [PA-T](../../OscInt/Statements/PeriodicAnalytic.lean). Periodization and trapezoidal aliasing have classical precedents, including [Dowker, equations 9–12](https://arxiv.org/pdf/1207.2096#page=5) for heat kernels and [Trefethen and Weideman, Theorem 3.2](https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf#page=12). The following arguments apply to this scalar Hermitian model.

Upper-bound the maximum of $-t\operatorname{Im}P(x\pm is)$ over real $x$ by $B_\pm$. Shift each integer coefficient to the corresponding edge. Vertical sides cancel by periodicity. The estimates give absolute Fourier convergence. Averaging $K$ equispaced samples retains exactly the aliases $n+\ell K$. A translated grid changes their phases only. Summing two geometric series bounds the absolute difference from the line by

$$
 \frac{\exp(B_+-ns)+\exp(B_-+ns)}{\exp(Ks)-1}.
$$

No folding of $n$ in this bound is allowed. At $t=0$, $n=2K$, the ring gives 1 and the infinite line gives 0. For a single exterior coefficient use the upper edge when $n>0$ and the lower when $n<0$. A sufficiently small bound permits a box around zero with a positive radius.

* The symmetric choice is $B_+=B_-=2|t|\sum |h_j|\sinh(js)$. **Signed time belongs in the phase.** Substituting negative $t$ for $|t|$ here can make a tiny false radius. For $h_0=-1/3$, $h_1=1-i/2$, $t=-1$, $n=1$, $s=2.995$, $K=1$, the erroneous bound $2\exp(2t|h_1|\sinh s)/(1-\exp(-s))$ is about $4.4\times10^{-10}$. The actual complex error is about **0.45014**.
* For general taps interpolate $-t\operatorname{Im}P(x+is)=2t\sum(a_j\sin jx-b_j\cos jx)\sinh(js)$ on 256 equal intervals. Its negative gives the lower edge. Add to each nodal maximum the linear interpolation error $D(2\pi/256)^2/8$, where $D=2|t|\sum j^2|h_j|\sinh(js)$ bounds the second derivative. Take the smaller of this and the symmetric bound.
* If $w=e^{-i\delta}$ makes every $h_j w^j$ purely imaginary, the translated symbol minus its diagonal is odd. Check this exactly using powers of $-i\overline{h_1}$ before normalization, or try $w=1$ when the first hop vanishes. Pair conjugate samples, count 0 and the even-grid Nyquist node once, then restore $e^{ith_0} w^{-n}$. The alias formula still uses full $K$. With only the first two harmonics the edge polynomial has form $Ay+B(2y^2-1)$ for $y=\cos x$. Its maximum is at an endpoint or a concave interior vertex. The opposite edge uses $-A,-B$.
* Choose a strip from a finite list. Reserve an analytic radius below $10^{-d}/8$ for requested digits $d$. Include that radius in both components, then check widths again **after** rounding outward to decimal endpoints. A grid choice is sufficient only. Refusal says nothing about the existence of better grids.

## Independent checks

[test_ring.py](test_ring.py) uses exact Gaussian integer convolution and a Taylor remainder $(|t|\sum |h_j|)^m/m!$ with an upper bound on the mass. This follows by the integral remainder and unitarity, also directly by integrating the real-symbol scalar estimate. [references.py](references.py) checks the two-harmonic result on a midpoint grid of 31,000 points in the optical convention. A Taylor polynomial through degree 14,999 in the modulation phase has Fourier degree at most 29,998 before adding the order. The midpoint average integrates it exactly through $|n|\le1001$. Both tails together are at most $2\cdot5000^{15000}/15000!\le2(11/12)^{15000}$.

For the third command and both signs of long times the reference is
$e^{-it/3}(i h_1/|h_1|)^n J_n(\sqrt5 t)$. At $|t|=200000$, $n=223607$, the direct large-order Arb evaluation in python-flint 0.9.0 gave a radius above 0.01 for the Bessel factor even at 1,000 bits. Mere overlap with such a result gives little information. The independent computation uses [forward recurrence](https://dlmf.nist.gov/10.74#iv) with only orders 0 and 1 evaluated directly in the oscillatory region. For both signs the ring uses 335,794 paired samples and meets the requested width. The reference checks its own radius below $10^{-14}$ before comparing. Both routes rely on Arb.

For clarity, here is the recurrence error argument. Use positive argument $x$ and nonnegative order $n$ after parity reductions. Let $D$ bound both seed errors and every absolute defect $|c_{k+1}-2kc_k/x+c_{k-1}|$ of the stored centers. For $r=k/x\le1$ use

$$
 N_k(a,b)^2=\tfrac12(a-b)^2+\frac{1-r}{2(1+r)}(a+b)^2 .
$$

This decreases with $k$ at fixed $(a,b)$ and is invariant under $(a,b)\mapsto(2ra-b,a)$. Each defect adds at most $D$ in this seminorm, so for errors $e_k=c_k-J_k(x)$ one has $N_k(e_{k+1},e_k)\le(\sqrt2+k)D$. Completing the square gives $N_k^2\ge(1-r)e_{k+1}^2$. The code uses the looser $2(n+2)D/\sqrt{1-(n-1)/x}$ when the gap is strictly positive. Also $|e_{k+1}-e_k|\le\sqrt2 N_k$. Summing from the known seed error gives the nonsingular $(n+1)^2D$ bound through $x=n-1$. The argument stops there. The code checks the range, encloses the residual using the entire argument ball and tests an injected center error.
