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

## Sparse hopping series on the infinite lattice

[sparse_series.py](sparse_series.py) computes an amplitude and a probability on the infinite lattice in one to three dimensions. It is useful when the hopping directions are independent or have only one linear relation. It uses exact integer and rational arithmetic. This AI-assisted producer remains experimental. A [separate Lean check](#check-a-detector-result-in-lean) can verify individual outputs for small cases.

### Run and replay a request

With Python 3.11 or newer, from this directory run the following example. The solver and its [unit tests](test_sparse_series.py) need only the standard library.

```sh
python3 -IBS -m unittest discover -s . -p 'test_sparse_series.py'
work=$(mktemp -d)
cat > "$work/request.json" <<'JSON'
{"domain":"infinite-Z^d","convention":"physical","source":[-2],"detector":[-1],"time":"1/5","diagonal":"1/3","pairs":[[[1],-1,"1/2"]],"digits":10}
JSON
python3 -IBS sparse_series.py solve "$work/request.json" > "$work/result.json"
python3 -IBS sparse_series.py check "$work/request.json" "$work/result.json"
```

Keep the original request separately. Replay checks that the record belongs to that request, reconstructs the retained orders and recomputes the output. `REPLAY_MATCH` means those checks agreed. Generation and replay share the model parser and coefficient evaluator. A common error can survive replay.

Divide each inclusive pair of endpoints by `scale` to obtain the real part, imaginary part or probability interval. Each full width must be at most $10^{-\mathrm{digits}}$ after outward rounding. For this [USER-SIM-1](../../OscInt/Statements/UserSim.lean) example the probability lies between 0.04755148022795 and 0.04755148022796. Check the complex amplitude too. Reversing time in this example changes the amplitude while preserving the probability.

Use an output only on exit 0. Exit 2 reports malformed input or a mismatched record. Exit 3 leaves the problem unresolved within the method's limits. All other failures give no result.

### Check a detector result in Lean

For a small case, the optional [Lean witness generator](lean_witness.py) can turn the
three reported intervals into a theorem about the infinite-lattice solution. Try a chain
with two distinct hopping distances. There are three retained order tuples in this
example. Run from the repository root with the pinned Lean environment, Python 3.11+
and the project dependencies installed.

```sh
set -eu
lake build OscInt
lab=experiments/ring-lab
work=$(mktemp -d)
cat > "$work/request.json" <<'JSON'
{"domain":"infinite-Z^d","source":[-2],"detector":[-1],"time":"1/1000",
 "diagonal":"1/3","pairs":[[[1],-1,"1/2"],[[2],"1/3","1/5"]],
 "convention":"physical","digits":2}
JSON
python3 -IBS "$lab/sparse_series.py" solve "$work/request.json" > "$work/output.json"
python3 -IBS "$lab/sparse_series.py" check "$work/request.json" "$work/output.json"
python3 -IBS "$lab/lean_witness.py" "$work/request.json" "$work/output.json" "$work/Detector.lean"
cat "$work/Detector.lean"
lake env lean -DautoImplicit=false "$work/Detector.lean"
```

Inspect the literal model and the statement of `SparseDetector.detector_bounds`. The
offset +1 acts on the value at n−1. For physical input the generated hopping is **minus**
the physical Hamiltonian, with time unchanged. Here the positive-offset numerators over
30 are (30,−15) and (−10,−6), the reverse offsets have conjugate coefficients, and the
diagonal numerator is −10. The detector is one site to the right of the source. The
degree-two integer Taylor numerator is (901020,1800360). The scale is one million.

| Observable | Lower bound | Upper bound |
|---|---:|---:|
| Real component | 0.000500 | 0.000501 |
| Imaginary component | 0.000999 | 0.001001 |
| Probability | 0.000001 | 0.000002 |

The generator searches with a separate Gaussian-integer walk. Lean checks Hermitian
symmetry, recomputes the numerator and mass, and checks all six endpoints using
[SPARSE-ENTRY](../../docs/statements.md#sparse-entry-an-independent-check-against-the-infinite-lattice-evolution).
Require a successful compiler exit and check the printed axiom list against
`propext`, `Classical.choice` and `Quot.sound`. A successful generator exit alone only
means a candidate file was written. Always use a fresh path. An existing file is never
overwritten.

The generator compares the request and scale, validates the ticks and ignores the plan.
It permits real and imaginary endpoints only between minus the scale and the scale.
This is stricter than the Lean predicate. Endpoint inequalities alone can hold when
no amplitude fits the proposed centre and radius. The generated theorem uses HOP-E
to establish that the solution exists and is compatible.
Use the separate replay command for plan validation. Only the literal inputs and outputs
in a successfully checked theorem have the Lean guarantee. The JSON translation, Python
solver and search are untrusted. An unrelated, well-formed set of intervals enclosing
the same answer may work too. This does not certify the sparse algorithm, experimental
data, or boundary conditions on a finite device.

The search tries degrees 0 through 12 and stops before the stencil size to the power of
the degree exceeds 25,000. These are search limits. Kernel evaluation may still take
minutes or run out of resources. Exit 2 means invalid input or a file error. Exit 3
means unresolved within the budget, including some exact zeros and pure rotations for
which a Taylor remainder is too wide. A Lean error also leaves the candidate unresolved.
The theorem checks intervals for the specified model, without certifying uniqueness
of an inverse fit or physical accuracy.

Run the generator tests with
`python3 -IBS -m unittest discover -s experiments/ring-lab -p 'test_lean_witness.py'`.
These Python tests exercise the input and search boundaries. The commands above also
run the Lean check.

### Model and limits

The initial state is a unit impulse at `source`. Take $(Hf)(x)=\sum_z h_z f(x-z)$ in dimensionless units. The evolution is $\exp(iTH)$ with $T=$ `time` for `repository` and $T=-$ `time` for `physical`. Give a real diagonal and one orientation of each nonzero pair as `[offset, real, imaginary]`. The reverse coefficient is the complex conjugate. There are no finite boundaries, calibration errors or uncertain parameters in this model.

* Use integer coordinates of absolute value at most 128 for the source and detector, and at most 8 for each of up to four nonzero offsets.
* Supply time and coefficients as integers or rational strings such as `"-1/3"`. Reduced numerators have absolute value at most a million and positive denominators are at most a million. Each scaled pair obeys $|\Re(Th_z)|+|\Im(Th_z)|\le16$ and $|Th_0|\le16$.
* Request 1–18 digits. The maximum free-order cutoff is 96 and each retained order has absolute value at most 256. The evaluator tests up to 192 candidate remainders per factor. The CLI reads up to 64 KiB per ASCII JSON document and rejects duplicate keys and floating-point numbers.

### Derivation and checks

Put the offset vectors in the columns of $Z$ and let $d$ be detector minus source. All translations commute. Expand the two exponentials for each conjugate pair and collect terms by the difference $n$ of their indices. Absolute convergence follows by bounding the product of absolute sums by $\exp(2\sum_z |Th_z|)$ over the listed orientations. Multiply by the diagonal phase and sum products over integer tuples satisfying $Zn=d$. For $w=Th_z$ each factor is

$$
 (i w_{\rm dir})^p\sum_{j\ge0}\frac{(-|w|^2)^j}{j!(p+j)!},
 \qquad p=|n|,
$$

where $w_{\rm dir}$ is $w$ for nonnegative $n$ and its conjugate otherwise. The coefficient is a Fourier mean of a function of modulus one, so its modulus is at most one. It is also at most $|w|^p/p!$ by the [Poisson integral for Bessel J](https://dlmf.nist.gov/10.9.E4), bounding the oscillating factor by one and evaluating the beta integral.

With independent columns there is at most one tuple. With one free order each integer assigned to it determines at most one tuple. Write $x=|\Re w|+|\Im w|$ for that column. Beyond $|n|\le N$, the ratios in the factorial majorant are bounded by $x/(N+2)$. For $x<N+2$ the omitted absolute sum is therefore at most

$$
 \frac{2x^{N+1}}{(N+1)!\,(1-x/(N+2))}.
$$

An empty retained list can still have a nonzero tail. Generation uses fraction-free elimination, pivoting larger rates first. Replay checks a nonsingular minor, span of the free column, divisibility and every original equation. It compares the entire ordered list and rounds the tail bound up to ticks of $1/g$, where $g=10^{\mathrm{digits}+14}$.

For each pair the first omitted decreasing alternating term bounds the remainder. For the phase the Taylor integral remainder has the same first-omitted-term bound because the derivatives of the complex exponential along the real phase have modulus one. Stop at error at most $1/g$ and floor both components, adding less than $2/g$ in complex modulus. Expanding a product of exact factors plus their errors gives radius $L((1+3/g)^{m+1}-1)$ for $L$ retained tuples and $m$ pairs including one further factor for rotation. Add the omitted tail, square the component intervals allowing for zero crossings and intersect probability with $[0,1]$ by unitarity.

The tests compare to direct lattice walks with a separate Taylor remainder. For a degree $j$ approximation, unitarity bounds the remainder by $M^{j+1}/(j+1)!$ with $M$ the sum of absolute real and imaginary parts of **all** scaled hops, including the diagonal and reverse hops. For amplitude error $e$ the probability error is at most $e(2+e)$. The tests also enumerate bounded cubes of orders and alter replay records. The repository's [numerical replay](../README.md#replay-the-numerical-studies) runs those tests and [512-bit Arb comparisons](references.py) at small and large orders.

## Check the sparse series itself

Use the same source, detector, signed time and output files as in
[the detector check](#check-a-detector-result-in-lean). From the repository root,
run these commands in the same shell with a fresh destination.

```sh
python3 -IBS "$lab/order_witness.py" --reading "$work/request.json" "$work/output.json" "$work/Orders.lean"
cat "$work/Orders.lean"
lake env lean -DautoImplicit=false "$work/Orders.lean"
```

Read the literal constants before accepting the result. Check the exit code
and each printed axiom list. For the example, `SparseOrdersWitness.reading`
gives all six endpoints in the table above, now for a sum over **all** integer
tuples. The retained list is (3,−1), (1,0), (−1,1). The second coordinate is
the key. Both signs of the omitted orders contribute to the error budget.

1. `geometry`, `rowEquality` and `complete` check the displacement, the
   scaled inverse and the actual ordered list against the literal columns.
   A separate rational elimination carries an identity matrix through row
   operations. The integer solver and the independent minor checker are
   still run. Lean needs only the resulting inverse and the data being checked.
2. Each `scale` lemma checks the signed time convention on the displayed
   complex weight. Each `factor` lemma bounds one rounded coefficient
   against its infinite signed series. The first omitted index comes from
   direct factorial terms. Lean verifies the ratio, omitted term and rounding.
3. With `--reading`, the proof uses the zero-term partial sum to bound
   **every** signed coefficient for each small hop. The directed multiplier
   has norm at most the coordinate mass to the absolute order. The resulting
   factorial estimate supplies the exterior bound and a unit bound. A
   separate complex exponential Taylor estimate checks the rounded rotation.
4. The proof checks the center as a sum of products, including the rotation.
   It proves summability, charges the rounded tail budget, verifies that
   the error disk lies inside the unit disk and applies SPARSE-READ. The
   final statement includes midpoint errors and full widths.

The two generated proofs have different subjects. `Detector.lean` checks the
infinite-lattice evolution via a walk polynomial. `Orders.lean` checks the
signed series. Overlapping or identical intervals for the two quantities
do not prove the Fourier identity between them. Neither theorem verifies
the JSON parser, planner or executable for arbitrary requests. The caller
must bind the displayed constants and the displayed conclusion to the
intended question. No public certificate gate has changed.

Without `--reading` the file stops at order completeness, the conditional
estimate, scaled weights and individual pair errors. At zero time the
normalised model drops all pairs. Example generation limits the cutoff,
absolute retained orders and pair truncation indices to 12, with at most
32 distinct pair evaluations. The reading option additionally needs active
pairs, coordinate mass at most one per scaled hop, at most nine rows, a
successful phase check through 14 Taylor terms and enough room inside the
unit disk as measured by the sum of absolute center coordinates plus radius.
The program returns 2 on invalid data or file errors and 3 on a resource or
scope limit. A generated proof can still fail to compile. No check is accepted
until the candidate passes Lean. Use a new path for every run.

Run the arithmetic and generator tests from the repository root with
`python3 -IBS -m unittest discover -s experiments/ring-lab -p 'test_order_witness.py'`.
They are part of `make research-check`. A separate Lean check is required
for each generated instance.

## A six-site periodic example

[SixSites.lean](SixSites.lean) uses the same hopping weights and time as the
example above. From the repository root run
`lake env lean -DautoImplicit=false experiments/ring-lab/SixSites.lean`
after building OscInt. Check the printed dependencies of `SparseDetector.device`.
The ring has period six, hop radius two and detector displacement one.
At walk degree two the strict condition is 2 × 2 + 1 < 6. At period five
two negative hops of length two already contribute at the detector.

The proof uses the walk certificate on the infinite lattice and ORD-PERIOD.
The two-tail comparison gives amplitude error at most 0.00000005.
The detector on the lifted periodic recurrence has the following enclosures.

| Observable | Lower bound | Upper bound |
|---|---:|---:|
| Real component | 0.00049995 | 0.00050105 |
| Imaginary component | 0.00099895 | 0.00100105 |
| Squared modulus | 0.000000999 | 0.000002001 |

This applies to the stated periodic model with every offset retained.
A device with open edges or uncertain couplings needs a separate analysis.
