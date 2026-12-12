# Evidence, prior work and open checks

12 December 2026, Europe/Berlin. [Research questions](review/QUESTIONS.md) · [Later grid question](review/EVEN.md) · [Timing design](review/TIMING.md) · [Replay](verify.py)

### How strong is the evidence?

These are computer-assisted arguments for review. The case for the constants
depends on the mathematical inequalities in [CONSTANTS.md](CONSTANTS.md)
as well as the programs. No Lean proof has been added. One assistant
developed all the new arguments, wrote both computation paths and ran
the adversarial checks. Their mathematical and implementation differences
are useful for detecting mistakes. They share definitions, candidate centers,
a host and, except for the integer path, much of the numerical library.
There has been no independent human review, blind replications, or hardware
experiment. Repeating a calculation checks reproducibility. It cannot
establish priority or rule out a shared conceptual error.

### Closest work found

- The [earlier OscInt packet](../real-lattice-peak/README.md), particularly
  LIMITS.md, posed the optimal finite-time coefficient with the leading
  Airy value fixed. It already gave a sufficient 0.59 above 64 and
  computed a gap $1/\pi$ between upper limits. Its single-term maximum
  and the specific function to optimize here differ. Its numerical replay
  is in [the previous log](review/previous-replay.log). The
  [copied point evaluator](reference/legacy.py) matches the hash of
  `front.py` in [the original manifest](reference/prior.sha256).
  The previous work and its attributions are included separately.
- [Landau's 2000 survey](https://ejde.math.txstate.edu/conf-proc/04/l1/landau.pdf)
  and [the underlying paper](https://doi.org/10.1112/S0024610799008352)
  discuss sharp one-term Bessel bounds and their lattice application.
  [Korotyaev and Møller](https://arxiv.org/abs/1701.03605) give weighted
  estimates for discrete evolution. These are crucial controls at integer
  orders. At a noninteger frequency there is an extra term in (1).
  [NIST DLMF §10.19](https://dlmf.nist.gov/10.19#E8) documents Airy
  transitions. The leading Airy constant, cubic transition, Schläfli
  integral and Miller recurrence are classical. Links to the formulas
  are embedded at their use in the proofs.
- [Harris, 1978](https://www.scp.byu.edu/docs/pdf/Harris1978windows.pdf)
  discusses windowing and scalloping in harmonic analysis.
  [Ransom, Eikenberry and Middleditch, 2002](https://arxiv.org/abs/astro-ph/0204349)
  treat interpolation and interbinning in time series.
  [Jetter, Pfander and Zimmermann](https://www.mathematik.uni-marburg.de/~pfander/pubs/crestfactor.pdf)
  compare continuous and sampled maxima of trigonometric polynomials.
  Our proposed rule optimizes the **additive**, scaled loss for a
  specific family of phase-modulated records. Generic sinusoid scalloping,
  a relative norm comparison, or a worst case over all trigonometric
  polynomials are different optimization problems.
- [Trefethen and Weideman](https://doi.org/10.1137/130932132)
  discuss Fourier aliasing and the trapezoidal rule.
  [Frigerio et al.](https://arxiv.org/abs/2106.11685) study phase-dependent
  transport on cycles. Cancellation at an opposite site has related
  precedents. Formula (5) specifies both the sampling convention and
  the correction at noninteger orders. [De Boor](https://arxiv.org/abs/math/0502036)
  supplies the interpolation identity used in the grid argument.
- The trust base for ball arithmetic includes
  [Johansson's Arb work](https://arxiv.org/abs/1611.02831) and
  [his integration algorithm](https://arxiv.org/abs/1802.07942).
  The programs rely on correct outward rounding and library functions.
  The integer-only compact exclusion has a smaller trust base and still
  needs the analytic tail, the Airy bound and local checks for the conclusion.
- Recent search leads included [Kuyanov, Drmota, Skopenkov and Ustinov,
  23 November 2026](https://arxiv.org/abs/2611.30403), whose abstract
  addresses uniform Airy and gamma transitions for a discrete quantum
  walk, and [Kim, 2 December 2026](https://arxiv.org/abs/2612.04101),
  whose Bessel kernels concern higher-rank trace formulas. Neither
  abstract gives a direct comparison for this particular fixed-window
  maximization.

The search included recent date filters in December 2026, exact strings
of the candidate digits, discrete Schrödinger estimates, Bessel extrema,
finite Fourier transforms, frequency-modulated spectra, scalloping,
offset grids, oversampling, chiral cycles and alias summation. No source
located in that search established priority for the specific constants
or grid rule here. A result in another normalization, or a work on optics,
interpolation or signal processing under other terminology could predate
them. The search has indexing delays and incomplete coverage. There is no
claim to a complete review through the current hour.

### Cross-checks

| Subject | First route | Challenge |
|---|---|---|
| Discovery | [SciPy probe](results/scout.txt) and [Newton iterates](results/centers.txt) | Neither is used as a proof of globality. [Fixed centers](targets.py) are checked from scratch. |
| Finite exclusion | [134,056 vertices](results/cover.txt), integer Fourier residual, dyadic splits, interpolation of $tF$ | [Gauss rectangles](results/gauss.txt), 308 nodes, triadic splits, interpolation of $F$ plus comparator curvature, 34 direct integral checks |
| Peak localization | Direct integration of six moments and a dot-product Hessian | [448-node rule and log derivatives](results/local.txt), derivative bounds on a whole square, both coordinate signs |
| Infinite tail | [Airy calls and recurrence](results/tail.txt), 512 cells, moment bound by log convexity | [Gamma-series solution](results/second-tail.txt), 1,000 cells, direct gamma moments and regrouped signs |
| Phase extrema | Harmonic comparison with two displaced test points | [Alternative phase variables](results/phase.txt), mesh, second-derivative test and 1,471 boxes |
| Frequency grids | [Binary and ternary cell searches](results/sampling.txt) | [Derivative root and Taylor series](results/grid.txt), angles checked twice for $2\le q\le7$, [finite stress cases](results/offset.txt) |
| Continuous peak solver | Joint polynomial and binary search | [Slope-1/2 contour and trisection](results/recheck.txt), 140 point checks and 14 continuous and quarter-bin comparisons, [edge cases](results/adversary.txt) |
| Finite record | Reflected Bessel images and exact partial fractions | [Two direct sums and geometric integral](results/recheck.txt), extreme $t$, near-integer probes, both parities. The [figure](results/midpoint.svg) has 194 image comparisons and 14 direct checks. |
| Thresholds | Integer cubes and binary search | [Ball checks](adversary.py) at the returned threshold and its predecessor within the domain |
| Speed | [720 timed calls](BENCHMARK.md) in two batches | CPU and wall clocks, original and extracted run, per-method and fastest-in-block comparisons. [Verifier](verify.py) separately counts winners. |

### Failure log and repairs

- In the exploratory all-cell search, squaring an interval that straddled
  zero via an exponentiation path returned an indeterminate result at
  $q=5$. The final score uses multiplication. Both subdivision schemes
  were rerun. Injected sign, coefficient, normalization and truncation
  errors, omitted fractional terms and invalid domains are exercised by
  [recheck.py](recheck.py).
- At $t=10^{18}$ a secondary test multiplied a small gain difference by
  another factor of $t$. The production response interval was too wide
  to settle the diagnostic inequality below 4. An exploratory upper
  estimate reached roughly 10.8. The real-axis geometric integral resolves
  the diagnostic near 1.2. The response itself must still pass the original
  radius and overlap tests. The code checks that inequality at three times
  only. There is no extrapolated error constant of 4 for all times.
- A draft error estimate bounded $|\Im z^3|$ by 729 on the wider ellipse.
  Its direct quadrature budget was about $3.23\cdot10^{-39}$, above the
  $10^{-39}$ allowance. Splitting the ellipse at real part 7 reduces
  the bound to 583.2. [Exact rational and ball versions](results/bounds.txt)
  both fit the allowance. The [corrected proof](ALGORITHM.md) also uses
  the larger of the two radii in its exterior Cauchy estimate.
- [The initial 6,000-point search](review/block-only.txt) was refined
  by local rotation returns. The late witnesses deliberately target
  extremal phases. They give no evidence of typical losses.
- At $q=10^{18}$ a first bisection stopped before resolving the small
  displacement. Even after resolving it the separate parity diagnostic
  was poorly conditioned. The final method uses up to 248 bisections.
  The alternate trisection first lost the shared uncertainty in $a$
  by subtracting two close scores. It now factors the difference of the
  two parabolic terms before enclosing it. Both paths check the result.
- The warm comparison at $10^{12}$ varied and one cold record comparison
  reversed direction. [All trials](results/paired.txt) are retained.
  Software-development incidents here are retrospective notes. The raw
  terminal streams of every discarded exploratory run were not preserved.

### What is frozen

[Initial questions](review/initial.sha256), [timing plan](review/timing.sha256)
and [grid challenge](review/even.sha256) have local digests. The grid
extension followed the original search. [The earlier code manifest](review/code.sha256)
identifies the timed files and [their first extracted repeat](review/repeat.log).
The final manifest covers the additional checks, processing, proof notes
and all raw results. These hashes detect changes to a retained copy.
They do not supply a trusted timestamp or external attestation.

The highest-value outside review would reconstruct the endpoint identity,
perturb the partition boundaries, derive the chord-attainment condition
independently and try a fresh numerical library at the two coarse grids
and the three candidate maxima. In particular, check the sign of the
reflected phase and whether an intended instrument uses the stated time origin.
