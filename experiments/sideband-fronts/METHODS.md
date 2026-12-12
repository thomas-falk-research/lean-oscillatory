# What the calculation bounds

Research note, 11 December 2026. All new derivations here are on paper. The numerical implementation trusts Python, FLINT/Arb, the formulas and input interpretation. No formal verification or human review of this extension has taken place.

## One Fourier convention

Write brackets for the average over a period. Define

    c_n = < exp(i [a sin x + b sin(2x) − n x]) >,    n integer, a,b real.

This is a real generalized Bessel coefficient. It is the field of a lossless two-tone phase modulator with unit input, and also the complex amplitude (real in this gauge) for a continuous-time walk on the infinite line. In the OscInt convention u′ = iHu with convolution h(z)u(j−z), use time 1, h(+1)=−ia/2, h(+2)=−ib/2, conjugate reverse hops, and n = target − source. Time can instead be absorbed into a and b. Negate the coefficients when writing the physical Hamiltonian in iψ′ = H_phys ψ. Substitution x = −k in FRG-K gives the displayed average. Replacing time by its absolute value in the phase changes the answer. The growth estimate for the symmetric contour must use absolute values.

The existing Lean [FRG-K statement](../../OscInt/Statements/FiniteRange.lean) gives the kernel representation under its hypotheses. [PA-T](../../OscInt/Statements/PeriodicAnalytic.lean) bounds the normalized periodic trapezoidal error by 2M/(exp(Kh)−1) in a strip of half-width h. [FR-P](../../OscInt/Statements/FiniteRing.lean) concerns a specific Laplacian. [CONE-A](../../OscInt/Statements/FiniteRangeCone.lean) has |time| in its exponent. None of these statements validates this implementation. The analytical bridge to PA-T, numerical rounding, the optical apparatus, measurement processing and all the new inequalities below remain outside those proofs.

## Shift, pair and omit

The entire periodic integrand allows translation to x−ih. On x−is its log modulus is

    L_s(y) = a sinh(s) y + b sinh(2s) (2y²−1) − ns,    y = cos x.

The vertical sides cancel because n is integral. On the closed strip 0 ≤ s ≤ 2h, periodicity and the maximum modulus principle put the maximum on the two horizontal edges. One can equivalently work on the closed annulus in exp(ix). Thus log M = max(0, max L_2h). Evaluating a quadratic on [−1,1] only requires both ends and the vertex if concave and inside. The code first reflects x to make n nonnegative, then translates by π for a negative fundamental, multiplying by (−1)^n. The comparison route stays on the real axis and uses log M = |a|sinh h + |b|sinh(2h) + |n|h. This is the symmetric strip alternative, with the same conjugate-pair savings as the shifted rule.

On the shifted grid the phase is a cosh(h) sin x + b cosh(2h) sin(2x) − nx. Opposite nodes are conjugates. For the nodes with principal angle of magnitude at least θ, the omitted contribution to the **normalized average** is at most exp(max L_h on [−1, cos θ]). The fraction omitted is ≤1. Binary search finds a sufficient cutoff. Node 0 and the even-grid Nyquist node have multiplicity one. No infinite tail is estimated from successive numerical agreement.

For target width w, each of alias and omission has a budget w/8. The implementation uses 176-bit balls, checks the analytic errors again after choosing an integer grid, inflates the result by their sum and checks the final width. A poor floating-point planning choice can lose work. It cannot authorize returning an unchecked grid. The CLI's cap counts retained paired-node evaluations, excluding planning, bounds, and grid metadata. It is neither a memory limit nor a time limit. The current parameter cap is 10^12. Relative error at a zero is uncontrolled.

## A finite bound through coalescence

Here is a falsifiable sufficient condition for small work. For a ≥ 32 let h=a^(−1/5), b=−a/8+d and n=3a/4+2d+e an integer. Suppose

    |d| ≤ 0.01 h^(−3),       |e| ≤ h^(−1).

Then a shifted trapezoid with K=ceil(44/h), retaining principal angles |x| < 8h, has absolute analytical error below 1.3×10^(−13) at **at most 57 paired evaluations**. This counts integrand samples in exact arithmetic. Bit cost, precision to resolve cancellation and planning costs are separate. The implementation chooses K from the actual quadratic maximum and checks the actual omitted set, so its counts can differ from this sufficient construction.

To verify the estimate, write r=|y−sech s|. For d=e=0, completing the square gives

    L_s(y)/a = g(s) − (sinh s cosh s) r²/2,
    g(s) = sinh s (cosh s/4 + 1/(2 cosh s)) − 3s/4.

Indeed g(0)=0 and g′(s)=sinh⁴(s)/(2 cosh²(s)). For 0≤s≤1, sinh s ≤ s cosh s and cosh²(1)<2.5, so g(s)≤s⁵/4. The perturbation is d[sinh(2s)(2y²−1)−2s]−es. Use sinh(2s)≤4s, sinh(2s)−2s≤16s³/3 by Taylor, and 1−y²≤2(1−y)≤2r+s² because 1−sech s≤s²/2. With D=|d| the absolute d term is at most 14Ds³+16Dsr. Completing another square bounds 16Dsr by asr²/4+256D²s/a. Therefore

    L_s ≤ as⁵/4 + 14Ds³ + 256D²s/a + |e|s − asr²/4.

At s=2h this is at most 8+1.12+0.0512+2 <12. PA-T gives error ≤2 exp(12)/(exp(44)−1). At s=h and 8h≤|x|≤π, r≥(128/π²−1/2)h² from 1−cos x≥2x²/π². Hence L_h≤1.4156−(128/π²−1/2)²/4 <−37. If 8h>π nothing is omitted. The number of nonnegative retained grid indices is ≤ceil(8hK/(2π))≤ceil(8×44.5/(2π))=57. This also covers a saddle displaced between grid nodes. For fixed |b/a+1/8| away from zero the hypothesis eventually fails.

With b=−a/8 the phase derivative per unit a is 3/4−(1−cos x)²/2 before subtracting n/a. At n=3a/4 the leading phase is −ax⁵/40. For b=0,n=a the leading phase is −ax³/6. Rescaling gives the benchmark Γ(1/p)cos(π/(2p))q^(1/p)/(πp) for a^(1/p)c_n, with (p,q)=(5,40) or (3,6). These asymptotic benchmarks are diagnostics. They do not enter the finite enclosure. A fifth-order phase here corresponds to the one-variable A4 normal form. It does not settle the repository's two-dimensional triangular A5 question.

## Independent calculation

On the real midpoint grid, truncate exp(iP) after degree m−1 for P=a sin x+b sin(2x). The truncated integrand after modulation has frequencies ≤2(m−1)+|n|. A strictly larger grid integrates it exactly. Both the grid and the integral differ from their truncated versions by at most (|a|+|b|)^m/m! each by the real Taylor integral remainder. This justifies the reference in fronts.py without any contour bound. A double-precision FFT uses neither Arb nor the error bound. The exact small rational recurrence and the six public workflow calls check phase and hopping orientation. Bessel identification for USER-SIM-1 uses the separate analytic gauge exp(−it/3)((1+2i)/√5)^n J_n(√5 t).

## Optical model and uncertainty

The PM voltage v is RMS divided by Vπ, δ=√2 πv. MZM drive β is a peak phase index in radians before splitting, m=β/√2. Differential bias φ and RF phase errors ρ, σ are radians. The ideal output is

    E(x)=cos(φ/2−m cos x) exp(i[δ sin(x+ρ)+b sin(2x+σ)]).

The line order uses the positive-frequency convention in which the reported bright first sideband is +1. The measured comparison fixes φ=π/2, β=0.98, b=ρ=0. Each arm has an exponential of a trigonometric polynomial. In the unit strip, log M ≤ (|δ|+|m|)sinh(1)+|b|sinh(2)+|n|, also for the average of both arms. Every reported optical interval includes quadrature error and roundoff. Nominal p_n=|<E exp(−inx)>|² is a fraction of input corrected for insertion loss. For one tone at the nominal phases it is J_n(R)² cos²(φ/2−nα), R²=δ²+m², α=atan2(m,δ). This independently checks the numerical field. The power sum is 1/2 at quadrature. Away from quadrature the sum can change.

### A necessary bias identity

At fixed single-frequency drive, even arbitrary static sinusoidal modulation and constant complex gain in each arm give line amplitudes of the form

    A J_n(r) exp(inθ) + B exp(iφ) J_n(s) exp(inψ).

Here A,B are fixed across the sweep, and φ can depend arbitrarily on voltage. By J_−n=(−1)^n J_n, subtracting opposite powers cancels the diagonal terms. Each difference D_n=P_+n−P_−n equals a constant times sin(φ+arg(B conjugate(A))). A common throughput or normalization that varies by row multiplies all D_n equally. Hence (D_1,D_2) lies on a fixed line through zero, including the vertical case. Static pairwise gains common to both signs preserve this test. Unequal gains within a pair, backgrounds, additional tones or drift can break it.

With absolute per-cell tolerance ε each difference can move by 2ε. Writing slope as sign×t/(1−t), 0≤t≤1, feasibility needs |(1−t)D_2−sign×t D_1|≤2ε in every row. The minimum over both signs is computed by rational linear inequalities. At a fixed sign, every decreasing and increasing pair of affine residuals has a supporting lower bound at its intersection. Together with the individual minima on [0,1] these bounds suffice by interval intersection. bias.py verifies the resulting minimizer and a slightly smaller infeasible tolerance independently. review.py also solves the two linear programs. This is the exact threshold for the relaxed line identity. It omits positivity and other model constraints. Passing only makes this test inconclusive.

### Balanced-pair design

Define S=4 min(p_0,p_+1). At nominal quadrature S is twice the weaker power relative to total output. The factor four stays fixed during stress tests, even when total output changes. All comparisons use a phase RMS cap of 1.1 rad on the common PM. A two-tone waveform has RMS √((δ²+b²)/2). Actual RF watts and loss versus frequency are unknown.

For a general one-tone phase u sin x+v cos x put r²=u²+(v−m)², s²=u²+(v+m)². Adding the arms gives

    4p_0 = J_0(r)²+J_0(s)²,
    4p_+1 = J_1(r)²+J_1(s)²+4um J_1(r)J_1(s)/(rs).

On a coefficient box of Euclidean radius R about its center, either amplitude changes by ≤R/2. Indeed the phase difference has RMS ≤R/√2, the envelope has RMS 1/√2, and the exponential is 1-Lipschitz on real arguments. design.py covers the disk u²+v²≤2×1.1² by recursive subdivision, discarding boxes entirely outside or with one line satisfying (2|c_center|+R)²<0.945. Failure to close any box aborts. This gives a global upper bound for **all** one-tone phases at this fixed MZM. The two-tone parameters are feasible proposals found by balancing the two lines and searching the second index. No global optimum is asserted for them.

A second ceiling allows any common phase whatsoever. For A(x)=cos(π/4−m cos x), nonnegative and even decreasing on [0,π] for this m, align the two line coefficients independently. The triangle inequality gives |c_0|+|c_1| ≤ max_γ 2<A(x)|cos((x−γ)/2)|>. The maximum is at γ=0 by writing both nonnegative functions as integrals of their level-set indicators. The intersection of any two arcs is largest with coincident centers. Hence S≤4<A(x)cos(x/2)>² on [−π,π], attained by the periodically reset half-ramp exp(ix/2). Its discontinuity requires unrestricted bandwidth. This is a mathematical benchmark.

The six independent stress radii are 0.002 in PM rms/Vπ and 0.01 rad each in β, φ, ρ, b and σ. Interval evaluation on all 64 half-boxes bounds the two-tone score throughout their union. As zero error is allowed, the nominal single-tone ceiling also bounds any guaranteed worst-case single-tone score from above. This is a minimax comparison at specified nominal MZM settings. It does not order the two waveforms at every common error realization. No tolerance is inferred from the experimental data.
