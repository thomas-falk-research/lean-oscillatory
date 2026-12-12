<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
SPDX-License-Identifier: CC-BY-4.0
-->

# A detuned fifth-order front in 19 to 22 paired samples

[quintic.py](quintic.py) encloses the real coefficient

    c_n = average over one period of exp(i(a sin x + b sin(2x) − n x)).

This is the two-sine [sideband and infinite-line walk](../sideband-fronts/METHODS.md) convention. Supply the actual sine amplitudes. The two primitive coefficients used by [flat.py](flat.py) would be a+8b and −6b. Each method has its own admissible window. The absolute component width here is at most 10⁻¹². These are sample counts, without setup or bit costs. The calculation uses Python and FLINT/Arb. It has no Lean or apparatus validation.

## Try it

Use the [research environment](../README.md#replay-the-numerical-studies). From this directory run

    python3.14 -IB check_quintic.py
    python3.14 -IB test_quintic.py -v
    python3.14 -IB quintic.py -- 98304 131072 -16384
    python3.14 -IB quintic.py --cap 18 -- 98304 131072 -16384

The first command verifies the complete window in four tiers. The third uses 19 conjugate pairs out of a grid of 310 and returns inclusive endpoints [55097638704134879,55097638704394880] in units of 10⁻¹⁸. The final command refuses the cap with exit 3. Use -- before positional arguments, particularly for negative fractions. The CLI takes the site first. In Python the arguments follow the coefficient convention.

    import quintic
    result = quintic.enclose(131072, -16384, 98304)
    print(result["amplitude"], result["unit"], result["samples"])

Use integer site and exact integer, rational or short decimal amplitudes. The [parser](flat.py) accepts strings with up to 64 characters, digits before any decimal point and no exponent. Reduced denominators are at most 10²⁴ and absolute parameter values at most 10¹². The optional integer sample cap ranges from 0 to 10⁶. Invalid data give exit 2. A missed window, insufficient cap or unresolved width gives exit 3. Near zeros a small absolute error does not imply useful relative accuracy.

## Sufficient count

For n<0 first negate a, b and n by reflection. For a<0 then negate only a and multiply the answer by (−1)ⁿ by translation through π. Apply these identities to the integral before constructing the grid. In the resulting coordinates require

    a ≥ 32,      h = a^(−1/5),     b = −a/8 + D/h³,
    n = 3a/4 + 2D/h³ + E/h,        |D| ≤ 1/100,    |E| ≤ 1.

Select the first row with h at most the indicated limit. Both the window and grid size are decided by exact fifth powers.

| h at most | retained pairs m | deeper shift β | scaled count τ | sampling shift λ |
|---:|---:|---:|---:|---:|
| 0.20 | 19 | 2.73 | 29.35 | 1.055 |
| 0.37 | 20 | 2.84 | 28.80 | 1.073 |
| 0.45 | 21 | 2.88 | 28.35 | 1.09 |
| 0.50 | 22 | 2.90 | 28.10 | 1.10 |

Use K=ceil(τ/h). Average at angles (2j+1)π/K on the line shifted down by iλh. Keep j from 0 to m−1 and their conjugates. Since K>2m, all kept pairs have multiplicity two. When K is odd the singleton at π is omitted. The total analytical error is below 1.30×10⁻¹³ by the following argument and finite check. The evaluator adds this entire allowance after rounding out its 176-bit sum.

### Aliases

Let F be the integrand including modulation by −n. On the contour displaced by −irh write L for log |F|. If P bounds L at r=β, the two tails contribute at most

    1/(exp(λτ)−1) + exp(P)/(exp((β−λ)τ)−1).

Indeed the Fourier series is absolutely convergent on the sampling circle by analyticity on a larger annulus. Only multiples jK of the frequency survive the average, with factors (−1)ʲ from the offset. Downward displacement multiplies them by exp(jKλh). Negative modes have real-axis coefficient bound one. Positive modes have coefficient bound exp(P−jKβh) by contour translation. Sum the geometric bounds and use Kh≥τ. The constant term is c_n.

### Stable bounds for both contours

Put t=h², z=(1−cos x)/t, S=sinh(rh)/h, T=sinh(2rh)/h. Expansion of both harmonics gives

    A = (T−2r)/t,    B = (T/2−S)/t,    C = −(S−T/8−3r/4)/t²,
    L = −T(1/4−2tD) z² + (B−4DT) z + DA − C − Er.

Maximize in D at the two endpoints by affinity, and take E=−1. For the alias bound take the unrestricted quadratic maximum. For omissions evaluate the quadratic at a lower bound for z after verifying negative derivative there. Its leading coefficient is negative throughout.

The [finite check](check_quintic.py) avoids cancellation down to h=0. For U_j=r^(2j+1)/(2j+1)! the coefficients of t^j for T,A,B,C respectively are

    2^(2j+1) U_j,    2^(2j+3) U_(j+1),    (4^(j+1)−1) U_(j+1),    (4^(j+1)−1) U_(j+2).

Each sequence is positive. From j=18 onward successive terms including t have ratio at most 5r²t/((2j+2)(2j+3)) < 1/2 for r≤3 and t≤1/4. Bound the remainder by twice the first omitted term. These continuous extensions also cover the limiting point zero.

### Omitted samples

On a subinterval of a tier with upper endpoint H, define c=(2j+1)π/(τ+H). Any omitted principal angle at index j or farther has magnitude at least ch since Kh≤τ+H. For j=m through m+4 the checker verifies cH<π. Consequently

    z ≥ (1−cos(ch))/h² ≥ (1−cos(cH))/H²

by monotonicity of sin(v)/v on the relevant range. For each of the first four discarded pairs bound its normalized contribution by 2H/τ times the exponential of its log bound. All remaining discarded nodes together cost at most the exponential for j=m+4, since the total fraction is at most one. This includes any singleton.

The check bisects until the sum of the two alias bounds and the omission allowance is strictly below the target on every closed subinterval. At 196 bits the run covers the four consecutive tiers with 5, 17, 8 and 9 subintervals, respectively. Their largest upper bounds in units of 10⁻¹³ are below 1.292, 1.272, 1.223 and 1.140. An inconclusive interval at the depth cap stops the check.

## Comparison

The earlier [57-pair guarantee](../sideband-fronts/METHODS.md) is sufficient. Its adaptive implementation usually uses far fewer samples. For an explicit comparison use a=k⁵ with k in {3,7,13,31,79,179,241,251} and D in {−0.0099,0,0.0099}. Take n at both admissible extremes and at the center rounded to the nearest integer, ties to even. For each order check all four reflection and π-translation variants. Compare with [waves.coefficient](../sideband-fronts/waves.py) in its default mode at width 10⁻¹².

For these 72 configurations and their sign variants, the midpoint rule used 5,508 pairs versus 6,576 in 288 calls. The new intervals and the earlier ones all contained narrower full-grid references at 224 bits. The [small independent tests](test_quintic.py) also use a real grid and Taylor tails. Sign variants are correlated checks. No bound on runtime, no relative-error comparison, no optimality claim and no increased instrument bandwidth follow from these counts.
