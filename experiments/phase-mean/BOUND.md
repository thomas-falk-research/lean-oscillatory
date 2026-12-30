<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
SPDX-License-Identifier: CC-BY-4.0
-->

# Recovering a phase average after flagged losses

This paper argument accompanies the [phase planner](README.md). It was developed with AI assistance. It makes no claim to priority, formal verification or laboratory validation.

## What the budget guarantees

Consider a fixed nonzero finite positive mixture of translates of

    P(q,t) = (1−q²)/(1−2q cos t+q²),     0 ≤ q ≤ Q < 1.

The two geometric series give Fourier coefficients q raised to the absolute index. Each profile has mean one, so the mixture mass M is the power averaged over a full revolution. Allow arbitrary positive scale. Each report is the true power times a factor in [1−δ,1+δ], with 0≤δ<1. The factor may change at every reading.

A deterministic policy may choose each phase from previous results. Each attempt costs one. At most k attempts are immediately flagged lost with no power information. For at most N attempts let m=N−k>0. Among policies required to estimate M on all admissible histories, the smallest worst-case relative error is

    r = Q^m,     C = (1+r)/(1−r),     L = (1−δ)/C,     H = (1+δ)C
    E = (H−L)/(H+L) = (2r+δ(1+r²))/(1+r²+2δr).

The same worst case holds with one unknown common factor. This is a result for real powers, exact angles and real-valued estimates. With no guaranteed success, the empty power record permits every M and precludes error below one.

### Upper bound and search

Visit m equally spaced phases, retrying each lost slot before advancing. Averaging one profile kills all Fourier indices except multiples of m. The resulting average is P(q^m,m times the phase offset), between 1/C and C. Thus the mean Y of the successful reports gives M in [Y/H,Y/L]. The unscaled estimator Y can err by H−1, attained by one aligned peak and maximal gain.

For any positive interval [l,h], the estimate 2lh/(l+h) balances the two endpoint relative losses at (h−l)/(h+l). No interior loss is larger. Intersect the interval above with the ones from every smaller regular grid in these same readings. For each divisor n of m, stride m/n, use all residue classes separately with r=Q^n. This can only improve the error bound. An empty intersection disproves the assumptions.

The ratio H/L increases with r. For Q>0, E therefore decreases strictly to δ. At Q=0 the gain floor δ is achieved with one success. For target τ below one the exact test is

    (1−τ)(1+δ)(1+r)² ≤ (1+τ)(1−δ)(1−r)².

For the unscaled mean use (1+δ)(1+r) ≤ (1+τ)(1−r). Binary search gives the first sufficient m within capacity. The planner adds k to account for losses.

### Why adaptive angles cannot improve this guarantee

Follow any policy with its first k attempts lost and all subsequent powers one. Pad the successful angles arbitrarily to a list of m entries θ_j if the policy stops early. For Q>0 form the finite Blaschke product

    B(z) = ∏ (Q−exp(−iθ_j)z)/(1−Q exp(−iθ_j)z).

We have B(0)=r and B(Q exp(iθ_j))=0. On the unit circle its argument β has derivative Σ P(Q,t−θ_j)>0 by differentiation. Over a revolution β increases by 2πm. For each η equal to 1 or −1 there are m simple unit roots ξ of B(ξ)=η, even if some queries coincide. Give each a positive weight w=1/β′(arg ξ). Then

    (η+B(z))/(η−B(z)) = Σ w (ξ+z)/(ξ−z).

Indeed ξ B′(ξ)=η β′(arg ξ) makes the residues equal. The left side has at most m poles and is bounded at infinity since the numerator and denominator of B have leading coefficients of different moduli. The difference is constant, imaginary on the rest of the circle and real at zero, hence zero.

The real part of (ξ+z)/(ξ−z) is (1−|z|²)/|ξ−z|². At the queries each mixture with these weights and radius Q gives power one. At zero the two masses are C and 1/C. Scale the first mixture by 1/(1−δ) and the second by 1/(1+δ), with respective gains 1−δ and 1+δ. Induction gives identical observed histories, now with masses 1/L and 1/H. The best common relative error is E. When Q=0 the same argument uses two constant sources and the extreme gains. Any additional valid conflict test must preserve both histories.

## Screening adjacent contrasts

For two phases separated by d write s=sin(d/2) and b=(1−Q²)/(2Q) for Q>0. For one profile of radius q>0 the absolute difference divided by the sum has form

    |sin φ| s / ((1+q²)/(2q) − cos(d/2) cos φ)

for angular offset φ from the midpoint and 0≤d≤2π. Maximizing over cos φ gives at most s/√(b²+s²), increasing with q up to the stated bound at Q. A constant has zero contrast. A mixture preserves the bound by averaging with weights proportional to the pair sums.

Let A be the larger report times 1−δ and D the smaller times 1+δ. If A>D the true contrast is at least (A−D)/(A+D). Hence

    (A−D)²(1−Q²)² ≤ 16 Q² A D s².

This also handles Q=0. For adjacent slots use the exact s² at m=2,3,4,6. Otherwise use the upper bound (22/(7m))² from sin t≤t and π<22/7. The latter follows by integrating x⁴(1−x)⁴/(1+x²) from 0 to 1, which gives 22/7−π>0.

## Exact consistency on three equally spaced phases

This test decides whether **some mass** fits a triple with separately bounded gains. It does not determine the sharp mass interval. On a longer scan each triple is only a necessary check. All permutations of three positions preserve the model by rotations and reflection.

### Exact powers first

For Q>0 replace each q<Q atom by a mixture at radius Q with offsets distributed by the unit-mean profile of radius q/Q about the original offset. Circular averaging multiplies Fourier coefficients and gives the original profile. Thus it suffices to consider radius Q.

Write k=Q+1/Q>2 in this section only, and let ω=exp(2πi/3). For sorted true powers a≤b≤c put

    z = (k²−1)(a+ω b+ω² c)/(a+b+c) = x+i y.

For one atom with t=exp(iφ), z=k t+t⁻². To see this multiply each profile by the common denominator |1−Q³t³|². The three resulting powers are proportional to |1+Q t ω⁻ʲ+Q² t² ω⁻²ʲ|². Summing with weights ωʲ selects the terms (Q+Q³)t+Q²t⁻² and the plain sum selects 1+Q²+Q⁴. Mixtures give exactly the convex hull of this curve by weighting each atom by its three-power sum. The hull is compact. In the plane any finite combination can be reduced to at most three points by eliminating affine dependences, and these triples have compact parameter space. Thus limits from continuous averaging stay in the hull. Conversely each atom can be rescaled to a prescribed sum, and z and the sum determine the powers.

Here x is the smallest of the three real projections onto directions 1,ω,ω². If x≥−(k+1)/2 the point belongs to the triangle with vertices (k+1)ωʲ, all attained. For smaller x parametrize by u=cos φ. The curve has coordinates

    g(u)=2u²+ku−1,     ±h(u)=±(k−2u)√(1−u²).

The least projection is g(u₀) at u₀=max(−1,−k/4). Below this reject. Up to x=−(k+1)/2 the larger root u of g(u)=x is in [u₀,−1/2]. It gives the largest ordinate. Indeed on [−1,−1/2] the derivative of h has numerator 4u²−ku−2>0 over √(1−u²), and any smaller root in range lies there too.

On this arc h is concave since its second derivative is (6u−4u³−k)/(1−u²)^(3/2). The inverse of g on the increasing branch is concave too. The graph of h against x therefore has a concave extension to the right by its tangent at u=−1/2, the line y=(x+2(k+1))/√3. That line bounds every atom from above by projection on ω and |z|≤k+1. Hence no mixture exceeds the arc on the left. Reflection gives the lower bound. Conversely the segment at each x is attained by mixing the two reflected atoms.

We need |y|≤h(u). Write D=k²+8(x+1), T=k²+2x−1 and J=2(x²+y²)+6k²x+k⁴+k²−2. Substituting u=(−k+√D)/4 gives J≤k T√D, since h(u)²+x²=k²+1+2k(Tu−k(x+1)). Here T≥3(k²−4)/4>0. Accept J≤0 directly and otherwise square. All comparisons use rationals.

### Separately bounded gains

Sort the reports. The true powers are in ordered intervals [L_j,U_j] obtained by dividing by 1+δ and 1−δ. Sorting the true values still respects these boxes by exchanging inversions. The code scales all intervals by 1−δ², harmless because mass is free. Let A=U₁, C=L₃. If A≥C a constant fits, and for Q=0 this is necessary.

Suppose A<C. If a≤b≤c is any fit, increase a to A, decrease c to C, and clip b to [A,C], giving B in I=[max(A,L₂),min(C,U₂)]. This still fits. Indeed B/A≤b/a, C/A≤c/a and B/C≥b/c, A/C≥a/c. After normalization to unit sum, the new minimum is at least the old and the new maximum at most the old. Intersecting the plane of unit sum with those old coordinate bounds gives exactly the convex hull of the old permutations. At a vertex two bounds are active, giving a permutation, including ties. Mixtures and rescaling realize the new vector.

We need some feasible middle at fixed A,C. A single atom realizes their ratio if and only if

    k²(C−A)² ≤ 4(A²+AC+C²).

Indeed its unit direction t must satisfy 2(C e_c−A e_a)·t=k(C−A) for the corresponding probe directions e_a,e_c. If the inequality fails even the maximum single ratio is too small, hence so is every mixture ratio.

Otherwise take both unit solutions, counting a tangent twice, and rescale their readings to the same A,C. Their mean middle power is

    B₀ = AC(A+C)(k²+2) / [2(k²(C²−CA+A²)−(A+C)²)].

For a direct derivation the three reciprocals p=1/A, v=1/B, w=1/C of an atom are proportional to k minus twice the three cosine projections. Those projections sum to zero and their squares sum to 3/2. Hence k²(p²+v²+w²−pv−vw−wp)=(p+v+w)². Multiply by B² and use the sum of the quadratic roots in B. Distinct unit solutions give distinct middle powers since the normalized reciprocals recover the direction. The denominator is positive by k>2 and 4(C²−CA+A²)−(A+C)²=3(C−A)².

The feasible middle values form an interval by convexity and include B₀. They meet I precisely when the nearest point of I to B₀ is feasible. Apply the exact-power test there. This reduction uses unrestricted mass and independent gain choices. It can admit more triples than a single common gain.
