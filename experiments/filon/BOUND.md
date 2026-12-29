<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
SPDX-License-Identifier: CC-BY-4.0
-->

# Error of linear amplitude interpolation at monotone phase speed

This is a paper argument with a [finite calculation](check_bound.py). It concerns the [planner's assumptions](README.md) and carries no formal verification or priority claim. The first-order coefficient for the whole monotone-derivative class lies strictly between 0.3819370330 and 0.3819370331. Only the upper bound enters the planner.

## Panel reduction

Let $k=|ω|ν$, where $ν>0$ is the speed floor. On a panel of length $h$ translate the left endpoint to zero. For the chord $p$ of the amplitude, two integrations by parts give

$$
 f(x)-p(x)=-\int_0^h G_s(x) f''(s)\,ds,\qquad
 G_s(x)=\min\{x(1-s/h),s(1-x/h)\}.
$$

Thus it suffices to bound the absolute integral of each tent against the exponential and multiply by the local curvature mass. These bounds also test sharpness. Concentrate continuous nonnegative unit mass for $f''$ near an interior $s$ and integrate twice. Continuity in $s$ then gives errors arbitrarily close to that tent's modulus. On a uniform mesh take the largest panel bound times the **total** mass.

Scale the coordinate by $k$, writing $L=kh$, apex $a=uL$, $b=L-a$, and $w=u(1-u)$. The tent becomes $LwT$ in these units, where $T(x)=\min(x/a,(L-x)/b)$. End tents vanish. Reflection and complex conjugation of the kernel allow $θ'≥1$ nondecreasing. Remove a constant phase so that the integral of $T e^{iθ}$ equals its nonnegative real projection $P$. The bound per mass in original units is $LwP/k^2$. The desired first-order coefficient is therefore an upper bound on $wP$.

## Bounds used together

In phase coordinates the reciprocal speed $ρ$ is nonincreasing with $0<ρ≤1$. Write it as an integral over its superlevel sets, which are prefixes, including possible empty prefixes. An angular interval of length $s$ gives a complex chord of modulus at most

$$
 J(s)=2\sin(\min(s,π)/2).
$$

This function is increasing in the weak sense and concave. The mean angular length of the prefixes equals the physical length $t$ in scaled coordinates. Jensen's inequality gives $J(t)$ on any subinterval. A simpler estimate is twice the maximum reciprocal speed on that interval.

The tent levels are $[av,L-bv]$ for $0≤v≤1$. Integrating their lengths gives the area bound $L^2/8$ for $LwP$. Integrating the smaller of length and 2 gives the same answer up to $L=2$, then $(L-1)/2$. For the variation bound integrate the scaled tent $LwT$ once by parts against the exponential. The term from differentiating reciprocal speed costs at most $L/4$ by monotonicity. On each side the constant tent slope multiplies a phase-coordinate integral with decreasing weight $ρ^2$, bounded by 2 using prefixes. Absolute slopes sum to one. This gives $L/4+2$.

A refinement uses a common family of prefixes for all low tent levels. For $0≤v≤r≤1$ intersect each level with one fixed speed prefix ending at physical coordinate $y$. Its right phasor contributes at most $r$ after integration in $v$. The left phasors integrate, up to a unit factor, to
$a^{-1}\int_0^{\min(ar,y)} e^{iθ(x)}\,dx$.
Empty intersections contribute zero. Averaging over the speed prefixes bounds the low levels by $r+J(ar)/a$. For $L≥5/2$ take $r=1-1/L$ and bound higher levels by their lengths. Then

$$
 LwP≤(1-u)\big[2+(L-1/2)u\big]≤t/4+1+1/t,\qquad t=L-1/2.
$$

The second inequality maximizes a quadratic. Below this regime use 2, valid by area. The result with $t=\max(2,L-1/2)$ is nondecreasing in $L$, as are all the planner bounds at fixed speed floor.

For unit-speed affine phase direct integration gives the scaled tent modulus
$|e^{ia}-(1-u)-u e^{iL}|≤2$. Up to $L=2π$, averaging the exact level chords gives
$wP≤(1-\cos y)/(2y)$ with $y=L/2$. This ratio is maximized at the unique positive solution of $\tan(y/2)=y$ in $(0,π)$, by differentiation and strict convexity of tangent there. The maximum is $y/(1+y^2)$. The root exceeds 2.33112 by the finite sine and cosine check, so the maximum is below 0.362306. For larger $L$ use $2/L≤1/π$. For affine speed above the floor, rescale by the actual speed first. Both resulting estimates weaken monotonically on replacing it by the floor.

## Where a large projection can occur

It remains to show the bound $B=0.3819370331$ on $wP$ in the nonlinear case. Assume $wP>B_0=0.38193$, since smaller projections already satisfy it. Then $P>1.52772$. Taking $r=1$ above gives $P≤2$ and $P≤1+2/a$. The area bound and these two inequalities force

$$
 L>2,\qquad 1/4<u<3/4,\qquad a<3.8.
$$

First the cosine at the apex must be positive. Suppose it is nonpositive and represent the angle there by $β$ in $[-π,π]$. Write $m=\min(u,1-u)$. On a tent level of length $t$, an interval extending $ut$ left and $(1-u)t$ right, the projection loses at least $3mt/5$ relative to length.

* If $π/2≤β≤π$, the right-hand angular integral of cosine over length $s$ is bounded above by $\min(1,\max(0,s-π/2))≤2s/5$. The initial segment of length $π/2$ has nonpositive cosine and the sine primitive can gain at most one. Average the prefix bounds on the right.
* If $-π≤β≤-π/2$, let $q=1/θ'(a)$. To the left, cosine stays nonpositive on at least $\min(ut,qπ/2)$ of the level. The right integral is at most $2q$. Adding the left loss to $\max(0,(1-u)t-2q)$ gives at least $\min(ut,π(1-u)t/4)$, by splitting at $q=(1-u)t/2$.

Use this loss on the high levels and the common-prefix bound up to $r=1-2/L$. With $p=u(L-2)$ and $κ=B_0/w-1>0$, substitution gives the necessary strict inequality

$$
 J(p)-κp>2\left[B_0/(1-u)-u+3um/5\right].
$$

The left side has its maximum on $[0,π]$. On this range the alternating series gives $J(p)≤p-p^3/24+p^5/1920≤p-7p^3/192$. The maximum is thus bounded by $16\max(0,1-κ)^{3/2}/(3\sqrt7)$. Since $1-κ<0.473$, this is below 0.66. For $u<0.4$ it is below 0.54 using $w≤0.24$. In that range the right side is at least $4\sqrt{0.85B_0}-1.70>0.57$ by the arithmetic-geometric mean inequality. On $[0.4,0.6]$ the lower bound $2[B_0/(1-u)-0.76u]$ increases from above 0.66. For $u≥0.6$ even $2[B_0/(1-u)-u]$ increases from above 0.70. This contradicts the strict inequality.

## Controlling both tails of the positive arc

Shift by a multiple of $2π$ so $|θ(a)|<π/2$. Extend with slope one at both ends just to define $x_0$ with $θ(x_0)=0$. Let $[l,r]$ be the intersection of the panel with $|θ|≤π/2$. Beyond $r$ the integral is nonpositive, since in phase it integrates minus sine from zero against the decreasing weight $Tρ$. Use the nonnegative primitive $1-\cos s$. On the left this reasoning would fail because $T$ is increasing.

If $l>0$, put $q=1/θ'(l)$, $s(y)=θ(l)-θ(l-y)$ for $0≤y≤l$. The positive arc contributes at most $2q$. The left part contributes $-D/a$ with

$$
 D=\int_0^l(l-y)\sin s(y)\,dy.
$$

Here $s$ is increasing and concave with $1≤s'≤1/q$. We first exclude two cases.

1. For $q≤1/5$, consider the final length $X$ of this left part. In the variable $s$ the inverse derivative increases from $q$ up to at most one. Its constant $q$ term against minus sine has nonpositive integral. Its excess is a mixture of suffixes of total layer mass $1-q$, allowing empty ones, with integrated length $X-qs(X)≤(1-q)X$. Concavity bounds the contribution by $(1-q)J(X)$. Integrate from $X=0$ to $l$ and divide by $a$ to restore the tent weight. The mean of $J$ up to $a$ is at most its mean up to 3.8, namely $2-(2π-4)/3.8<1.4$. Thus $P≤2q+1.4(1-q)≤1.52$.

2. For $q≥1/5$ and $l≥qπ$, the inverse coordinate satisfies $y(s)≤s$ and its derivative is at least $q$. Negative sine requires $y≥qπ$. Consequently

$$
 D≥q\int_0^π\max(l-s,0)\sin s\,ds-(l-qπ)^2/2.
$$

The integral equals $l-\sin l$ up to $π$ and $2l-π$ afterwards. Substitution in $2q-D/a$ yields a convex upper bound as a function of $l$ on $[qπ,a]$ (second derivative at least $(1-q)/a$). At $l=qπ$ it is at most one for $q≤1/2$. For larger $q$ use $\sin(qπ)≤π(1-q)$ and $π/a>0.8$ to get at most $2.8q-1.6q^2≤1.225$.

At $l=a$ the upper bound is convex in $q$, so check $1/5$ and $\min(1,a/π)$. If $a≤π$ it is $q(1+\sin(a)/a)+(a-qπ)^2/(2a)$. The two endpoint bounds are $0.4+0.64π/2<1.41$ and $(a+\sin a)/π≤1$. If $a≥π$ it is $πq/a+(a-qπ)^2/(2a)$. The respective bounds are $0.2+(3.8-0.2π)^2/7.6<1.52772$ and $1+(3.8-π)^2/7.6<1.06$. Here $(a-d)^2/(2a)$ increases for $a≥d$. This finishes the exclusion.

It remains that $l<qπ$. Put $h(y)=s(y)-y$. This is concave, nonnegative and zero at zero. By decreasing cosine on $[0,π]$,
$\sin s(y)-\sin y≥h(y)\cos(y/q)$.
The weighted integral of the right side with weight $l-y$ is nonnegative. Pair $y$ with $l-y$ for $0<y≤l/2$ and divide by $y(l-y)$. The ratios $h(y)/y$ and $h(l-y)/(l-y)$ are in decreasing order, the first cosine is nonnegative and the two cosines have nonnegative sum. Thus $D≥l-\sin l$. For the unit-speed comparison phase $x-x_0$ set $δ=π/2-(x_0-l)∈[0,π/2]$. Its corresponding loss numerator is
$\cos δ\,(l-\sin l)-\sin δ\,(1-\cos l)≤l-\sin l$.

## Reduction to a rectangle

On $[l,r]$, $|x-x_0|≤|θ(x)|≤π/2$. The unit-speed cosine is therefore at least as large pointwise. When $l=0$ there is no left comparison to make. Put $c=x_0+π/2$, $z=c-a$. Then $0<z<π$ and the comparison between $r$ and $\min(L,c)$ is nonnegative. With the tail estimates this gives

$$
 P≤\int_0^{\min(c,L)} T(x)\sin(c-x)\,dx.
$$

If $c≥L$ the affine bound applies. Otherwise write $G(t)=t-\sin t$. Integrating the two linear pieces and maximizing a quadratic in $u$ gives

$$
 wP≤\frac{u(1-u)G(c)-uG(z)}{a}
 ≤\frac{[G(c)-G(c-a)]^2}{4aG(c)}.
$$

Here $0<a≤c$. Write $D=G(c)-G(c-a)≤\min(G(c),2a,a+2)$.

* For $c≤2$, use $D≤aG'(2)$ and $G'(2)<1.5$ to get at most $3/8$.
* For $a≥4$, use $D≤a+2$ on one factor and $D≤G(c)$ on the other to get at most $3/8$.
* For $c≥2$, $a≤0.4$, the quotient is at most $a/G(2)<0.4/1.08$.
* For $c≥7$, $a≤4$, use $G(c)≥6$ and $\min(2a,a+2)^2/a≤9$ to get at most $3/8$.

The remaining rectangle is $[2,7]×[0.4,4]$. The program bisects its longer edge and discards a box only when $a>c$ throughout. At a center compute $F=4BaG(c)-D^2$ and both first derivatives. On the rectangle $|G(c)|≤8$, $|D|≤6$, and first and second partials of $D$ have modulus at most 2. Each second partial of $F$ has modulus below 40 by the product rule. For coordinate radii $h,k'$ subtract $|F_c|h+|F_a|k'+20(h+k')^2$ from the center value.

The degree-52 Taylor polynomials at zero for sine and cosine use a common denominator of $52!$ times the argument denominator to power 52. Each step in the integer recurrence divides exactly. Truncation costs at most $7^{53}/53!<10^{-22}$ and rounding down costs at most another $10^{-22}$. Each evaluation error in $F,F_c,F_a$ is below $10^{-19}$ by the preceding bounds, so an additional $10^{-17}$ covers all three including the radii. Require strict positivity after these deductions. The replay covers area 18 on 1,581 accepted boxes and five outside. This argument needs no claim about the location or uniqueness of a maximum.

## Why rounding down is unsafe

Take $c=4.143683145$, $z=1.403725030$, $u=0.458120196$, $a=c-z$ and $L=a/u>c$. The first expression after the last integral exceeds $0.3819370330+10^{-12}$ by the same Taylor check. It is the projection up to $c$ of the actual phase

$$
 θ(x)=x-c+π/2+10^{38}\max(0,x-c)^3.
$$

This phase is twice continuously differentiable with increasing speed in the weak sense. The remaining piece changes the coefficient by less than $10^{-12}$. Its first $10^{-12}$ costs at most $w·10^{-12}$, and the rest costs at most $2w/(1+3·10^{14})$ by decreasing tent weight and reciprocal speed. Curvature concentration then violates the smaller constant for a genuine smooth amplitude.
