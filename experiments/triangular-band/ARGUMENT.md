<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
SPDX-License-Identifier: CC-BY-4.0
-->

# Finding a signal near the triangular crossover

A detector on a single velocity ray can miss a stronger signal a few sites away. The argument below proposes a short **line of detectors** and a uniform lower bound on what they see. It is an AI-assisted paper argument for independent review. There is no Lean proof of this lower bound, no proposed change to the checker and no priority claim.

Use the [K2 convention](../../OscInt/Statements/TriangularDecay.lean), divided by $(2\pi)^2$. Write

$$
A(l,r)=\int_{[-\pi,\pi]^2}
 e^{i[t(\cos k_1+\cos k_2+\alpha\cos(k_1+k_2))+l k_1+r k_2]}
 \frac{dk_1\,dk_2}{(2\pi)^2}.
$$

For either $a_0=\pm1/(2\sqrt2)$ put $\epsilon=|\alpha-a_0|$ and

$$
p=\sqrt{1-4\alpha^2},\qquad
d=t^{-1/6}\max(1,\epsilon t^{1/3})^{-1/4},\qquad S=d/\sqrt t.
$$

## Proposed bound and what to measure

There exist $r_0>0$, $T\ge1$ and $b>0$ depending only on the chosen center. For $|\alpha-a_0|\le r_0$, every real $t\ge T$ and **every** integer $m$ with $|m-tp|\le d^{-2}$, set $N=\lceil 1/d\rceil$ and scan

$$
A_j=A(m+j,-m+j),\qquad |j|\le 2(N-1)<2/d.
$$

The proposal gives $\max_j |A_j|\ge S/125$. Using the existing [A5U upper bound](../../OscInt/Statements/TriangularCrossover.lean), at least $b/d$ of these sites have magnitude at least $S/250$. The radius and threshold time are existential. For all $t\ge1$ the same orders hold with a possibly larger aperture $C/d$ and smaller positive constants.

Thus rounding $tp$ to **either** nearest integer in a tie works. There are at least $d^{-2}$ admissible integers $m$. The map from $(m,j)$ to sites is injective, so at least $b d^{-3}$ sites reach the indicated scale. Their total squared magnitude is at least $b/(250^2 td)$ at large time. The peak scale matches A5U on both sides of $\epsilon t^{1/3}=1$. Neither the line nor $j=0$ is claimed to contain a global maximizer.

The fixed-coupling [K2 lower bound](../../docs/proof-K2.md) allows the threshold and constant to vary with coupling. See also [Ge, Hua, Jia and Zhou, Theorem 1.3](https://arxiv.org/pdf/2412.02947#page=4) for sharp decay on a fixed hexagonal triangulation. We use the geometry of the [A5U argument](../../docs/proof-A5U.md) and average the **complex amplitudes** with a finite Fourier window. This average is a proof device. Taking the largest measured power in the scan needs no coherent combination.

## Transverse integral

The torus map $k_1=u+v,\ k_2=u-v$ preserves the average by its covering degree and absolute Jacobian, both two. With $\rho=m/t$ let

$$
f(u,v)=2\cos u\cos v+2\rho v+\alpha\cos(2u),\qquad
H(u)=\int_{-\pi}^{\pi} e^{itf(u,v)}\,\frac{dv}{2\pi}.
$$

Shifting $v$ by $\pi$ gives $H(u+\pi)=H(u)$ since $m$ is integral. Hence $A_j=\pi^{-1}\int_{-\pi/2}^{\pi/2} H(u)e^{2iju}\,du$.

Shrink $r_0$ so $0<|\alpha|<1/2$ and $\epsilon\le1$. Then $t^{-1/4}\le d\le t^{-1/6}$, $td^6\le1$, $t\epsilon d^4\le1$ and $|\rho-p|\le t^{-1}d^{-2}\le t^{-1/2}$. Put $s=\operatorname{sgn}\alpha$ and $z=\cos u$. On a fixed small patch $|u|\le\eta$, the equation $\sin v=\rho/z$ has two interior solutions in $(0,\pi)$ uniformly separated from each other and the endpoints for small $r_0$ and large $T$. Write $g(u)$ for $f$ on the branch with $\cos v=-s\sqrt{z^2-\rho^2}/z$ and $h(u)$ for its value on the other branch. Uniformly on the patch,

$$
H(u)=t^{-1/2}B(u)\left(e^{i(tg(u)+s\pi/4)}+e^{i(th(u)-s\pi/4)}\right)+O(t^{-1}),
\qquad B(u)=\frac{(z^2-\rho^2)^{-1/4}}{2\sqrt\pi}.
$$

Indeed $f_{vv}=-2z\cos v$. Use smooth cutoffs on disjoint neighborhoods of the roots and integrate by parts once on the remaining intervals, retaining boundary terms of order $1/t$. At each root take the signed square root of the absolute phase difference as coordinate $y$. Taylor's formula and the lower curvature bound give uniformly smooth charts with Jacobian $(z^2-\rho^2)^{-1/4}$ at zero. Subtract the transformed amplitude at zero times a fixed smooth plateau equal to one there. The remainder is $yD(y)$ with compact support and bounded $C^1$ norm of $D$, so integration by parts against $e^{\pm ity^2}$ gives $O(t^{-1})$. The plateau contributes the Fresnel integral $\sqrt{\pi/t}\,e^{\pm i\pi/4}$ up to $O(t^{-1})$ by integration by parts on its tails. Compact parameter neighborhoods make all estimates uniform.

## Phase and window

On a stationary branch only the partial derivative in $u$ enters the first derivative. Rationalization gives the exact identity

$$
g'(u)=\frac{2s\tan u}{\sqrt{z^2-\rho^2}+2|\alpha|z^2}
\left[p^2-\rho^2+(8\alpha^2-1)\sin^2u-4\alpha^2\sin^4u\right].
$$

For $|x|\le4/5$ one can arrange

$$
|t(g(dx)-g(0))|\le1.1x^2+2.1x^4+0.13x^6\le2.5x^2.
$$

To see the uniform slack, bound $|\sin u|\le|u|$ and let $F$ be the supremum on the patch of $2(\tan u/u)/(\sqrt{z^2-\rho^2}+2|\alpha|z^2)$ with its continuous value at zero. Integrate the three monomials. After bounding $|m-tp|d^2,t\epsilon d^4,td^6$ by one, the coefficients are bounded by $F|p+\rho|/2$, $2F|\alpha+a_0|$, $2F\alpha^2/3$. As the patch and radius shrink and $T$ increases these tend to $1,2,\sqrt2/12$. The other phase has $h''(0)=-2s(\sqrt{1-\rho^2}+2|\alpha|)$, so $|h''|$ is bounded below throughout a common small patch.

Take the square of a normalized Fejér kernel,

$$
W(u)=\left(\frac{\sin Nu}{N\sin u}\right)^4=\sum_j w_j e^{2iju}.
$$

The coefficients are the law of the sum of two independent differences of uniform indices from $0$ to $N-1$. Thus $w_j\ge0$, $\sum w_j=1$, $w_j\le1/N$ by convolution and the support is precisely the scan. Squaring the triangular coefficients gives $w_0=(2N^2+1)/(3N^3)$. Therefore

$$
d^{-1}\int_0^{\pi/2}W(u)\,du=\frac{\pi(2N^2+1)}{6dN^3}\longrightarrow\pi/3<1.06.
$$

Eventually $Nd\le1.02$. On $0\le x\le4/5$ the inequality $\sin y/y\ge1-y^2/6$ gives $W(dx)\ge1-0.7x^2$.

## Why the other contributions cannot cancel the signal

Consider $\sum w_j A_j=\pi^{-1}\int WH$. Choose $\eta,r_0$ small and $T$ large to satisfy the bounds above and ensure $0.95B_*\le B\le1.05B_*$ on the patch, where $B_*=2^{1/4}/(2\sqrt\pi)$. Take $4d/5<\eta$. Rotate by $-tg(0)-s\pi/4$ and consider the target term on $[0,\eta]$ before division by $\pi$. Its real part divided by $B_*S$ exceeds

$$
0.95\int_0^{4/5}(1-0.7x^2)(2-25x^4/8)\,dx-1.05\cdot1.06>0.04.
$$

Here $\cos y=(1+\cos y)-1$. Keep the nonnegative gain only on the core, use $1+\cos y\ge2-y^2/2$ there, and charge the negative term against the entire half-period mass. The integral is $57272/46875$. The negative half gives the same bound by evenness.

For the other branch expand $W$ first. Each phase $h(u)+2ju/t$ retains the curvature bound. The second derivative van der Corput estimate with uniformly $C^1$ amplitude $B$ gives $O(t^{-1/2})$ per integral, uniformly in $j$. Sum with weights of total mass one and include the transverse factor. This contribution and the integrated stationary phase remainder are $O(t^{-1})=o(S)$.

Outside the patch $W=O_\eta(N^{-4})$. Uniformly for $|u|\le\pi/2$, $H=O(t^{-1/3})$. In fact $|\rho-z\sin v|<t^{-2/3}$ requires $z$ bounded below since $\rho$ stays near $1/\sqrt2$. The set has length $O(t^{-1/3})$ by the square-root continuity of arcsine. On its complement split into boundedly many intervals of monotonicity of $f_v$ and apply the first derivative estimate. Thus the outer contribution relative to $S$ is $O_\eta(t^{1/6}d^3)=o(1)$.

Increase $T$ once more. Since $2\cdot0.04 B_*/\pi>1/125$, the average has magnitude at least $S/125$. This part is independent of the global upper bound. Now intersect with the A5U radius and write $US$ for its normalized upper bound. Sites of magnitude below $S/250$ contribute at most $S/250$. The remaining sites must carry weight at least $1/(250U)$ and hence number at least $N/(250U)$.

For $1\le t\le T$ there are only finitely many relevant $m$. After removing $e^{it\alpha\cos(2u)}$, the series for $H$ in $z$ starts with $(it z)^{2|m|}/(2|m|)!$, including $m=0$. Thus $H$ is never identically zero. By Fourier uniqueness some $A_j$ is nonzero at every parameter pair. Continuity and a finite subcover of the compact parameter rectangle give a common finite cutoff and positive threshold for these finitely many lines. Since $d^{-1}$ is bounded there, one site suffices after decreasing the count constant. This argument supplies no numerical cutoff on that rectangle.
