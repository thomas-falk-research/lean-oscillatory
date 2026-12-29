<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
SPDX-License-Identifier: CC-BY-4.0
-->

# The optimal entry constant is a limit

Use the [Fourier conventions](README.md) and [scalar bound and contour estimates](SHARP.md). Set $a=1/\sqrt2$, $C=2^{5/6}$ and let $Y$ be the shifted cubic integral there, in standard notation $\operatorname{Ai}(-s)$. Define $s_*$ by the first positive zero of $Y'$. Then

$$
 \sup_{t\ge1,\ x\in\mathbb Z,\ i,j\in\{1,2\}} t^{1/3}|U_t(x)_{ij}|
   =(1+a)C Y(s_*)\in(1.6293167,1.6293168),
 \qquad t\in\mathbb Z.
$$

Every finite-time entry satisfies a strict inequality. A point input in one component shows that the same constant is optimal for the componentwise estimate with the sum of absolute values over both components and all sites. The upper estimate for finite support follows by convolution. This is a paper argument using two finite checks, outside Lean. Reproduce it from the repository root with

    python3.14 -I experiments/hadamard/exact.py
    python3.14 -I experiments/hadamard/bounds.py

The [integer check](exact.py) now checks the stronger entry threshold 1.623 for every time through 4095. The [rational check](bounds.py) includes the numerical inequalities below. The earlier $5/3$ proof is sufficient for many uses and does not require the signed correction used here.

## Where the cubic needs a correction

On $[0,2]$, the alternating series for $Y$ gives
$$
 Y(s)\ge Y(0)(1-s^3/6)+Y'(0)s(1-s^3/12)>0.
$$
After the first negative terms the magnitudes decrease by the coefficient recurrence. The lower polynomial is concave and positive at both ends. Thus $Y''=-sY$ makes $Y'$ strictly decreasing inside. Series bounds as in [the cubic estimate](SHARP.md#bounding-the-cubic-without-locating-its-peak) give

* $1.01879<s_*<1.01880$ by the derivative signs, and $CY(1)>.954$.
* At $s=3/4,5/4$ we have $Y(s)>.5$ and $CY(s)<.927$. Also $Y'(5/4)>-.14$.
* For the numerical interval in the claim use $Y$ at the left endpoint of the bracket as a lower bound and its tangent there evaluated at the right endpoint as an upper bound.

For $s>s_*$, the strictly decreasing energy $Y^2+(Y')^2/s$ bounds $|Y(s)|$ strictly below $Y(s_*)$. Indeed the derivative of the energy is $-(Y')^2/s^2$ and $Y'$ cannot vanish on an interval. For negative $s$, the shifted integral tends to zero as $s\to-\infty$ by its Gaussian bound. A positive interior maximum or negative interior minimum there contradicts $Y''=-sY$. Hence $|Y(s)|\le Y(0)$ there.

For $R=t^{1/3}\ge16$, $T=R^2$, $v=|x|/t\le1$ and $h=T(a-v)$, the only entries left to consider are the diagonals. Their maximum absolute value on active parity is $(1+v)|F_1(|x|)|$. Off-diagonal entries are already covered by the scalar bound. Here is how far the [earlier estimates](SHARP.md) go.

* For $h\le0$, the exterior Gaussian estimate gives $2R|F_1|<1.4$.
* For $h\ge3.5$, use the same interior estimate with $Q=2.5$ on the intervals with endpoints $3.5,3.8,5.5,8,\infty$. The bounds on $R|F_1|$ are $.951,.953,.879,.846$ respectively.
* For $1.25\le h\le2.5$, choose shift $c=.9$ in the same contour comparison. This still has $c/R<.08$. The cubic bound .879 and the errors give $R|F_1|<.953$. For $2.5\le h\le3.5$ retain .920.
* For $0<h\le1.25$, write $s=Ch$ and $G(h)=C Y(s)$. The first-order error for the plain integral with $c=5/4$ is less than .020. Outside $3/4\le s\le5/4$, monotonicity on $[0,2]$ and the energy estimate from 2 onwards bound $|G|$ by .927. Thus $R|F_1|<.947$ there.

For positive $h$ the factor $1+v$ is smaller than $1+a$. Hence the remaining region is exactly where the cubic comparison should retain its sign. There $0<h<.75$ and $G>C/2$, so $RF_1$ is positive.

## A uniform signed correction

On $3/4\le s\le5/4$ we show
$$
 \left| R F_1(|x|)-G(h)+\frac{\beta}{T}G^{(5)}(h)\right| <\frac{47}{T^2},
 \qquad \beta=\frac7{480\sqrt2}.
$$

First, on the same central strip $|k|\le.5$, $|\Im k|\le.08$,
$$
 |\omega(k)-ak+ak^3/12+\beta k^5|\le .008|k|^7 .
$$
To see this put $r=k^2$, $p=\sin^2 k$, $B=1-r/4-7r^2/96$ and $U=7/192+49r/9216$. Then $B^2=1-r/2-r^2/12+r^3U$ and
$$
 (2-p)((\omega'/a)^2-B^2)
 =r^3[1/12-2U+r/36+(r-r^2/3)U]-(p-r+r^2/3)(2-B^2).
$$
Use $|U|<.038$, $|2-B^2|<1.14$ and the sine remainder $.047|r|^3$ from the earlier proof. The right side has magnitude at most $.233|r|^3$. Divide by $|2-p|\ge1.74$ and $|\omega'/a+B|>1.77$ using $\Re(\omega'/a)\ge\sqrt{.85}$. Integrate the derivative on the radial segment to obtain the asserted estimate.

Now put $z=X+ic$, $c=5/4$, $d=c/6$, $P=e^{hc+.06c^3}$. The exact exponent differs from the cubic exponent by $\delta$ with
$$
 |\delta|\le .017 |z|^5/T,\qquad
 |\delta-i\beta z^5/T|\le .008 |z|^7/T^2
$$
on the central part $|X|\le .49R$. Both endpoint exponentials are bounded by $P e^{-dX^2}$, so the same holds along the segment between their exponents. Taylor expansion along that segment costs at most $|\delta|^2/2$ times the common bound beyond the linear term. Replacing $\delta$ in the linear term by $i\beta z^5/T$ costs the second displayed error times the bound. On the whole cubic contour this linear term gives $-\beta G^{(5)}(h)/T$ because $(-i)^5=-i$.

With the earlier Gaussian density $\sqrt{d/\pi}e^{-dX^2}$, put $m_j=\mathbb E |z|^{2j}$. Integrating the central error and multiplying by $T^2$ costs at most
$$
 \frac{P}{2\sqrt{\pi d}}\left(.008\sqrt{m_3m_4}+\frac{.017^2}2m_5\right)<46 .
$$
Use Cauchy–Schwarz for the seventh moment. Expand $(X^2+c^2)^j$ and generate the even moments of $X$ by successive factors $(2j-1)/(2d)$.

For $b=.49R$, $X\ge b$ implies $|z|\le1.02X$. Integrating the Gaussian and its product with $X^5$, the tails of the plain and cubic integrals, including the linear correction, cost at most
$$
 \frac{P e^{-db^2}}{2\pi d b}
 \left[2+\frac{.011(1.02)^5}{T}(b^5+2b^3/d+2b/d^2)\right]
 +R e^{(h-aT)c}/2.
$$
The last term covers the far half of the original integral. Multiply by $T^2$. Every term decreases for $R\ge16$, since the powers of $R$ are at most six and $db^2>3$ there. The last term has even stronger decay. At $R=16$, using $h\le.75$ and the previous far-half bound, this scaled total is less than 1. This proves the claimed remainder.

## Strictness and approach to the supremum

Differentiate the Airy equation to obtain
$$
 G^{(5)}(h)=32(4sY(s)+s^2Y'(s)).
$$
The lower bounds $Y>.5$, $Y'>-.14$ on the entire remaining interval follow by concavity and the endpoint checks. Consequently $\beta G^{(5)}>.4>47/256$. The correction strictly dominates the error, giving $0<RF_1<G(h)\le G(s_*/C)$ and the required strict entry bound.

Finally, choose an integer site of the same parity as $t$ nearest to $at-(s_*/C)R$. Its distance from that point is at most 1, so $h=s_*/C+O(1/R)$ and $v\to a$. The expansion applies eventually. Since $G'(s_*/C)=0$, the scaled larger diagonal entry in absolute value approaches the claimed constant with difference $O(1/T)$. The use of the active parity is essential. The opposite parity gives zero.
