<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
SPDX-License-Identifier: CC-BY-4.0
-->

# Fourier amplitudes near a flat front

For the two-sine fifth-order window use the [19 to 22 pair rule](QUINTIC.md) with direct harmonic amplitudes.

[flat.py](flat.py) encloses one real Fourier amplitude of an ideal lossless phase modulator or a continuous-time walk on the infinite line. Increase the leading scale from 1 to $10^{12}$ in the specified window and the sufficient number of paired samples stays bounded by the same number. For three harmonics it is at most 154, for eight at most 274. This counts retained integrand evaluations. Computing harmonics, checking the window and doing high-precision arithmetic have separate costs.

The formulas below give a paper argument in exact arithmetic. The implementation uses 256-bit Arb balls, includes both analytical errors, rounds endpoints outwards and refuses unresolved widths. There is no Lean verification, instrument validation or new certificate kind.

## Try it

Use the [research environment](../README.md#replay-the-numerical-studies). From this directory run

    python3.14 -IB flat.py 123465 125/16 0 123457
    python3.14 -IB flat.py --wide 123465 125/16 0 123457
    python3.14 -IB flat.py --cap 152 123465 125/16 0 123457
    python3.14 -IB test_flat.py -v

The first command takes 153 samples. Its amplitude lies in $[0.107175369181796547,0.107175369181876548]$. The second checks a more conservative grid. The third refuses the budget. Exit 2 indicates invalid data or syntax, 3 an unconfirmed window, insufficient budget or unresolved calculation. In Python,

    import flat
    result = flat.enclose(["125/16", 0, 123457], 123465)
    print(result["amplitude"], result["unit"], result["samples"])

The endpoints are inclusive integers in units of $10^{-18}$. The absolute width is at most $10^{-12}$. For a power fraction, square both ends and take their maximum for the upper bound. Use zero for the lower bound if the interval contains zero, otherwise use the smaller square. Relative precision near zero is uncontrolled.

## What to supply

For $j=1,\ldots,m$ define $B_j=\binom{2j}{j}$, $D(x)=2-2\cos x$ and the odd periodic primitive $P_j$ by
$$
 P_j'(x)=1-D(x)^j/B_j,\qquad
 P_j(x)=\sum_{r=1}^j \frac{2(-1)^{r+1}\binom{2j}{j-r}}{r B_j}\sin(rx).
$$
Expand $(1-e^{ix})^j(1-e^{-ix})^j$ to check both the constant and the nonconstant terms. The site or sideband $n$ comes first on the command line, followed by the coefficients $a_1,\ldots,a_m$ of **these primitives**. The requested value is
$$
 I_n=(2\pi)^{-1}\int_{-\pi}^\pi
 \exp\left(i\left[nx-\sum_j a_jP_j(x)\right]\right)\,dx .
$$
It is real by conjugate symmetry. If $a_m<0$ negate all coefficients and $n$ together. From here on assume $A=a_m\ge1$, $p=2m+1$ and $R=A^{1/p}$. The window is
$$
 |n-\textstyle\sum_j a_j|\le R,\qquad
 \sum_{j<m}|a_j|/R^{2j+1}\le1/16 .
$$
With just the leading coefficient and $n=A$ the phase starts with $Ax^{2m+1}/((2m+1)B_m)$. Lower terms perturb that degeneracy. The center is the slope of the modulating phase at zero. It need not be the maximum velocity. For example, when $m>1$ and the only lower coefficient is $a_1<0$, the slope increases initially by $|a_1|D/2-AD^m/B_m$.

Use 1 through 8 coefficients, magnitude at most $10^{12}$ and denominator at most $10^{24}$, and an integer order of magnitude at most $2\cdot10^{12}$. Supply exact integers, fractions or decimal strings. Place a double dash before positional inputs for negative fractions. With multiple nonzero lower coefficients the guard uses a 128-bit dyadic lower bound on $R$ and can decline a point extremely close to the boundary. The single-detuning test is exact.

### Physical conventions

Write $\sum a_jP_j(x)=\sum c_r\sin(rx)$. Use `flat.harmonics` on parsed rationals to obtain these $c_r$. The optical field is the $n$th Fourier coefficient of $\exp(i\sum c_r\sin(rx))$ by reflection. The $c_r$ are peak phase indices in radians at harmonics of the drive. The frequency offset is $n$ times the drive frequency. A measured voltage requires a frequency-dependent phase calibration.

For the [line convention](../ring-lab/README.md), take $u'=iHu$, initial unit impulse, zero diagonal, $n=$ target minus source and positive-offset hopping $h_r=-ic_r/(2t)$ for nonzero signed duration $t$. Reverse hops are conjugate. For seconds the rates are radians per second. Reversing time at fixed hopping changes all $c_r$ signs. Complex phases outside this family, finite boundaries, losses and disorder require different analysis. A uniform bound on quadrature error does not bound phase error, acquisition noise, feasible bandwidth or loss.

## Why the sample count stays bounded

Move the contour to $x+i\eta$. The vertical edges cancel because $n$ is integral. Write $S(x,y)$ for the log modulus at height $y$. Then
$$
 S(x,y)=(\textstyle\sum a_j-n)y-
 \int_0^y\Re\sum_j a_jD(x+iu)^j/B_j\,du .
$$
Take $\eta=2/(3mR)$, $K=\lceil51mR\rceil$ and
$$
 \theta=\frac{\pi}{2R}(66mB_m)^{1/(2m)}.
$$
Average the $K$ equispaced values on the shifted contour, setting to zero those whose principal angles have magnitude at least $\theta$. Pair opposite angles by conjugation and count 0 and the even-grid Nyquist node once.

**Growth on the upper edge.** Suppose $m\ge2$ and $0\le u\le2\eta$. Put $W=R^2|D(x+iu)|$. When $|x|\le(4/3)mu$,
$$
 W=4R^2(\sin^2(x/2)+\sinh^2(u/2))
 \le (16/9)^2+1.1(4/(3m))^2<4 .
$$
Here $u\le2/3$ and $4\sinh^2(u/2)\le1.1u^2$ by the series. Whenever $W\le4$, the absolute value of the integrand in the formula for $S$ is at most $(17/16)2R\sqrt m$. Indeed $B_j\ge 4^j/(2\sqrt j)$ by induction using $B_{j+1}/B_j=4-2/(j+1)$.

For larger $W$, take $x>0$ by reflection. The argument of $\sin((x+iu)/2)$ is bounded by $\tanh(u/2)\cot(x/2)\le u/x$. Thus the leading real part is at least $\cos(3/2)>1/16$ times its modulus after taking the power $2m$ of the sine. The sum of the lower terms in modulus costs at most $1/16$ of the leading modulus since $B_m/B_j\le4^{m-j}$ and $W\ge4$. Hence this region cannot increase $S$ through the integral. The upper-edge bound is
$$
 S(x,2\eta)\le\frac4{3m}(1+17\sqrt m/8)<2.7 .
$$
For $m=1$ directly bound $S(x,y)\le Ry+R^3(\sinh y-y)$ by $\sinh(4/3)<2$ at the upper edge using the positive Taylor series and $R\ge1$.

**Aliasing.** A Fourier coefficient of order $\ell\ne0$ on the shifted contour is bounded by $e^{-|\ell|\eta}$ times the supremum on the corresponding edge at 0 or $2\eta$. Only nonzero multiples of $K$ contribute to the difference between the average and the integral. The two geometric sums cost at most $(1+e^{2.7})/(e^{34}-1)<3\cdot10^{-14}$ since $K\eta\ge34$.

**Omitted samples.** When $\theta\le |x|\le\pi$ and $u\le\eta$, we have $|x|\ge\pi/R$, $2mu/|x|\le4/(3\pi)<1/2$ and $W\ge(2R|x|/\pi)^2\ge4$. The leading real part retains at least $7/8$ of its modulus. After subtracting all detunings the integrand is at least $(13/16)R W^m/B_m$. Since $W^m\ge66m B_m$, this yields
$$
 S(x,\eta)\le 2/(3m)-(2/3)(13/16)66<-35.
$$
The discarded fraction of the full grid is at most one. Its contribution to the normalized average therefore costs at most $e^{-35}$. The total analytical radius is less than $4\cdot10^{-14}$.

**Count.** The number retained is exactly
$$
 \min\{\lfloor K/2\rfloor+1,\lceil K\theta/(2\pi)\rceil\}
 \le \left\lceil(51m+1)(66mB_m)^{1/(2m)}/4\right\rceil .
$$
The bound is linear in $m$ since $B_m\le4^m$ and $(66m)^{1/(2m)}$ is bounded. Each sample still involves up to $m$ harmonics. The code uses integer powers for the two ceilings, including equality at the omission cutoff. No work proportional to the omitted count is required.

**Wider control grid.** Use $\eta=1/(2mR)$, $K=\lceil76mR\rceil$ and replace 66 by 160 in $\theta$. For $|x|\le2mu$ and $0\le u\le2\eta$ one has $W\le4+1.1/m^2$ and $W^j/B_j\le4\sqrt m$ since $(1+1.1/(4m^2))^m<2$. Else the leading cosine is at least $1/2$ and dominates the detunings when $W\ge4$. This gives $S(x,2\eta)\le1/m+17/(4\sqrt m)<6$. For omitted nodes the leading cosine is at least $1/2$, so $S(x,\eta)\le1/(2m)-(7/16)160/2\le-34.5$. The two error bounds sum to at most $(1+e^6)/(e^{38}-1)+e^{-34.5}<4\cdot10^{-14}$.

## Comparisons and limits

At $A=123457$, let $r=\lfloor R\rfloor$, $a_1=(-1)^{m+1}r^3/16$, and set other lower terms to zero. Round the sum of coefficients to the nearest integer, ties to even. For even $m$ reflect all coefficients and the order. The table counts paired samples for 12 decimal digits of absolute component width. The full shifted column counts the same grid without omission. The real grid uses the directional [ring calculation](../ring-lab/ring.py) with signed time equal to the last input coefficient. To reproduce it use the hopping map above and the same site.

| Harmonics | Retained | Full shifted | Real grid |
|---:|---:|---:|---:|
| 3 | 153 | 409 | 197964 |
| 4 | 175 | 376 | 226233 |
| 5 | 199 | 371 | 251386 |
| 6 | 223 | 378 | 274241 |
| 7 | 248 | 391 | 295328 |
| 8 | 273 | 408 | 315011 |

[The tests](test_flat.py) compare with unshifted midpoints using an independent Laurent expansion, arbitrary-precision Bessel values and a real-grid enclosure. For the midpoint reference, the Taylor polynomial through degree $L-1$ has frequencies at most $m(L-1)+|n|$ after modulation. A larger grid integrates it exactly. The total error of both tails is at most $2(\sum|c_j|)^L/L!$ by Taylor's real integral remainder.

For one and two harmonics the existing [specialized algorithm](../sideband-fronts/METHODS.md) can be substantially cheaper. On the corresponding positive leading scale 123457 it used 18 and 23 paired samples respectively, versus 147 and 136 here, with the same detuning convention when applicable. Counts do not establish wall-clock superiority.

Higher-order fronts and their asymptotic scalings have prior literature. See [the front classification, equations 9 onward](https://arxiv.org/pdf/1903.07838#page=3), [complex hopping and its critical case](https://arxiv.org/pdf/2101.11240#page=5), and the [earlier numerical references](../sideband-fronts/SOURCES.md). At the exactly tuned center our order is the first nonzero phase derivative. In the first reference's front convention this is two higher than the front order. No claim of priority is intended.
