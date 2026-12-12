<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
SPDX-License-Identifier: CC-BY-4.0
-->

# The sharp scalar bound for the Hadamard walk

For the [walk and Fourier conventions](README.md), at every positive integer time and integer site,

$$
 t^{1/3}|K(t,x)|\le 1,\qquad
 t^{1/3}\max_{i,j}|U_t(x)_{ij}|<5/3 .
$$

Equality in the first estimate occurs precisely at $(1,0)$. The second constant also works for the componentwise estimate on finitely supported data by convolution. The [sharp entry calculation](ENTRY.md) improves it further. This is a paper argument with a finite calculation. The formal statements are unchanged.

Run both checks from the repository root with Python 3.14 and the standard library.

    python3.14 -I experiments/hadamard/exact.py
    python3.14 -I experiments/hadamard/bounds.py

[The first](exact.py) uses the two integer recurrences derived in the [Fourier argument](README.md#fourier-conventions-and-the-finite-check). It checks the stronger claims here for every time from 1 through 4095 by comparing sixth powers, with equality required at step 1 for the scalar maximum. At that step $K$ is supported at 0. [The second](bounds.py) checks numerical inequalities below with rational bounds. Neither script verifies the analytic steps.

## Reductions

Take $R=t^{1/3}\ge16$, $T=R^2$, $a=1/\sqrt2$, $v=|x|/t$ and $h=T(a-v)$. Outside $v\le1$ both kernels vanish. We need the two integrals

$$
 F_A(|x|)=(2\pi)^{-1}\int_{-\pi}^{\pi} A(k)e^{it(vk-\omega(k))}\,dk,\quad
 \omega(k)=\arcsin(\sin k/\sqrt2),\quad A=1 \ \text{or}\ W=\sqrt{2/(1+\cos^2 k)}.
$$

By parity and reflection, $|F_W|$ controls $|K|$. The diagonal entries are bounded by $(1+v)|F_1|$. Off-diagonal entries are shifted scalar kernels divided by $\sqrt2$. We bound $R|F_W|$ by a number strictly below 1 and $R|F_1|$ by less than .975 for $h>0$, sufficient since $(1+a)\cdot .975<5/3$. For $h\le0$ we use the factor 2.

## The interior, $h\ge7/2$

Use the [clipped quotient and residual](README.md#the-residual-integral) with $u=\omega'$, $q=5/2$. Keep the endpoint saving in the variation of the clipped $A/(v-u)$. The left endpoint has magnitude $T/h$ since $A(0)=1$. On each side of the zero the function decreases, so the two monotone pieces and the jump together cost at most $4/q-1/h$ after division by $T$. Endpoints in integration by parts have vanishing sine since $x$ is integral.

Take a tent width $Q\ge qA$ wherever the residual is positive. For $A=1$ use $Q=2.5$. For $W$ use $Q=3.536$ when $h\ge8$. When $7/2\le h\le8$ positivity implies $u>a-(8+q\sqrt2)/256$, hence $W^2=2(1-u^2)<1.064^2$ and $Q=2.66$ suffices.

On a range $H\le h\le J$ in the table move the center of the tent to $a-H/T$. Each slice stays inside $[-a,a]$ and translates right from a nonnegative center. The even weighted density increases with absolute argument, so the integral can only increase. Here $H>Q$ and $H+Q<aT$, so the displaced tent lies in $[0,a]$. Using the earlier density estimate gives

$$
 R|F_A|\le\frac{4/q-1/J+2^{1/4}\sqrt Q\,L(H/Q)}{\pi},
 \quad L(b)=\frac43\big[(b+1)^{3/2}-2b^{3/2}+(b-1)^{3/2}\big].
$$

| $[H,J]$ | upper bound for $W$ integral | upper bound for plain integral |
|---|---:|---:|
| $[7/2,4]$ | .992 | .956 |
| $[4,8]$ | .990 | .956 |
| $[8,\infty)$ | .989 | .846 |

## Shift into a strip, $h\le7/2$

Use $k=x_0+iy$, $y=c/R$, with $c=5/4$ for $h\le5/4$ and $c=3/4$ otherwise. We can move the entire contour up. In $|\Im k|\le .08$, $|\sin k|\le\cosh(.08)<\sqrt2$ and $D=1+\cos^2k$ has real part at least $1-\sinh^2(.08)$. Use the analytic branches from the real axis. The vertical edges cancel by periodicity and integrality. The two halves are complex conjugates after reflection, and $|A|\le1.43$.

For $0\le x_0\le\pi/2$ and $0\le\eta\le y$,
$$
 -\Re\omega''(x_0+i\eta)=\Re(\sin(x_0+i\eta)D^{-3/2})
 \ge .96\,\frac{\sin x_0}{(1+\cos^2 x_0)^{3/2}}\ge x_0/3 .
$$
Indeed $|\Im D|=|\sin x_0\cos x_0|\sinh(2\eta)$ gives $|\arg D|\le\min(.082,.164\sin x_0)$. Bound the cosine of $3\arg D/2$ below by $1-.123^2/2$ and the absolute sine above by $.246\sin x_0$. The imaginary part of $\sin k$ costs at most $\sinh(.08)$ times this sine. Also $|D|\le1+\cos^2 x_0+\sinh^2(.08)$. For the last step use $\sin x_0/x_0\ge1-x_0^2/6\ge1-\sin^2 x_0/2$ by concavity of sine.

Integrating first vertically for $\Im\omega'$ and then horizontally gives
$\Im\omega(x_0+iy)\le \Im\omega(iy)-yx_0^2/6$.
Since $\omega'(i\eta)\le a(1+\sinh^2(\eta)/4)$, the first term is at most $ay+.06y^3$. Thus with $X=Rx_0$, $d=c/6$, $P=\exp(hc+.06c^3)$ we have
$$
 |e^{it(vk-\omega(k))}|\le P e^{-dX^2}.
$$
On $\pi/2\le x_0\le\pi$ the real part of $\omega'(x_0+i\eta)$ is nonpositive by reflection and the sign of the principal branch (or use $\Im\sin(x_0+iy)\le0$ in the arcsine). Hence $\Im\omega\le0$. The contribution of this far half to $R|F_A|$ is at most
$1.43 R\exp((h-aT)c)/2<10^{-10}$. This majorant decreases for $R\ge16$, with $(aT-h)c>132$ there.

For $h\le0$, extend the Gaussian to infinity. The resulting bound is $1.43P/(2\sqrt{\pi d})+10^{-10}<.994$ for $W$. Replacing 1.43 by 1 for the plain integral gives a bound below $5/6$.

## Uniform comparison with the cubic

For $0<h\le7/2$, put $z=X+ic$, so $k=z/R$. Replace the integrand by
$\exp(i(az^3/12-hz))$. Its modulus has the same Gaussian bound. For $|x_0|\le.49$ we have $|k|\le.5$ and
$$
 |W(k)-1|\le .28 |k|^2,\qquad
 |\omega(k)-ak+ak^3/12|\le .017 |k|^5 .
$$
For the first inequality use $|\sin k|\le\cosh(.08)|k|$ and the positive binomial series of $(1-\sin^2 k/2)^{-1/2}$ at the radius bound. For the second, put $s=\sin^2 k$. Then
$$
 (\omega'/a)^2-(1-k^2/4)^2
 =\frac{k^2-k^4/8-(1+k^2/2-k^4/16)s}{2-s}.
$$
The cosine series gives $|s-k^2+k^4/3|\le .047|k|^6$ (successive absolute terms from degree 6 have ratio at most $1/56$). Substitution bounds the numerator by $.365|k|^4$. The denominator has magnitude at least 1.74. Since $|(\omega'/a)^2-1|\le .252/1.74<.15$, continuity gives $\Re(\omega'/a)\ge\sqrt{.85}$. Hence $|\omega'/a+1-k^2/4|>1.77$. Divide by this factor and integrate radially. This gives the stated phase remainder.

For complex exponents $p,q$, $|e^p-e^q|\le |p-q|\max(|e^p|,|e^q|)$ by integration along their segment. With $X$ now distributed on the full real line with density $\sqrt{d/\pi}\,e^{-dX^2}$, the central error in the scaled integral is at most
$$
 \frac{P}{2\sqrt{\pi d}\,T}
 \left[.28\,\mathbb E|z|^2+.017\,\mathbb E|z|^5\right].
$$
Omit the first term for the plain integral. Here $\mathbb E|z|^2=1/(2d)+c^2$ and
$$
 \mathbb E|z|^5\le\frac{2/d^2+(5/2)c^2/d+(15/8)c^4}{\sqrt{\pi d}}+c^5 .
$$
Expand $(X^2+s)^{5/2}$ to first order at zero in $s$, integrate the second derivative using $\sqrt{X^2+s}\le |X|+\sqrt s$, then take $s=c^2$. For both tails combined use $b=.49\cdot16$ and add $2.43P e^{-db^2}/(2\pi d b)+10^{-10}$. This covers the remaining near half, the full remaining cubic tail and the far half of the original integral.

## Bounding the cubic without locating its peak

The scaled cubic integral on the whole shifted line is $C Y(Ch)$ where $C=2^{5/6}$ and
$$
 Y(w)=(2\pi)^{-1}\int_{\mathbb R+i\eta}\exp(i(s^3/3-ws))\,ds,\qquad \eta>0 .
$$
This real function is independent of the positive shift by Gaussian decay. Differentiating under the integral and integrating by parts gives $Y''=-wY$. At zero, for $j=0,1$,
$$
 Y^{(j)}(0)=\frac{\sqrt3}{2\pi}\int_0^\infty s^j e^{-s^3/3}\,ds .
$$
Deform the ends to the rays of angles $5\pi/6$ and $\pi/6$. On a connecting arc of radius $r$ the sine of triple angle is bounded below by a positive constant times $\eta/r$, so even the differentiated integrand decays there. The phases of the two ray contributions give the same real prefactor for both $j$.

The energy $E=Y^2+(Y')^2/w$ satisfies $E'=-(Y')^2/w^2$ on $w>0$. On $[0,1]$ the two series starting with the positive initial values are alternating with decreasing terms. Thus $Y>0$ and $Y'$ decreases to $Y'(1)>0$. For $w\ge1,2,3$ respectively, $C\sqrt E$ is less than $.955,.879,.749$, respectively. The first bound on $C|Y|$ therefore extends to zero.

Here are details of the rational check. On $[0,4]$ integrate the exponential Taylor polynomials of orders 103 and 104 for lower and upper initial data. The positive tail costs at most $4^{j-2} e^{-64/3}$ by comparison with $s^2 e^{-s^3/3}$. Generate the two series with $a_2=0$ and $a_{n+3}=-a_n/((n+3)(n+2))$. Enclose each series and derivative at 1, 2 and 3 between the 25- and 26-term partial sums of each residue class. Their tails decrease by the recurrence. The check uses Machin's formula for $\pi$, integer square roots and exponential series with geometric tails.

Combining the cubic bound with both errors at the upper end of each range gives the following strict bounds. For the last two rows $Ch$ exceeds 2 and 3 respectively.

| $h$ | cubic | $R\lvert F_W\rvert$ | $R\lvert F_1\rvert$ |
|---|---:|---:|---:|
| $(0,1.25]$ | .955 | .990 | .975 |
| $(1.25,2.5]$ | .879 | .987 | .961 |
| $(2.5,3.5]$ | .749 | .976 | .920 |

The integer endpoints matter to both the contour shift and the clipped estimate. These bounds do not extend by this argument to fractional sites.
