# Locating the global maximum of the finite cosine transform

Research argument for external review · 12 December 2026 · [Executable checks](certify.py) · [Second calculation](crosscheck.py)

## Result

Write $F=I/(2\pi)$ where
$$
I(t,x)=\int_{-\pi}^{\pi} e^{i(t\cos k+xk)}\,dk,\qquad t>0,\quad x\in\mathbb R.
$$
This is the convention of [latticeKernel1](../../OscInt/Statements/LatticeExplicit.lean).
Let $C=\sup_{t,x} t^{1/3}|I|$ and $A=C/(2\pi)$. The following lower endpoints
each have an upper endpoint obtained by adding $10^{-45}$.

| Quantity | Strict lower endpoint |
|---|---|
| $C$ | 5.049578530471845788237787452996655243116044449 |
| $A$ | 0.803665383655303094080832053260491862098304619 |

The maximizers are $(t_*,\pm x_*)$. Their positive coordinates lie within
$4\cdot10^{-47}$ in Euclidean distance of the rational point

$$
p=(5.79507613599418653783926585461508879279072494483829,\quad
4.40305399346571314814660148898799410751304960853274).
$$

The normalized score is strictly below $L=0.80366525$ outside the two closed
squares of radius 0.001 in the maximum norm about the reflected candidates.
For separable products in $d$ dimensions at a common time, the sharp normalized
constant is $A^d$ by taking each coordinate equal to either maximizer. The same
argument cannot transfer the equality case to integer lattice sites.

The input point refines the earlier local B3 numerical search. It has no privileged
status in either check. This result pairs an analytic reduction with finite interval
computations. No Lean theorem or third-party review is asserted.

## 1. Reduce the unbounded region

Reflection of $k$ gives $F(t,-x)=F(t,x)$. Put $\nu=|x|$. For $\nu>0$ define
$$
H=\int_0^\infty e^{-\nu s-it\cosh s}\,ds .
$$
Then
$$
F=e^{i\pi\nu/2}J_\nu(t)+\frac{\sin(\pi\nu)}{\pi}H. \tag{1}
$$
This endpoint term matters for fractional frequencies. Set $\theta=k-\pi/2$
and $f(\theta)=e^{i(\nu\theta-t\sin\theta)}$. After removing the phase,
$I$ becomes $\int_{-\pi}^\pi f+(e^{-2\pi i\nu}-1)\int_{\pi/2}^{\pi} f$.
By [Schläfli's formula](https://dlmf.nist.gov/10.9#E6) the first integral is
$2\pi J_\nu+2\sin(\pi\nu)B$, with $B=\int_0^\infty e^{-\nu s-t\sinh s}\,ds$.
Move the second integral up a rectangle. Its top edge vanishes because
$\cos\theta\le0$ on this interval of real parts and $\nu>0$. Its value is
$i e^{i\pi\nu/2}H-i e^{i\pi\nu}B$. The $B$ terms cancel. At $\nu=0$ use
$F=J_0$ directly.

We have $|H|\le1/\nu$ and $|H|\le\sqrt{\pi/(2t)}$. For the latter, set
$w=2\sinh(s/2)$ and rotate to $w=e^{-i\pi/4}r$. The integrand after taking
out $e^{-it}$ is
$$
e^{-it w^2/2}\frac{e^{-2\nu\operatorname{asinh}(w/2)}}{\sqrt{1+w^2/4}} .
$$
In this sector $\Re w^2\ge0$, the principal square root has real part at least
one and $|w/2+\sqrt{1+w^2/4}|\ge1$. Thus all branches used are analytic
and the modulus on the arc of radius $R$ at angle $-\theta$ is bounded by
$e^{-t R^2\sin(2\theta)/2}$. The arc is $O(1/(tR))$ by
$\sin(2\theta)\ge4\theta/\pi$. Integration on the ray gives the claim.

For $t>\nu$, [Nicholson's integral](https://dlmf.nist.gov/10.9#E30) and
[the integral for $K_0$](https://dlmf.nist.gov/10.32#E9) give
$$
J_\nu(t)^2\le J_\nu(t)^2+Y_\nu(t)^2
\le\frac8{\pi^2}\int_0^\infty\frac{t\cosh v}{2(t^2\cosh^2 v-\nu^2)}\,dv
=\frac{2}{\pi\sqrt{t^2-\nu^2}} .
$$
Indeed, replace $\sinh u$ by $u$ in the negative exponential, integrate
$e^{-2tu\cosh v}\cosh(2\nu u)$ in $u$ by positivity, then set $y=\sinh v$.
For positive order we also use the published bound
$|J_\nu(t)|\le0.676\,\nu^{-1/3}$
([Landau, summary item 3](https://ejde.math.txstate.edu/conf-proc/04/l1/landau.pdf),
[full paper](https://doi.org/10.1112/S0024610799008352)). This external
inequality is a hypothesis of the computation. Item 4 of the same summary
bounds the integer-site normalized score by $0.786$.

For $t\ge20$, put $P=\sqrt{2\pi}$ and $q=t^{-1/6}$. The three rows bound
$t^{1/3}|I|$ by quantities strictly below 5.

| Region | Upper bound |
|---|---|
| $0\le \nu/t\le1/2$ | $Pq(2(3/4)^{-1/4}+1)$ |
| $1/2\le\nu/t\le4/5$ | $2Pq(9/25)^{-1/4}+4q^4$ |
| $4/5\le\nu/t$ | $2\pi(0.676)(5/4)^{1/3}+(5/2)q^4$ |

For $0<t\le1/2$, use $2\pi t^{1/3}<5$. If $t\le20$ and $\nu\ge24$,
partition at $\pm\pi/2$. The phase derivative on each of the three intervals
is monotone and at least $\nu-t$. Integration by parts bounds each integral
by $2/(\nu-t)$ since the total variation of the reciprocal is the difference
of the endpoint reciprocals. Hence $t^{1/3}|I|\le 6\sqrt[3]{20}/4<5$.
The function `tail()` checks rational majorants. Since $5<2\pi L$, it remains
to cover $[1/2,20]\times[0,24]$.

## 2. Bound every point between evaluations

For $F$, differentiation under the integral gives
$|\partial_t^p\partial_x^q F|\le\pi^q/(q+1)$ for nonnegative integers
$p,q$, and $|F_{tt}|\le1/2$ by averaging $\cos^2 k$. Put $V=t^{1/3}F$.
On the rectangle, $|V_{xx}|\le10$ and
$$
|V_{tt}|\le3\left(\frac12+\frac{2}{3t}+\frac{2}{9t^2}\right)\le\frac{49}6.
$$
Linear interpolation on an interval of length $h$ has norm error at most
$h^2\sup|f''|/8$ by the integral remainder, valid for complex values too.
Apply this twice using that interpolation is a convex combination. Inside a
square of side $1/d$, $|V|$ is at most the largest corner modulus plus
$109/(48d^2)$. Roundoff of at most $E=10^{-50}$ per component of $F$
adds at most $6E$.

`cover()` starts with 7,488 squares of side $1/4$. It discards a square
only by strict comparison at all four corners, or records that its entire
closure lies inside the designated peak square. Every other square is
quartered. The corner comparison uses sixth powers on nonnegative numbers,
$t^2(\Re(F)^2+\Im(F)^2)^3$, avoiding roots. All coverage decisions use
integers or fractions. The subdivisions terminate by $d=16384$. Recorded
areas sum exactly to 468. The area test supplements the explicit tiling,
since area alone could miss isolated points. See [the run](results/certify.log) and [the separate integer comparison](INTEGER.md).

## 3. Prove uniqueness and enclose the maximum

On the peak square let $U=\frac13\log t+\log|F|$. With the real dot
product on complex numbers write $a=F\cdot F$, $b_i=F\cdot F_i$. Then
$$
U_i=b_i/a+\mathbf{1}_{i=t}/(3t),\qquad
U_{ij}=(F_i\cdot F_j+F\cdot F_{ij})/a-2b_ib_j/a^2
-\mathbf{1}_{i=j=t}/(3t^2).
$$
Each component of a center derivative with $q$ frequency derivatives is
widened by
$E+0.001(\pi^q/(q+1)+\pi^{q+1}/(q+2))$
using the derivative bounds above. `jet()` evaluates these formulas
with closed rational intervals. Positivity of $a$ is checked before division.
The bounds include $U_{tt}<-0.40$, $U_{xx}<-1.90$, and $|U_{tx}|<0.30$.
The determinant test gives $D^2U\prec-\mu I_2$ with $\mu=1/4$.
At the exact rational center, $\|\nabla U(p)\|_2<g=10^{-47}$.

The center beats both barriers. Continuity and the exclusions give a global
maximum inside the compact rectangle. Every maximizer in the nonnegative
half-plane is in the peak square and is an interior point of the original
domain. Its gradient vanishes. Strict concavity on the convex square gives
uniqueness. Integrating the Hessian along the line from $p$ to the maximum
gives distance below $g/\mu$. Completing the square in the upper Taylor
bound gives $U_{\max}-U(p)\le g^2/(2\mu)$. The score comparison uses
$e^y\le1/(1-y)$ for $0\le y<1$ and sixth powers again.

## 4. Integer evaluation and error ledger

[The evaluator](spectrum.py) uses the [Bessel generating function](https://dlmf.nist.gov/10.12#E1)
at $i e^{ik}$ to pair orders $n$ and $-n$. With $s(x)=\sin(\pi x)/(\pi x)$
extended by $s(0)=1$,
$$
F=J_0(t)s(x)+\sum_{n\ge1}i^n J_n(t)(s(x-n)+s(x+n)).
$$
The following estimates justify every component bound. All sums used for
the finite majorants in `budgets()` are rational.

1. Keep $n<96$ and $j<80$ in the [series for $J_n$](https://dlmf.nist.gov/10.2#E2),
   whose unsigned term is $y^{n+2j}/(j!(n+j)!)$, $y=t/2\le10$.
   For $n\ge96$ the inner multiplier is at most $e^{100/97}<9$.
   Both signs together cost at most
   $18(10^{96}/96!)/(1-10/97)$. The lost $j\ge80$ terms cost at most
   $2\cdot3^{10}(10^{80}/80!)^2/(1-100/81^2)$
   using $(n+j)!\ge n!j!$. These bounds justify the sum and differentiation.
2. Use scale $S=10^{80}$ with floor after each positive recurrence step.
   In the leading sequence, factors are $y/n$, then along each row
   $y^2/(j(j+n))$. Any subproduct in the first sequence is at most
   $e^{10}$ and in the second at most $e^{20}$ by the exponential series
   and its square. Each unit floor error can therefore contribute at most
   $3^{30}$ units to a term. The total is bounded by
   $2\cdot96\cdot80(96+80)3^{30}/S$. A rounded zero stays zero.
   The three errors together are below $3\cdot10^{-53}$.
3. Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ and alternating
   remainders give $P/S<\pi<(P+1)/S$. Reduce $x=m+r$ with $|r|\le1/2$,
   compute $s(r)$ and $\cos(\pi r)$ by 80 terms at $Pr/S$.
   Each scaled recurrence has absolute factor at most $4/((2j)(2j-1))$,
   so even $80^2 3^4$ units covers accumulated rounding. The argument
   error costs at most one unit by the integral representation of sinc
   and the cosine derivative. The omitted series is bounded by $2^{160}/160!$.
   Combined error is below $10^7$ units.
4. For $d=x-n\ne0$, use $s(d)=(-1)^{m-n}s(r)r/d$ with $|r/d|\le1$.
   At zero return one exactly. For local derivatives only, $|d|\ge1/3$
   and $s'=(\cos(\pi d)-s)/d$, $s''=-\pi^2s-2s'/d$.
   The weight error is below $10^{12}/S$ even with the floors
   and the error in $\pi^2$. Indeed the first derivative costs at most
   $3(2\cdot10^7+1)+1$ units, the second at most
   $10(10^7+1)+8+6(6\cdot10^7+4)+2$ units.
   The true weights and up to two derivatives have magnitude below 10
   by the integral for sinc. Each computed Bessel coefficient has magnitude
   below 2 since $|J_n|\le1$ by its integer integral. Thus
   $10(3\cdot10^{-53})+2\cdot96\cdot2\cdot10^{12}/S<E$.
5. The time derivative is $i(F(t,x-1)+F(t,x+1))/2$ by multiplication by
   $i\cos k$. Applying it twice or to $F_x$ preserves the component budget.
   Remaining products and sums use exact integers or fractions.

## 5. A separate numerical route

[The second implementation](crosscheck.py) imports no primary evaluation code.
It integrates $\int_0^1 e^{it\cos(\pi u)}\cos(\pi xu)\,du$ with four
equal panels. On a complex disk of radius $1/2$ around a panel midpoint,
the modulus is bounded by $M=\exp(20\sinh(\pi/2)+12\pi)$. On the real panel
the Taylor ratio is at most $1/4$. A positive $n$-node Gauss rule integrates
degree $2n-1$ exactly, so the error after summing panels is at most
$2M4^{-2n}/(1-1/4)$, accounting for both integral and rule. Arb encloses
the nodes, weights, functions and matrix products.

The second search uses rectangular spacings $1/6,1/8$ and nine children.
It interpolates $F$ and $Lt^{-1/3}$ separately using the latter's second
derivative $4L/(9t^{7/3})$. At the center it integrates the original
complex exponential with each derivative factor over $[-\pi,\pi]$ and
uses logarithmic derivatives by complex division. The two routes share
the mathematical reduction and target, and were written by the same
assistant. Agreement reduces implementation risk. Independent authorship,
a blind mathematical review and formal verification remain open.
