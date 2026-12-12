# A fractional-frequency correction to the Airy front

Research derivation · [Code](front.py) · [Adversarial checks](audit.py) · [Recorded output](results/audit.log)

## A testable obstruction

Let $F=I/(2\pi)$ as in [the peak argument](PROOF.md). Put $r=t^{1/3}$,
$\nu=|x|=t+\delta r$, $r\ge8$, $|\delta|\le2$. The two stationary points
merge at $k=\pi/2$ when $\nu=t$. Define
$$
A(\delta)=2^{1/3}\operatorname{Ai}(2^{1/3}\delta),\quad
B(\delta)=-\frac{4\delta A(\delta)+\delta^2 A'(\delta)}{30},\quad
D(t,\nu)=e^{-i(t+\pi\nu/2)}\frac{\sin(\pi\nu)}{\pi}.
$$
Here $A$ denotes a profile, distinct from the scalar maximum in the peak note.
The claim with an explicit remainder is
$$
\left|r e^{-i\pi\nu/2}F-A-\frac{B+D}{r^2}\right|\le \frac{5}{r^4}. \tag{2}
$$

For **each fixed** $\delta$ in this interval, as time varies continuously to
infinity the cluster set of $r^2(r e^{-i\pi\nu/2}F-A)-B$ is the **entire
closed disk of radius $1/\pi$**. In particular for any complex correction
$c$ depending only on that detuning,
$$
\limsup_{t\to\infty}\left|r^2(r e^{-i\pi\nu/2}F-A)-c\right|
=|B-c|+1/\pi .
$$
Thus the best such correction is $B$ and even that leaves a sharp residual
$1/\pi$. Sampling at integer sites alone gives zero endpoint contribution.

To see the disk, fix $\alpha\in[0,1/2]$ and choose times $t_n$ solving
$t_n+\delta t_n^{1/3}=2n+\alpha$ for large $n$. The left side is eventually
strictly increasing with derivative tending to one. Hence $t_{n+1}-t_n\to2$.
The modulus of $D$ is $\sin(\pi\alpha)/\pi$. The successive angular increments
tend modulo $2\pi$ to $-(2+\pi)$, an irrational rotation. For any tolerance
a finite initial orbit of this rotation is a net of the circle. An equally
long block starting sufficiently late shadows the rotated net to that
tolerance, by summing the finitely many increment errors. Each circle is
therefore attained as a set of subsequential limits. Vary $\alpha$ to fill
the disk. Equation (2) also excludes all other limits.

## Recover a universal correction by changing the window

For the specific window $W(k)=1-\cos^4 k$ the observable becomes
$$
F_W=\tfrac58 F(x)-\tfrac14(F(x-2)+F(x+2))
-\tfrac1{16}(F(x-4)+F(x+4)),
$$
suppressing $t$. This follows by expanding $\cos^4 k$. For any fixed
$|\delta|<2$, all five frequencies eventually lie in the domain of (2).
After removing the common phase, the weights on shifts $0,\pm2,\pm4$ are
$5/8,1/4,-1/16$, respectively. They sum to one and their first three
moments vanish. Taylor expansion in $\delta+j/r$ preserves $A+B/r^2$
up to $O(r^{-4})$. The endpoint terms cancel exactly at the displayed
order because $e^{i\pi j/2}D(t,\nu+j)=D(t,\nu)$ for the even shifts,
and the original weights sum to zero. Consequently
$$
r e^{-i\pi\nu/2}F_W=A+B/r^2+O(r^{-4}).
$$
The estimate is uniform on compact subintervals of $(-2,2)$. This window
has minimum degree within the class of polynomials in $\cos k$ equal to
one at the saddle with derivatives one through three vanishing there
and zero at the endpoints. Indeed the polynomial must be $1+O(z^4)$
at $z=0$ and zero at $z=-1$. Degree four then forces $1-z^4$.

The window changes the integral and requires **complex** values including
phase. It cannot be applied to intensities alone. Equal absolute input
errors can be amplified by a factor $5/4$ in the worst case, the sum of
the absolute coefficients. The residual examples are deterministic model
calculations. No instrument or noise performance is inferred.

## Derivation of (2)

Use (1) in [the peak note](PROOF.md). For $\nu>j$, substitution $v=e^{-s}$
and the beta integral give
$$
\int_0^\infty e^{-\nu s}(\cosh s-1)^j ds
=\frac{(2j)!}{2^j\nu\prod_{k=1}^j(\nu^2-k^2)}.
$$
Taylor expansion of $e^{-it(\cosh s-1)}$ on the real axis gives
$H=e^{-it}\sum_{j=0}^{m-1}h_j+R_m$, with
$h_0=1/\nu$, $h_j/h_{j-1}=-it(2j-1)/(\nu^2-j^2)$
and $|R_m|\le |h_m|$ for $m<\nu$. This is a finite Taylor bound.
There is no infinite series assumption. With $m=1$ the scaled endpoint
differs from $D/r^2$ by at most
$$
\frac1\pi\left(\frac{2}{(1-2/r^2)r^4}+\frac{rt}{\nu(\nu^2-1)}\right)
<0.72/r^4
$$
since $\nu\ge(31/32)r^3$.

For $J_\nu$, integrate $f(z)=\exp(i(\nu z-t\sin z))$ along a path from
zero to $\pi$ and then vertically to $\pi+i\infty$. Its real part divided
by $\pi$ is $J_\nu(t)$ by [Schläfli](https://dlmf.nist.gov/10.9#E6).
Deform the first part to $z=\lambda s/r$, $\lambda=1+i/\sqrt3$,
$0\le s\le S\le r$, followed by a horizontal segment to the vertical ray.
Write $a=1/\sqrt3$ and $w=\lambda s$. For $u=s/r\le1$,
$\cos u\le1-11u^2/24$ and $\sinh(au)/(au)\le1+u^2/16$
by the power series with its geometric tail. Hence
$$
\log|f(z)|=t\cos u\sinh(au)-\nu au\le2as-0.22s^3.
$$
This bound at $S$ applies along the horizontal segment by monotonicity of
cosine. The vertical tail has absolute integral at most $e^{-\nu aS/r}/\nu$.

Take $S=r$ for the asymptotic statement. The phase on the ray is
$$
i(\delta w+w^3/6)+E,\qquad
|E|\le0.018 s^5/r^2,\quad |E+iw^5/(120r^2)|\le0.0006s^7/r^4 .
$$
These follow by majorizing the sine series starting with orders five
and seven at $|z|\le2/\sqrt3$. The geometric ratios are at most
$(4/3)/42$ and $(4/3)/72$. The cubic part has real exponent
$-a\delta s-4as^3/9$. Every convex interpolation of the exact and
cubic exponents has real part at most $2as-0.22s^3$. Taylor's integral
remainder for the exponential thus bounds the error after retaining
$1-iw^5/(120r^2)$ by
$$
\frac{0.0006s^7+0.018^2s^{10}/2}{r^4}\,e^{2as-0.22s^3}.
$$
Since $e^{2as-0.1s^3}\le5$, the integral times $|\lambda|/\pi<0.37$ is
below $3.33/r^4$. For an elementary check bound $s^7,s^{10}$ by one
on $[0,1]$ and by $s^8,s^{11}$ above one. The latter integrals with
$e^{-0.12s^3}$ over the whole half-line are $2/(3\cdot0.12^3)$ and
$2/0.12^4$.

The omitted horizontal and vertical pieces and the extension of the two
model terms from $r$ to infinity together cost less than $0.01/r^4$.
For detail, the first two cost at most $2r e^{-0.2r^3}$ after scaling.
For $s\ge r\ge8$, the model integrand including its linear correction
is bounded by $(1+0.018s^3)e^{-0.2s^3}$ since $s^5/r^2\le s^5/64$
and the unused cubic decay absorbs $(s/8)^2$.
Indeed $4a/9-2a/64-0.2>0.038$ and
$2\log(s/8)\le(s-8)/4$. Integrate using
$s^3\ge r^3+3r^2(s-r)$ and $s^3\le r^3 e^{3(s-r)/r}$.
All resulting polynomial times exponential bounds decrease after multiplying
by $r^4$ for $r\ge8$.

By the [Airy contour integral](https://dlmf.nist.gov/9.5#E4), the real part
of the positive ray integral of $e^{i(\delta w+w^3/6)}dw$ divided by $\pi$
is $A$. Use the conjugate negative ray and the change of variable
$z=-iw/2^{1/3}$. Differentiation adds $iw$. The first correction is
$-A^{(5)}/120=B$ by [the Airy equation](https://dlmf.nist.gov/9.2#E1),
$A''=2\delta A$. Adding the bounds proves (2).

## Two numerical algorithms for large time

**Fixed contour.** Take $S=8$. Both tail exponents are below $-100$.
The unscaled error in $J_\nu$ is below $2e^{-100}$. To integrate on
$[0,8]$ use 96 Gauss nodes. On its Bernstein ellipse of parameter two,
$\Re s\in[-1,9]$, $|\Im s|\le3$ and $|s|\le9$. With $x=\Re s$,
$y=\Im s$, the cubic contribution to the real exponent is
$(4a/9)(-x^3+3xy^2)\le(4a/9)54$. Put $W=9|\lambda|$.
The exponent is bounded above by
$$
(4a/9)54+2W+\frac{W^5}{120\cdot64(1-W^2/(42\cdot64))}<52 .
$$
The Chebyshev coefficients of degree $k$ have modulus at most
$2e^{52}2^{-k}$ by the Laurent series on the circle under the
Joukowski map. Truncating at degree 191 and using positive weights,
exactness and interval length gives error at most
$10\cdot8e^{52}2^{-192}/(\pi r)$ since $8|\lambda|<10$.

**Airy derivatives.** Let $h=r^{-2}$, $y=iw$. Multiply the cubic
integrand by
$$
\exp\left(-\sum_{k\ge1}\frac{y^{2k+3}h^k}{(2k+3)!}\right)
=\sum_{n\ge0} h^n\sum_{\ell=0}^n c_{n\ell} y^{2n+3\ell}.
$$
Differentiation in $h$ gives the recurrence in `coefficient()` with
$c_{00}=1$. Integrated on the full ray, each power becomes the corresponding
Airy derivative. Only finitely many coefficients are integrated this way.

For $s\le8$ take the Cauchy circle $|h|=1/32$, and for $s\ge8$ take
$|h|=2/s^2$. Both give $|hw^2|\le8/3$. The perturbation of the cubic
is bounded by the cubic modulus times
$(8/3)/(20(1-(8/3)/42))$. Thus the full integrand on the circle has
modulus at most $M(s)=e^{2as-0.215s^3}\le e^2$.
On $[0,8]$ summing Cauchy remainders for $N$ retained powers costs at
most $50(32h)^N/r$ for $J_\nu$, since $32h\le1/2$.
On $[8,\infty)$ the extension of the first $N\le12$ coefficients
costs at most the integral of
$12 M(s)(s/8)^{22}|\lambda|/(\pi r)$. Here
$M(s)\le e^{-100-40(s-8)}$ and $22\log(s/8)\le3(s-8)$, so this
costs less than $e^{-100}$. With the two exact contour tails the error is
at most $50(32h)^N/r+3e^{-100}$. The code additionally checks Arb radii.

**Cross-check.** The alternative in [audit.py](audit.py) uses slope
$1/2$ instead of $1/\sqrt3$, adaptive integration, a sine polynomial
through degree 51 and direct Laplace integration to $\nu s=106$.
The real decay inequality there is $s-0.2s^3$ from the same cosine
bound and $\sinh(u/2)/(u/2)\le1+u^2/20$. The tails after $s=8$
cost less than $2e^{-94.4}$. The exponent error on the ray is below
$10^{18}(1.12)^{53}/53!$ by the complex sine series with $|z|\le\sqrt{1.25}$
(the slack from using 1.12 absorbs the geometric tail).
The included radius $10^{-39}$ covers both effects. The separate Laplace
tail costs at most $e^{-106}/\nu$. At moderate times the audit also
integrates the original real interval directly.
