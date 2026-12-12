# Sharp correction at a fixed leading coefficient

12 December 2026 · Research proof for review · [Specifications](review/QUESTIONS.md) · [Verification map](AUDIT.md)

### Statement

For $t>0$ and real $x$ put
$$
 F(t,x)=(2\pi)^{-1}\int_{-\pi}^{\pi} e^{i(t\cos k+xk)}\,dk,\qquad
 A(u)=2^{1/3}\operatorname{Ai}(2^{1/3}u).
$$
Write $d$ for the rightmost negative stationary point of $A$,
$b=A(d)=0.67488509643047749652017704178989\ldots$.
In each domain below the table gives a strict lower endpoint for the least
$C$ such that
$$
 |F(t,x)|\le b t^{-1/3}+C/t.
$$
Add $10^{-44}$ for a strict upper endpoint. The only maximizers of
$S=t|F|-bt^{2/3}$ are the indicated point and its reflection in $x$.
Coordinates are rounded here. The exact rational centers in [targets.py](targets.py)
have Euclidean error less than $2\cdot10^{-47}$.

| Domain | Lower endpoint for $C$ | $t$ | $\lvert x\rvert$ |
|---|---|---:|---:|
| All real frequencies | 0.45569695406765606287014165716968189137196911 | 7.062919494 | 5.469737305 |
| Real frequencies, $t\ge64$ | 0.40832948266889754017181579925166789723701696 | 66.784193642 | 63.492348053 |
| Integer frequencies | 0.09796260927986957228106903620656607556619113 | 0.874819795 | 0 |

Sharpness here keeps the leading coefficient exactly $b$. A larger value
changes the optimization. With any smaller value no finite $C$ suffices,
as evaluation at $t+d t^{1/3}$ or the nearest integer shows below.
Multiply the whole inequality by $2\pi$ for the OscInt convention. The
older constant 5.04957853… optimizes a different one-term inequality.

### The two ends of the oscillatory integral

Reflection allows $\nu=|x|$. For $\nu>0$ set
$H_\nu=\int_0^\infty e^{-\nu s-it\cosh s}ds$. The identity used throughout is
$$
 F=e^{i\pi\nu/2}J_\nu(t)+\pi^{-1}\sin(\pi\nu)H_\nu. \tag{1}
$$
At zero use $F=J_0$. To derive (1), put $\theta=k-\pi/2$ and
$f(z)=e^{i(\nu z-t\sin z)}$. The phase-removed integral times $2\pi$
is $\int_{-\pi}^\pi f+(e^{-2\pi i\nu}-1)\int_{\pi/2}^\pi f$.
The first term is $2\pi J_\nu+2\sin(\pi\nu)L$ with
$L=\int_0^\infty e^{-\nu s-t\sinh s}ds$ by
[Schläfli's formula](https://dlmf.nist.gov/10.9#E6).
Moving the second integral straight up gives
$i e^{i\pi\nu/2}H_\nu-i e^{i\pi\nu}L$, as $\cos(\Re z)\le0$ on the
rectangle and the top decays exponentially. The $L$ terms cancel.

We use $|H_\nu|\le\min(1/\nu,\sqrt{\pi/(2t)})$. For the Gaussian bound
rotate $w=2\sinh(s/2)$ to angle $-\pi/4$. The non-Gaussian factor
$e^{-2\nu\operatorname{asinh}(w/2)}/\sqrt{1+w^2/4}$ has modulus at most
one, since the principal square root has real part at least one and
$\Re w\ge0$. The connecting arc of radius $R$ costs $O(1/(tR))$
by the exponential $e^{-tR^2\sin(2\theta)/2}$ and concavity of sine.

For $t>\nu$, [Nicholson's integral](https://dlmf.nist.gov/10.9#E30)
and [the integral for $K_0$](https://dlmf.nist.gov/10.32#E9) yield
$$
J_\nu^2\le J_\nu^2+Y_\nu^2
\le \frac8{\pi^2}\int_0^\infty
\frac{t\cosh v}{2(t^2\cosh^2 v-\nu^2)}\,dv
=\frac{2}{\pi\sqrt{t^2-\nu^2}} .
$$
Replace $\sinh u$ by $u$ inside the negative exponential, integrate
$e^{-2tu\cosh v}\cosh(2\nu u)$ on $u\ge0$, then use $y=\sinh v$.
The present proof needs no numerical upper bound imported from Landau.

### Exterior regions

Write $r=t^{1/3}$, $h=r^{-2}$, $\delta=(\nu-t)/r$.
If $\nu>t$, split at $\pm\pi/2$. Integration by parts with monotone phase
derivative bounded below by $\nu-t$ gives $|F|\le3/(\pi(\nu-t))$.
For $t\le125$ this handles $\nu\ge t+10$ since $r\le5$.
For $t\ge64$ this handles $\delta\ge2$.
For $t\ge64$ and $\delta\le-2$, the bounds just proved give
$$
 r|F|\le
 \begin{cases}
 (2(9/5)^{1/4}+1)/(2\sqrt{2\pi}),&\nu/t\le2/3,\\
 \sqrt{2/\pi}\,(15/4)^{-1/4}+3/(32\pi),&\nu/t\ge2/3.
 \end{cases}
$$
In the second line $1-(\nu/t)^2\ge h(4-4h)$ and $h\le1/16$.
Each exterior bound is below $b-0.01$.

### A uniform expansion with an explicit remainder

For $r\ge5$, $|\delta|\le2$, set
$$
 B=-A^{(5)}/120,\qquad P=-A^{(7)}/5040+A^{(10)}/28800.
$$
We claim
$$
 \left|rJ_\nu(t)-A(\delta)-hB(\delta)-h^2P(\delta)\right|<h^3. \tag{2}
$$
Schläfli gives $J_\nu$ as $1/\pi$ times the real part of the integral of
$f$ from zero to $\pi$ and on to $\pi+i\infty$. Use the ray
$z=\lambda s/r$, $\lambda=1+i/\sqrt3$, $0\le s\le r$, a horizontal segment
to the vertical line at $\pi$, and the remaining vertical tail.
Put $\eta=1/\sqrt3$, $w=\lambda s$.
For $u=s/r\le1$ we have $\cos u\le1-11u^2/24$ and
$\sinh(\eta u)/(\eta u)\le1+u^2/16$ by geometric control of the series.
Consequently
$\log|f|\le2\eta s-0.22s^3$. For the cubic approximation the last
coefficient is $4\eta/9>0.22$.

In the exponent the difference $E$ from $i(\delta w+w^3/6)$ begins with
$h e_1+h^2 e_2$, $e_1=-iw^5/120$, $e_2=iw^7/5040$.
Series tails starting at orders $5,7,9$ are bounded respectively by
$0.018hs^5,\ 0.0006 h^2s^7,\ 0.000011h^3s^9$ since the ratios
are at most $(4/3)/((n+1)(n+2))$.
Taylor's integral remainder along the line between exponents bounds
the error of retaining $1+h e_1+h^2(e_2+e_1^2/2)$ by
$$
 h^3 e^{2\eta s-0.22s^3}
 \left[0.000011(s^9+s^{12})+0.000001s^{15}\right].
$$
Here $|E^2-h^2e_1^2|/2\le |E-he_1|\,0.018hs^5$.
The integral including $|\lambda|/\pi$ is below $0.8h^3$.
[tail.py](tail.py) bounds $e^{2\eta s-0.04s^3}<11$, then majorizes
each moment of $e^{-0.18s^3}$ by log convexity between powers
$3j-1$ and $3j+2$ with weights $2/3,1/3$. Those moments are
$(j-1)!/(3\cdot0.18^j)$ and $j!/(3\cdot0.18^{j+1})$.
[second_tail.py](second_tail.py) checks the gamma integrals directly.

The discarded exact contour costs at most $2r e^{-0.17r^3}<0.001h^3$
in $rJ_\nu$. Cosine decreases on the horizontal segment and the
vertical tail before scaling is at most $e^{-\nu\eta}/\nu$.
Extending the three model terms from $r$ to infinity costs less than
$0.001h^3$. Their modulus at $s\ge r$ is bounded by
$6e^{2(s-5)}e^{-0.20s^3}$ using $h\le1/25$ and degree at most ten.
Integrate with $s^3\ge r^3+3r^2(s-r)$. After division by $h^3$
these majorants decrease for $r\ge5$.

By the [Airy integral](https://dlmf.nist.gov/9.5#E4) the real ray integral
of the cubic model divided by $\pi$ is $A$, using the reflected ray
and the variable $-iw/2^{1/3}$. Differentiation adds $iw$. This yields
(2) including both signs in $P$.

### Why the Airy maximum is unique here

On $[0,\infty)$ the ray gives decay to zero by dominated convergence,
and its angle gives $A(0)>0$, $A'(0)<0$. The
[Airy equation](https://dlmf.nist.gov/9.2#E1) becomes $A''=2uA$.
A zero or nonnegative derivative while positive on the positive axis
would contradict decay or ODE uniqueness. On $[0,1]$, $Y(s)=A(-s)$
starts positive and increasing. Until a first zero it lies below its
tangent, so two integrations give
$Y(s)\ge Y(0)(1-s^3/3)+Y'(0)(s-s^4/6)>0$. Strict concavity and the
opposite derivative signs at the two checked endpoints enclose $d$.
For $u<0$, $(A^2-(A')^2/(2u))'=(A')^2/(2u^2)$. This energy is strictly
increasing over any nontrivial interval. At $d$ it equals $b^2$.
All earlier absolute values are smaller. Thus $|A|\le b$.

The independent gamma-series check starts from
$A(0)=(2/9)^{1/3}/\Gamma(2/3)$ and $A'(0)=-(4/3)^{1/3}/\Gamma(1/3)$
([initial values](https://dlmf.nist.gov/9.2#E3)). The coefficient
recursion is $a_k=2a_{k-3}/(k(k-1))$. Beyond degree 150 the ratio
every three powers at $|u|\le2$ is below $1/100$ for both the function
and derivative. The first three omitted coefficients satisfy the
check in [second_tail.py](second_tail.py), leaving radius $10^{-95}$
for either sum.

### Exclude every time from 125 onward

For each sign $\sigma=\pm1$,
$$
 (\sigma A-b)/h+\sigma B+h\sigma P+h^2
 \le 25(\sigma A-b)+\sigma B+|P|/25+1/625.
$$
The inequality uses $\sigma A-b\le0$. Add at most
$1/(\pi(1+\min(0,\delta)/25))$ for the endpoint in (1), or zero at sites.
[The first check](results/tail.txt) uses 512 intervals in $\delta$,
[the second](results/second-tail.txt) 1,000 with a different series and
algebraic grouping. Both enclose $A,A'$ by Taylor using $|A''|\le2.7$.
The first propagates derivatives by the ODE. The second explicitly uses
$A^{(7)}=72u^2 A+(40+8u^3)A'$ and
$A^{(10)}=(1600u^2+32u^5)A+(640+320u^3)A'$.
The resulting strict caps are **0.406 for real frequencies** and
**0.080 for integer sites**. All three witnesses exceed their respective caps.

### Compact exclusion by integer arithmetic

[cover.py](cover.py) tiles the remaining domain, including the continuous
extension at $t=0$. On $[0,64]$ take $0\le x\le t+10$, then take
$t-10\le x\le t+10$ through 125. Include all cells touching these
strips, with extra boundary points already covered by adjacent cells.
For the integer case use time intervals at each site.
Interpolate the complex function $G=tF$ linearly in each variable.
Differentiation under the integral gives
$|G_{tt}|\le2+t/2$ and $|G_{xx}|\le t\pi^2/3<10t/3$ for $t>0$.
The second derivative error on a segment of length $l$ is bounded by
$l^2\sup|G''|/8$ via the interpolation remainder kernel. Since
$bt^{2/3}$ is concave, the largest corner score plus the sum of those
errors bounds the entire cell. The site case omits the second coordinate.
A strict barrier test discards the cell or its entire closure must lie
inside the target square. Otherwise bisect every active axis. See
[all partition counts](results/cover.txt). The dyadic search used
134,056 distinct vertices across the three domains.

The evaluator [miller.py](miller.py) uses a backwards recurrence as a
proposal. Its acceptance test follows from an ODE. Let
$Q(k)=\sum_{n=-N}^N i^{|n|}a_{|n|}e^{ink}$ with $N=236$, coefficients
stored in units of $10^{-32}$. At $k=\pi/2$ it equals
$a_0+2\sum_{n>0,\ n\ {\rm even}}a_n$. The absolute Fourier sum of
$Q'+it\sin k\,Q$ is
$$
 \sum_{n=1}^N |2n a_n-t(a_{n-1}+a_{n+1})|+t|a_N|,\qquad a_{N+1}=0 .
$$
The zero mode vanishes. Multiply by $e^{-it\cos k}$ and integrate from
the anchor. The anchor error plus seven times this sum bounds the
uniform error by $10^{-25}$ for every accepted row. No recurrence stability
assumption is needed. This is a residual check on a trigonometric
polynomial built with [Miller's method](https://dlmf.nist.gov/3.6#iii).

Integrating the series against $e^{ixk}$ uses paired real sinc weights
$\operatorname{sinc}(\pi(x\pm n))$, with $\operatorname{sinc}(y)=\sin(y)/y$.
At integers take the coefficient directly. Otherwise reduce $x=m+u$,
$|u|\le1/2$, and use $(-1)^{m-n}u/(x-n)$ times the reduced weight.
The ratio has modulus at most one. Signs in `weights` also include powers
of $i$. Machin's identity with 40 alternating terms brackets $\pi$ to
one unit. The 50-term reduced sinc series has tail below one unit.
Each positive recurrence multiplier is at most $4/6$, so total floor
errors in the sum cost at most 150 units. The perturbed argument costs
at most a unit by the sinc integral. Even 10,000 units per weight including
division, $|a_n|\le2$, and the residual give component error below
$10^{-23}$. The vertex comparison rounds magnitudes up by integer square
root, uses a lower cube root for the penalty with $b$ rounded down and
adds $10^{-18}$ for both component errors times $t$.

### Second coverage and localization

[gauss_cover.py](gauss_cover.py) uses rectangles, three-way splits per
axis, and direct quadrature of
$\int_0^1 e^{it\cos(\pi u)}\cos(\pi xu)\,du$.
For $t\le1/3$, $S\le t^{2/3}(t^{1/3}-b)<0.02$.
Else compare $|F|$ to $b_0t^{-1/3}+L/t$, rounding both constants
down from the barriers. In addition to interpolating $F$, bound the
convex comparator's excess by its second derivative
$4b_0/(9t^{7/3})+2L/t^3$. See [the second partition](results/gauss.txt).

For an $n$-node positive Gauss rule on an interval and an analytic
integrand bounded by $M$ on its Bernstein ellipse of parameter two,
the error in the average is at most $8M2^{-2n}$. The Laurent series
under the Joukowski map bounds degree-$j$ Chebyshev coefficients by
$2M2^{-j}$. Truncate at $2n-1$, then bound the two remaining tails of
the integral and rule. On $[0,1]$ the imaginary width is $3/8$.
With $n=308$ take $M=\exp(125\sinh(3\pi/8)+135\cdot3\pi/8)$.
The 448-node local version adjusts the majorant for the derivative factors.

At each candidate [localize.py](localize.py) obtains the six center moments
of orders up to two by direct complex integration and by Gauss quadrature.
It differentiates $S$ separately with dot products and logarithmic derivatives.
In the square of radius $10^{-4}$ each component of a derivative with $q$
frequency differentiations is widened by
$10^{-4}(\pi^q/(q+1)+\pi^{q+1}/(q+2))$ from the absolute moments.
The code checks $F\ne0$, $\|\nabla S\|_1<10^{-47}$ at the center,
and $D^2S\prec-I/2$ on the square by a determinant test.
For the site case use its restriction to $x=0$. Each center beats
the exclusion level. Continuity and compactness give attainment. The
maximizer is interior in the active variables. Strict concavity gives
uniqueness. Integrating the Hessian to that maximum bounds displacement
by twice the center gradient norm. Completing the square bounds score
gain by its squared norm. These give the reported intervals.
[Both arithmetic routes are logged](results/local.txt).
