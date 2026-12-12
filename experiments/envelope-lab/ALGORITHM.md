# Find the largest continuous response without a full frequency scan

[Executable](fast.py) · [Benchmark](BENCHMARK.md) · [Tests](results/recheck.txt)

### 1. Localize before searching

Use the notation of [CONSTANTS.md](CONSTANTS.md). Take $4096\le t\le10^{18}$,
$r=t^{1/3}\ge16$, $v=t+dr$. The continuous maximum and the maximum on
$q^{-1}\mathbb Z$ for any positive integer $q$ have a positive-frequency
representative in $[v-2,v+2]$. Here is an explicit certificate.

Outside $|\delta|\le2$ the bound on $r|F|$ loses at least 0.01 relative to
$b$, so $S<-2$. Within this region the endpoint in $S$ costs at most
$1/(\pi(1-2/256))<0.33$. The intervals of [tail.py](tail.py)
are $[i/128,(i+1)/128]$. For $-141\le i\le-65$,
$A>0.59$, $A''<-0.56$ and $|B|+|P|/256+1/65536<0.18$.
Here $r^2(A-b)\le-0.28 s^2$, $s=x-v$. For $|s|\ge2$ this gives
$S<-0.60$. On every other interval of the region the direct bound
$256(|A|-b)+|B|+|P|/256+1/65536+0.33<-0.62$ is checked.
For $|s|\le1/2$ the detuning is covered by $-108\le i\le-100$.
There $A''>-1.3$ and the correction budget without the endpoint
is below 0.10. Hence $S>-0.65/4-0.10-0.33>-0.60$. A nearest grid
point always qualifies. All inequalities are in the scaled residual.

### 2. Compress the full profile in a time-dependent polynomial

The [earlier evaluator](reference/legacy.py) evaluates Bessel functions
of a changing order. Here the Airy argument stays at **one stationary
point**. Expand jointly in $\rho=1/r$ and the frequency offset $s$.
With $y=iw$ on the contour of the constants note the extra exponential is
$$
 \exp\left(s\rho y-\sum_{k\ge1}\frac{y^{2k+3}\rho^{2k}}{(2k+3)!}\right).
$$
Omit the linear part temporarily and denote the coefficient of $\rho^{2k}$
by $\sum_{\ell=0}^k c_{k\ell} y^{2k+3\ell}$.
The starting coefficient is $c_{00}=1$, with zero outside the triangle.
Logarithmic differentiation gives
$c_{k\ell}=-\sum_{j=1}^k j c_{k-j,\ell-1}/(k(2j+3)!)$ for $k>0$.
Restoring the linear part and integrating the retained terms over the
full ray gives the following polynomial approximation to $tJ_{v+s}(t)$:
$$
 U(s)=\sum_{2k+m<N} r^{2-2k-m}\frac{s^m}{m!}
 \sum_{\ell=0}^k c_{k\ell} A^{(2k+3\ell+m)}(d).
$$
All needed derivatives follow by differentiating $A''=2uA$ with
$A(d)=b$, $A'(d)=0$. These coefficients can be cached across times.
Only the powers of $r$ need updating. The degree is chosen by a bound.

**Error.** Write $w=\lambda z$ for real $z\ge0$, $\lambda=1+i/\sqrt3$.
For $z\le8$ take the Cauchy circle $|\rho|=1/6$ in the power series above.
For $z\ge8$ use $|\rho|=\sqrt2/z$. On both circles
$|\rho^2w^2|\le8/3$. The sine-series perturbation relative to the cubic
is at most $(8/3)/(20(1-(8/3)/42))$. With $|s|\le2.01$, the modulus of
the full integrand is at most $\exp(z-0.215z^3)\le e^2$.
On the inner circle the linear tilt is bounded by
$|d|/\sqrt3+2.01|\lambda|/6$. On the outer circle use the larger
$|d|/\sqrt3+2.01|\lambda|\sqrt{2}/8<1$. At $z=8$ the exponent
$z-0.215z^3$ is below $-100$ with derivative below $-40$.
On $[0,8]$ the sum of omitted coefficients costs at most
$50r^2(6/r)^N$ in $tJ$, since $6/r\le3/8$.
Beyond eight the retained coefficients extended to infinity cost less
than $te^{-100}$ for $N\le60$. Indeed their pointwise sum is bounded by
$60e^{-100-40(z-8)}(z/8)^{59}$, using
$1/(r|\rho|)\le z/8$ on that circle. Integrate with
$\log(z/8)\le(z-8)/8$ and include $r^2|\lambda|/\pi$.
The exact horizontal and vertical pieces after truncating at eight
cost at most $2te^{-100}$ as in (2). The error bound is therefore
$50r^2(6/r)^N+3te^{-100}$. No convergence of a full integrated asymptotic
series has been assumed.

### 3. Compress the endpoint without dropping it

For real $s$ in the same interval put $L=v-2.01$.
Retain $J$ terms of the beta moments in [RECORDS.md](RECORDS.md)
for $tH_{v+s}$. Expand those rational terms in $s$ through degree
$J-1$, giving the second polynomial after multiplication by $e^{-it}/\pi$.
With $J<L$, the error before the division by $\pi$ is bounded by
$$
 E_J=\frac tL\left[\left(\frac{2.01}{v}\right)^J+
     \prod_{k=1}^J\frac{t(2k-1)}{L^2-k^2}\right].
$$
To justify the simultaneous truncations, first approximate $e^{-su}$
in the exact Laplace integral at $v$ by its real polynomial.
The integrated absolute tail gives the first term. In that polynomial
integral, approximate $e^{-it(\cosh u-1)}$. The absolute polynomial is
bounded by $e^{2.01u}$, leaving decay $e^{-Lu}$. The first neglected
moment gives the second term. Since both sums are finite, the resulting
coefficients equal the rational Taylor coefficients used in the code.

For polynomial $V$ that includes the phase and division by $\pi$, evaluate
$\lvert U(s)+e^{-i\pi x/2}\sin(\pi x)V(s)\rvert-br^2$.
The code adds both bounds to the result and requires the actual ball
radius to be less than one eighth of the requested tolerance. Near
a tie, a unique frequency may remain unresolved.

### 4. A posteriori global certificate

Let $Z(s)=te^{-i\pi x/2}F(t,x)$. On this band $|Z''|<8$.

* On the Bessel ray differentiated twice, the absolute contribution is
  bounded by
  $|\lambda|^3\int_0^\infty z^2e^{z/\sqrt3-0.22z^3}dz/\pi<3$.
  Use $e^{z/\sqrt3-0.1z^3}<2$ and $|\delta|<1$.
  Cut this derivative contour at $z=r$. The horizontal contribution is
  below $12t e^{-0.17t}$. The vertical is at most
  $t\int_{1/\sqrt3}^\infty(\pi^2+u^2)e^{-xu}du/\pi$.
  Their sum is below one for $r\ge16$, $x\ge0.99t$.
* For $D(x)=e^{-i\pi x/2}\sin(\pi x)/\pi$, the two harmonics give
  $|D|\le1/\pi$, $|D'|\le1$, $|D''|\le5\pi/4$.
  Differentiating $H_x$ gives $|H_x^{(j)}|\le j!/x^{j+1}$.
  Therefore $t|(D H_x)''|\le(t/x)(5\pi/4+2/x+2/(\pi x^2))<4$.

The maximum modulus over a segment of length $l$ cannot exceed the
larger endpoint modulus plus $l^2$, by interpolation of the complex function.
Keep a lower witness and subdivide until every final interval is within
the requested score tolerance. The grid calculation enumerates only the
bins in the band, allowing for uncertain inclusion of endpoint bins.
Output $x$ is a near-optimal witness. Its displayed numerical uncertainty
describes evaluation of the witness itself. The algorithm gives no claim
that every maximizing frequency is close to this particular witness.
Internal score width is checked before ball-to-decimal formatting.

### 5. Separate integration route

[rivals.py](rivals.py) and [recheck.py](recheck.py) also use a ray of
slope $1/2$, direct evaluations of sine, and 112 Gauss nodes on $[0,8]$.
For $|\delta|\le2.001$, real log modulus is bounded by
$1.0005z-0.2z^3$, using $\sinh(u/2)/(u/2)\le1+u^2/20$.
At eight the horizontal and vertical tails cost less than $2e^{-94}$
before multiplication by $t$. For $|\delta|\le1$ use $2e^{-98}$.
On the ellipse of parameter two, $|\Re z|\le9$, $|\Im z|\le3$,
$|z|\le9$ and $-\Re z^3\le54$ (the real part of $z$ is at least $-1$).
Write $z=X+iY$, with $(X-4)^2/25+Y^2/9\le1$.
For $X\le7$, $|\Im z^3|=|Y||3X^2-Y^2|\le441$.
For larger $X$ use $|Y|\le12/5$, so $|\Im z^3|\le583.2$ throughout.
For $W=9|1+i/2|$ the real exponent is bounded by
$$
 11\cdot54/48+583.2/24+|\delta|W+
 W^5/(120\cdot256(1-W^2/(42\cdot256))).
$$
This is below 58 on the search band and 61 for the record check.
Use the Gauss error from the constants note. The wider-band calculation
therefore costs at most
$64|1+i/2|e^{61}2^{-224}/(16\pi)+2e^{-94}<10^{-39}$
in $J$ before scaling. [Two arithmetic checks](bounds.py) also verify
the larger tilt used for the exterior Cauchy circle.

For the single endpoint, use $y=xu$ and integrate on $[0,100]$ with
80 Gauss nodes. On its parameter-two ellipse
$\Re y\ge-12.5$, $|y|\le112.5$, so the exponent after extracting
$e^{-it}$ has real part at most
$12.5+t(112.5/x)^2\cosh(112.5/x)/2<16$.
The unscaled integral error is bounded by
$(800e^{16}2^{-160}+e^{-100})/x$. The separate search uses three-way
splits with a larger interpolation allowance. The high-precision
comparisons include the smallest and largest supported times, rational
perturbations, selected almost-tied extrema and the band edges.
