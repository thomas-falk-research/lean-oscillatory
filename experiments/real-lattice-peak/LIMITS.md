# The two worst-case envelopes at long times

[Front expansion](FRONT.md) · [Calculations](limits.py) · [High-time witnesses](results/limits.log) · [Planning tool](envelope.py)

Let $M_S(t)=\sup_{x\in S}|F(t,x)|$ for either all real frequencies or all
integers. Use the profiles $A,B,D$ of [equation (2)](FRONT.md). Put
$$
r=t^{1/3},\quad d=\operatorname{argmax}_{[-2,2]}|A|,\quad
b=A(d),\quad c=B(d)=-2db/15,\quad v=t+dr .
$$
Here $d\simeq-0.8086165175$, $b\simeq0.6748850964$ and $c\simeq0.0727630982$.
The leading constant is classical. Our target is the effect of optimizing
over the frequency **after** including the next term.

For $t\to\infty$ through real values, the proposed second-order laws are
$$
t(M_{\mathbb Z}(t)-b/r)=c+db\,\mathrm{dist}(v,\mathbb Z)^2+O(r^{-1}),
$$
$$
t(M_{\mathbb R}(t)-b/r)=c+
\max_{|s|\le2}\left(db\,s^2+
\frac{\sin(\pi(v+s))\cos(t+\pi(v+s)/2)}{\pi}\right)+O(r^{-1}).
$$
In particular the integer liminf and limsup of the scaled difference are
$c+db/4\simeq-0.06366771091$ and $c\simeq0.07276309818$.
The real limsup is $c+1/\pi\simeq0.39107298437$. Thus the two **upper
limits** differ by exactly $1/\pi$. This does not assert a constant gap
between the two envelopes at each time.

### Locate and optimize

The Airy ray at zero has positive real part, and its derivative has negative
real part by the sign of $\Re(i\lambda^2)$. At positive detuning the ray
gives decay to zero by dominated convergence. Thus $A$ is strictly positive
and decreasing on $[0,\infty)$ by $A''=2\delta A$. A zero or a nonnegative
derivative while positive would contradict decay or uniqueness of the ODE.

Write $H(s)=A(-s)$ on $[0,1]$. It starts positive with positive slope
and satisfies $H''=-2sH$. Up to a first zero it is bounded above by its
tangent at zero. Integrating the differential equation twice then gives
$H(s)\ge H(0)(1-s^3/3)+H'(0)(s-s^4/6)>0$. Hence $H$ is strictly concave
there. The two opposite derivative signs checked in [limits.py](limits.py)
bracket the unique maximum $d$ on $[-1,0]$. For $\delta<0$,
$$
\frac{d}{d\delta}\left(A^2-\frac{(A')^2}{2\delta}\right)
=\frac{(A')^2}{2\delta^2}.
$$
The energy is strictly increasing on every nontrivial interval. At $d$
it equals $b^2$, so all earlier absolute values are smaller. Finally
$A''(d)=2db<0$.

For $\nu\ge t+2r$ the three monotone pieces in the peak proof give
$r|F|\le3/(2\pi)$. For $\nu\le t-2r$, Nicholson and the Gaussian endpoint
bound give
$$
r|F|\le\sqrt{2/\pi}\,(4-4/r^2)^{-1/4}+(2\pi r)^{-1/2}.
$$
Both upper limits are strictly below $b$. Inside the front, (2) is uniform.
Choosing $v$ or the nearest integer to $v$ gives $r|F|\ge b-O(r^{-2})$.
A maximizing detuning must therefore tend to $d$, and by the strictly
negative second derivative must differ from $d$ by $O(1/r)$.
Maxima exist by continuity and decay at infinity. Work with $\nu\ge0$
using reflection.

Set $\nu=v+s$. For bounded $s$, Taylor expand the real profile near its
positive maximum. Taking the modulus retains the real part of the small
complex perturbation at first order. Uniformly on bounded $s$,
$$
t(|F(t,v+s)|-b/r)=c+db s^2+\Re D(t,v+s)+O(r^{-1}).
$$
For integers the endpoint vanishes, and maximizing the quadratic amounts
to taking the nearest integer. For real frequencies its oscillatory part
has period four in $s$. Shifting to $[-2,2]$ preserves that part and can
only improve the quadratic. This proves the envelope laws. Since $v$ is
eventually increasing to infinity, both extreme distances occur at
arbitrarily large times. For real frequencies the upper bound follows from
$db<0$ and $|D|\le1/\pi$. Take $s=0$ and use the disk result in the front
note to approach the positive real endpoint. This proves sharpness.

### A finite-time bound that needs no phase search

For every $t\ge64$,
$$
M_{\mathbb R}(t)\le b\,t^{-1/3}+0.59/t
<0.675\,t^{-1/3}+0.59/t .
$$
Let $q=t^{-2/3}\le1/16$, $p=\nu/t$. Use the Bessel and endpoint inequalities
in [the peak argument](PROOF.md). The order bound here uses Landau's exact
constant. It equals the $b$ above. To see the identification without
assuming a tabulated Airy value, Landau proves that $N^{1/3}\sup_t|J_N(t)|$
increases to that constant. For integer $N$, evaluating at $N=t+dt^{1/3}$
gives a lower limit at least $b$. For any fixed $\epsilon>0$, orders
$N$ with $t<(1-\epsilon)N$ or $t>(1+\epsilon)N$ have scaled magnitude
tending uniformly to zero by the monotone derivative or Nicholson bounds.
Thus maximizing times have $t/N\to1$, and the integer envelope above
gives the reverse inequality. The envelope proof itself used no order bound.

- If $p\le2/3$, the scaled bound on $r|F|$ is at most
  $(2(9/5)^{1/4}+1)/(2\sqrt{2\pi})<b$.
- If $2/3\le p\le1-q$, use
  $\sqrt{2/\pi}(2-q)^{-1/4}+3q/(2\pi)$.
  At zero it is below $b$, and its derivative is below 0.59 up to $1/16$.
- If $p\ge1-q$, use $b(1-q)^{-1/3}+q/(\pi(1-q))$.
  The first term exceeds $b$ by at most
  $(b/3)(16/15)^{4/3}q$. The second is bounded by $16q/(15\pi)$.
  The sum of coefficients is below 0.59.

[The script](limits.py) checks the strict comparisons by real balls and
constructs rational witnesses. For the fractional example it searches
4,096 half orders for constructive phase alignment. This is a deliberately
selected witness. The proof of sharpness uses the rotation argument.
The coefficient 0.59 is sufficient. The asymptotic result rules out every
coefficient below $c+1/\pi$ with leading constant exactly $b$. It leaves
the optimal finite-time coefficient open.
