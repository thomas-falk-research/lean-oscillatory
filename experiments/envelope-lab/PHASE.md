# Exact extreme phases and the loss from a frequency grid

[Constants and integral definitions](CONSTANTS.md) · [Finite records](RECORDS.md) · [Numerical audit](AUDIT.md)

### Formulation

Consider $M(t)=\sup_{x\in\mathbb R}|F(t,x)|$ and
$M_q(t)=\sup_{x\in q^{-1}\mathbb Z}|F(t,x)|$ with $q$ a positive integer.
Put $r=t^{1/3}$, $v=t+dr$, $a=-db$ and $c=2a/15$. Define the scaled
residual $R(t)=t(M(t)-b/r)$, with the analogous $R_q$ on the grid.
The real and integer cases have the same leading coefficient. Optimizing
the correction gives different upper **and lower** limits.

| Limit | All real frequencies | Integer frequencies |
|---|---:|---:|
| Lower | −0.0599353943003240 | −0.0636677109092479 |
| Upper | 0.3910729843657883 | 0.0727630981819976 |

The lower-limit gap is about 0.003732316609. The upper-limit gap is
$1/\pi$. Neither is the maximum instantaneous loss. The latter is
$\limsup t(M-M_1)=1/\pi+a/4=0.454740695275036\ldots$.
All the limits are taken through real time. The same results hold through
integer time by the phase argument below.

### Reduce the maximization to two phases

Let $\omega=\pi/2$ and $D(x)=e^{-i\omega x}\sin(\pi x)/\pi$.
For the continuous integral set $g=1$. The argument also covers
the midpoint record with $M_{\rm samples}/t\to\kappa>2$ and
$g=(\pi/\kappa)/\sin(\pi/\kappa)$, as shown in [RECORDS.md](RECORDS.md).
Write $x=v+s$ near the positive front. For bounded $s$,
$$
 t(|F(t,v+s)|-b/r)=c-a s^2+g\Re(e^{-it}D(v+s))+o(1). \tag{3}
$$
In the unsampled case the error is $O(1/r)$ on compact $s$ sets.
Indeed (2) in the constants note gives the quadratic by $A'(d)=0$,
$A''(d)=2db$, $B(d)=c$. The first Laplace moment gives
$tH_\nu=e^{-it}(t/\nu+O(1/t))$ uniformly here. Removing the phase
$e^{i\omega x}$, the leading term $br^2$ is positive. Taking absolute
value therefore contributes the real part of the bounded perturbation,
with error $O(r^{-2})$.

The maximum occurs with bounded $s$. The exterior estimates separate the
front from its complement uniformly in the scaled leading term. On the
front $r|F|=|A(\delta)|+O(r^{-2})$. The same holds for the record under
the stated strict sampling margin. The nearest grid point to $v$ gives
$b-O(r^{-2})$. Uniqueness and strict quadratic decay of $|A|$ near $d$
force $|\delta-d|=O(1/r)$. This justifies taking maxima in (3).
A shift of $s$ by four preserves the oscillatory part and preserves grid
membership. The limiting search can use $|s|\le2$.

The pair $(v\bmod4,t\bmod2\pi)$ is equidistributed on its torus.
For a nonconstant character indexed by $(j,k)\in\mathbb Z^2$, its phase
is $(j\pi/2+k)t+j\pi d\,t^{1/3}/2$. On real time the linear coefficient
is nonzero, and integrating by parts on a sufficiently late tail gives
a bounded integral. For integer times, if the linear coefficient is
nonzero modulo $2\pi$, partial summation against the geometric progression
gives $O(1+T^{1/3})$ up to $T$. Otherwise $k=0$ and $j$ is a nonzero
multiple of four. Comparing the sum with the integral costs $O(T^{1/3})$
by the integral of the absolute derivative. Substitution $y=t^{1/3}$
gives an integral $O(T^{2/3})$. Divide by $T$ and use the Fourier
criterion for uniform distribution. Thus every pair of phases can be
approached arbitrarily late. For the grid, a maximum of finitely many
continuous functions in a local chart is continuous, since the
parabolic penalty excludes remote points. These facts also give limiting
distributions as the pushforwards of uniform phase measure.

For integer frequencies $D=0$, so $R_1=c-a\,\mathrm{dist}(v,\mathbb Z)^2+o(1)$.
For real frequencies the upper limit follows immediately by aligning both
harmonics at $s=0$. The harmonic phases really are free, because
$$
 \Re(e^{-it}D(x))=\frac{\sin(3\omega x+t)+\sin(\omega x-t)}{2\pi}
$$
and the phase map from the torus has integer matrix with rows $(3,1)$
and $(1,-1)$, of nonzero determinant.

### A minimax identity

For $\alpha=a/g$ define
$$
 m(\alpha)=\max_z\left[-\alpha z^2-
 \frac{\cos(3\omega z)+\cos(\omega z)}{2\pi}\right].
$$
Then the **lower limit is $c+g\,m(\alpha)$**. Equivalently, of all
relative phase choices for these two harmonics against a quadratic
penalty, placing both minima at the center minimizes the maximum.
This holds for the full range $1\le g\le\pi/2$.

First, the maximum defining $m$ occurs at $\pm z_*$ where
$0.545<z_*<0.605$ and
$$
 2\alpha z_*=\big(3\sin(3\omega z_*)+\sin(\omega z_*)\big)/4.
$$
On $(0,2/3)$ the second derivative of the objective strictly decreases
from a positive value. The first derivative crosses zero once after zero,
as the two bracket signs show. Through $[2/3,1]$ the first derivative
is at most $-4\alpha/3+1/4<0$. On $[1,1.3]$ the product
$\cos(\pi z)\cos(\omega z)$ is nonnegative, and beyond 1.3 the bound
$1/\pi-\alpha z^2$ suffices by comparison with the value at $1/2$.
[The range checks](second_tail.py) use $0.347<\alpha<0.546$.
For $g=1$, $z_*=0.5452137829767203197\ldots$.

For arbitrary phases choose $u$ so the high harmonic has a minimum at
$u$ and $|u|\le2/3$. The profile divided by $g$ after removing $c$ is
$$
 -\alpha s^2-\frac{\cos(3\omega(s-u))+\cos(\omega(s-u)+\theta)}{2\pi}.
$$
If $|u|\ge z_*$, testing $s=0$ gives at least
$(-\cos(3\omega z_*)-1)/(2\pi)>m$.
Otherwise test just $s=u\pm z_*$. Write $f_\pm$ for the harmonic terms
there. On $[-z_*,z_*]$, one of the resulting parabolas in $u$ decreases
and the other increases. Their larger value is at least their value
at intersection
$$
 -\alpha z_*^2+\frac{f_++f_-}{2}
 -\frac{(f_+-f_-)^2}{16\alpha z_*^2}.
$$
The intersection lies in the interval since $|f_+-f_-|\le1/\pi<
4\alpha z_*^2$. Subtracting $m$ leaves
$$
 \frac{\cos(\omega z_*)}{2\pi}(1-\cos\theta)
 -\frac{\sin^2(\omega z_*)\sin^2\theta}{16\pi^2\alpha z_*^2}\ge0 .
$$
Use $\sin^2\theta\le2(1-\cos\theta)$ and
$4\pi\alpha z_*^2\cos(\omega z_*)>\sin^2(\omega z_*)$.
The aligned minima attain equality.

[A different check](phase.py) for $g=1$ centers $x$ on a half integer.
The oscillation is then $-\cos(\pi z)\cos(\theta+\omega z)/\pi$ and
the penalty is $-a(z-u)^2$ with $|u|\le1/2$. For $|u|\ge0.1$ a nearest
integer suffices, and for $|\theta|\ge\pi/2$ in $[-\pi,\pi]$ with smaller
$u$ use $z=0$. In the remaining region test $z=\pm z_*-\theta/5$.
The two parabolas again give the intersection bound. The code checks
its even function of $\theta$ by positive second derivative near zero
and interval subdivision elsewhere. A separate mesh bounds the aligned
upper extremum within $10^{-32}$.

### Sharp loss for a frequency grid

Put $h=1/q$. For every $q$,
$$
 \limsup_{t\to\infty}t(M-M_q)\le
 \frac{ah^2}{4}+
 \frac{g}{2\pi}\left(2-\cos\frac{3\pi h}{4}-\cos\frac{\pi h}{4}\right).
 \tag{4}
$$
For **odd $q$** this is exact. Here $M,M_q$ refer to the unwindowed
integral, or to the sampled response in the strict-margin limit above.

Proof. Compare the profile at any point with the linear interpolation of
its neighboring grid values. The quadratic deficit is at most $ah^2/4$.
For a complex harmonic on $[-\beta,\beta]$, the greatest distance from
the linearly interpolated chord is $1-\cos\beta$ for $0\le\beta\le\pi$.
Indeed its squared distance at relative coordinate $p\in[0,1]$ is
$(\cos(p\beta)-\cos\beta)^2+(\sin(p\beta)-p\sin\beta)^2$.
Half its derivative is
$$
 -(\sin\beta-\beta\cos\beta)\sin(p\beta)
 +p\sin\beta(\sin\beta-\beta\cos(p\beta))\le0
$$
by concavity of sine and monotonicity of cosine. Apply this to both
harmonics. For odd $q$, put $v=1/2$ modulo four and align both maxima.
The continuum peak lies halfway between bins. For $q=1$ use the
integer formula. For $q\ge2$ the aligned profile decreases on $[0,2/3]$
and the upper bound farther out is below the nearer endpoint at $h/2$,
as checked over the family in [second_tail.py](second_tail.py).
For even $q$ equality would require a half integer at a grid midpoint,
which is impossible. Compactness makes the inequality strict.

For even factors, [sampling.py](sampling.py) gives sharper numerical
intervals at $g=1$. In a cell $[l,l+h]$ put $y=l+uh$ and
$W=D(y)-(1-u)D(l)-uD(l+h)$. Maximize
$a h^2u(1-u)+|W|$ for $0\le u\le1$ and $l=jh$, $0\le j<q$.
Integer translation rotates $D$ by a common phase. The interpolation
bound in $u$ uses $(2a+5\pi/4)h^2<6h^2$ since $|D''|\le5\pi/4$.
It applies to the complex function before taking magnitudes, even at
a zero. The output upper bound follows from pruning by this bound.
For a lower witness align $e^{-it}=\overline W/|W|$, write
$f(x)=\Re(e^{-it}D(x))$, and choose
$v=l+h/2+(f(l)-f(l+h))/(2ah)$. This ties the two sampled endpoints.
Check all other grid points within $[-4,5]$, using $-2<v<3$ and the
quadratic bound outside. These phases are approachable by equidistribution.
The computed chord loss is thus achievable to the requested tolerance.
[Binary and ternary searches](results/sampling.txt) use different forms
of $D$ and check each other. [Selected late-time witnesses](results/recheck.txt)
also test the exact integral at the worst phases. The example times were
chosen to stress the bound, so they give no frequency-of-occurrence estimate.
