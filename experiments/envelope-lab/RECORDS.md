# Finite records, reflected fronts and parity

[Implementation](record.py) · [Two direct sums and an integral check](recheck.py) · [Computed curves](results/midpoint.csv)

### Exact convention

Sample one centered period on the midpoint grid $k_j=-\pi+2\pi(j+1/2)/M$.
The normalized complex response is
$$
 F_M(t,x)=\frac{1}{M}\sum_{j=0}^{M-1}\exp(i(t\cos k_j+xk_j)).
$$
The phase excursion $t$ is dimensionless. Count $M$ is the number of
actual time samples. The factor $q$ in [the grid note](PHASE.md) controls
which **frequencies** are evaluated from a record. Padding a transform
can change the latter without changing the former.

Reflection in $x$ preserves $F_M$ and translation by $M$ multiplies it by
$(-1)^{M+1}$. In particular $F_M(t,M/2)=0$ for every even $M$.
This also follows by pairing opposite samples. The midpoint convention is
essential. A grid beginning at $-\pi$ changes the phase of each image.
At integer frequency the formula describes a discrete Fourier multiplier
of a periodic chain, with an antiperiodic twist for even $M$ on this grid.
A noninteger $x$ here is a spectral probe, not a physical lattice site.

![Response near half the sample count](results/midpoint.svg)

The two horizontal origins differ by half a cycle. The figure compares
each record at its own $M/2$ and nearby frequencies. For a common physical
frequency specify the same $x$ to both calls. [The data](results/midpoint.csv)
give individual evaluations. Lines between them are guides.

### Separate the entire alias sum

For $0<x<M$ and $t>0$ the exact identity is
$$
 F_M=\sum_{m\in\mathbb Z}(-1)^{m(M+1)}
 e^{i\pi|x+mM|/2}J_{|x+mM|}(t)
 +\frac{\sin\pi x}{\pi}\int_0^\infty e^{-it\cosh s}
 \frac{e^{-xs}+e^{-(M-x)s}}{1+e^{-Ms}}\,ds . \tag{5}
$$
In the symmetric Fourier series of $e^{i(t\cos k+xk)}$ on the centered
interval, all the sample points lie strictly inside, where the series
converges. Averaging the finite symmetric partial sums leaves only modes
divisible by $M$. The corresponding amplitudes are the images $F(t,x+mM)$
with the displayed signs. Apply (1) of [CONSTANTS.md](CONSTANTS.md).
For the endpoint term the sine and shift signs combine to
$(-1)^m\operatorname{sgn}(x+mM)\sin\pi x$. The two half-series are
alternating geometric sums. Each partial sum is dominated by its first
decaying exponential in absolute value, justifying the integral limit.
For integer $x$ the endpoint is zero. At $x=0$ take the central image
directly. The Bessel image series converges absolutely by the following
bound from shifting Schläfli's path to height $u>0$:
$$
 |J_\nu(t)|\le e^{t\sinh u-\nu u}+e^{-\nu u}/(\pi\nu).
$$
Indeed the initial vertical piece is imaginary. The other vertical tail
has integral at most $e^{-\nu u}/\nu$.

### Fast evaluation without summing the record

The CLI covers $4096\le t\le10^{18}$, $1\le M\le10^{21}$, and
$\big||x|-t\big|\le2r$ with $r=t^{1/3}$. Reflect $x$ to positive. The order
$M-x$ must be within $2r$ of $t$ or at least $5t/4$.
Keep the central Bessel image and the reflected image exactly when in the
turning region. Every omitted order is at least $5t/4$. Setting $u=1/2$
in the last bound, both geometric tails together are below $e^{-400}$
since $M\ge2(t-2r)$ and $t\ge4096$. The kept images use the
[earlier Bessel evaluator](reference/legacy.py) with its explicit contour
or Airy remainder, described in the [previous report](../real-lattice-peak/README.md).
The other integration route uses a different contour, as described in
[ALGORITHM.md](ALGORITHM.md).

Put $L=\min(x,M-x)$. For $\nu>j$,
$$
 \int_0^\infty e^{-\nu s}(\cosh s-1)^jds
 =\frac{(2j)!}{2^j\nu\prod_{k=1}^j(\nu^2-k^2)}.
$$
This follows by the beta integral with $y=e^{-s}$.
Expand $e^{-it(\cosh s-1)}$ to $J$ terms on the real axis after
removing $e^{-it}$. Define $p_j(z)=\prod_{k=-j}^j(z-k)$.
Each power contributes $(-it)^j(2j-1)!!/p_j(\nu)$ before the external
phase, with $(-1)!!=1$. The sum over all signed images can be taken
**exactly term by term**:
$$
 \sum_{m\in\mathbb Z}\frac{(-1)^m}{p_j(x+mM)}
 =\sum_{k=-j}^j\frac{(-1)^{j-k}}{(j+k)!(j-k)!}
 \frac{\pi}{M\sin(\pi(x-k)/M)} .
$$
Use simple partial fractions and the [cosecant expansion](https://dlmf.nist.gov/4.22#E5)
in symmetric summation. The first neglected real-axis Taylor term bounds
the summed errors in the integral in (5) by
$$
 \frac{3t^J(2J-1)!!}{L(L^2-J^2)^J},\qquad 1\le J<L .
$$
Indeed the image orders are bounded below by $L+nM$ on each of two
halves, and the relative sum is at most
$2\sum_{n\ge0}(1+nM/L)^{-2J-1}\le2(1+L/(2JM))\le3$.
The code requires $t$ times this bound below $10^{-14}$ before stopping.
After all arithmetic it requires complex radius below $10^{-11}/t$.
For integer $x$ skip the endpoint altogether.
The implementation evaluates at most nine partial fraction levels in the
accepted domain and fails closed if no available bound suffices.

The alternative [geometric integral](recheck.py) evaluates (5) on
$0\le Ls\le66$ with adaptive complex ball quadrature. Its omitted
Laplace tail costs at most $2e^{-66}/L$. At moderate size two direct
sums supply checks which bypass (5) entirely. The full figure uses both
image paths at every point and paired sums at the marked coordinates.

### A finite-sampling correction that persists

Suppose $M/t\to\kappa>2$ and $x=t+dr+s$ with $s$ bounded.
There is just one leading Bessel image. The other orders exceed
$(1+\epsilon)t$ for some fixed positive $\epsilon$ and are exponentially
small by choosing a sufficiently small fixed height. Keeping $J=1$
gives a remainder $O(t^{-2})$ in the unscaled amplitude. Thus the
leading endpoint correction in $t e^{-i\pi x/2}F_M$ becomes
$$
 e^{-it}D(x)\,\frac{\pi t/M}{\sin(\pi x/M)}
 =e^{-it}D(x)\left(g+o(1)\right),\qquad
 g=\frac{\pi/\kappa}{\sin(\pi/\kappa)}.
$$
For $\kappa=3$ this is about 1.20920. The example concerns the small
endpoint term. It does not imply a 20.9% change in total amplitude.
The same leading-front localization holds for the whole fundamental band
$[0,M/2]$. Subtract the central $H_x$ integrand from (5). The difference
has integral at most $1/(M-x)+1/(M+x)=O(1/t)$ uniformly by the two
geometric terms. The Bessel images outside the central one are uniformly
exponentially small. Thus the limit law in [PHASE.md](PHASE.md) applies.
The equidistribution argument concerns a full sequence of times with
$M(t)/t\to\kappa$, for example $M(t)=\lfloor\kappa t\rfloor$.
Selecting only special times can change the limits.

### When the two fronts overlap

Let $M=2t+\sigma r$ and $x=t+\delta r$ with $\delta$ and
$\sigma-\delta$ in $[-2,2]$. Uniformly in that range,
$$
 r e^{-i\pi x/2} F_M(t,x)= A(\delta)
 +(-1)^{M+1} e^{i\pi(M/2-x)} A(\sigma-\delta)+O(r^{-2}).
$$
This follows from (2) for both orders and the $O(1/t)$ integral in (5).
For $M=2(t+dr)+O(1)$ and odd $M$ the value at $x=M/2$ approaches
$2b$ in scaled magnitude. For even $M$ the center is identically zero,
and moving one bin gives the same limiting $2b$. At an odd count the
center lies halfway between integer bins. A comparison at integer bins
alone can therefore miss the reinforcement.
The observations are properties of the ideal finite Fourier sum.
A different time origin, sample jitter, a taper or an imperfect sinusoid
changes the calculation.
