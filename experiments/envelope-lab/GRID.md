# Where to put the frequency bins

[Phase model](PHASE.md) · [Asymptotic calculator](grid.py) · [Checks](results/grid.txt) · [Finite-time tool](offset.py) · [Stress tests](results/offset.txt)

### Proposed minimax rule

Let $q\ge2$ be an integer, $h=1/q$, and sample the **nonnegative**
frequency axis at $(j+\tau)h$, $j\in\mathbb Z$, retaining only
nonnegative frequencies. Use the integral $F$ of [the constants note](CONSTANTS.md),
or the midpoint transform in its nonnegative fundamental band with
sample count divided by $t$ tending to $\kappa>2$. Denote the continuous
maximum amplitude by $M$ and the sampled maximum by $M_{q,\tau}$.
As in [the phase note](PHASE.md), $a=-db$ and $g=1$ for the integral,
$g=(\pi/\kappa)/\sin(\pi/\kappa)$ for the midpoint transform.
We investigate the same-time difference
$$
 L(q,\tau)=\limsup_{t\to\infty}t\left(M(t)-M_{q,\tau}(t)\right).
$$
Take this limit at fixed $q,\tau$. Sampling both signs with a general
offset can give the union of two reflected grids. The rule below concerns
one side. Zero and half-bin offsets are reflection invariant.

**The smallest $L$ is achieved exactly when the grid contains the half
integers.** Use $\tau=0$ for even $q$ and $\tau=1/2$ for odd $q$, modulo one.
The largest $L$ occurs with the opposite choice. At $q=3$, $g=1$
the change from $0.06719745553804$ to $0.06471834352852$ reduces this
worst-case coefficient by about 3.69%. The factor $q$ stays fixed.
For the actual integral the half-bin shift helps at 4096 and hurts at 4097.
[The tests](offset_check.py) evaluate the comparison on two contours.

With $\beta=\pi h/4$, let
$$
 \Delta=2\pi h\,\operatorname{dist}((q-1)/2-\tau,\mathbb Z)\in[0,4\beta],
 \quad E_\lambda(p)=e^{i\lambda p}-\cos\lambda-ip\sin\lambda .
$$
The following single-variable formula covers every offset:
$$
 L(q,\tau)=\max_{0\le p\le0.45}
 \left\{\frac{ah^2}{4}(1-p^2)+
 \frac{g}{2\pi}\left|\overline{E_{3\beta}(p)}+e^{-i\Delta}E_\beta(p)\right|\right\}.
 \tag{6}
$$
This objective is strictly concave on the displayed interval. Its optimizer
is zero at $\Delta=0$ and interior otherwise. The coordinate $p$ is the
fraction of a half-cell measured from the selected cell's center toward
a half integer. The conclusion at zero mismatch gives (4) of the phase
note, including the unshifted odd case. The unshifted $q=1$ follows
separately from that note.

### Select the cell using the two harmonics

Equation (3) and the localization proof in the phase note work unchanged
for a fixed shifted grid. The nearest point is within $h/2$ and translation
by four preserves membership. In the limit choose the parabola center
$v$ modulo four and the global phase independently. Put $\omega=\pi/2$.
Around $x=1/2+X$, the complex oscillation is
$$
 D(x)=\frac{e^{-i\pi/4}}{2\pi}
 \left(e^{-3i\omega X}+e^{i\omega X}\right).
$$
Take the difference between a value and linear interpolation of its two
neighboring bins. This bounds the excess over the best bin. At
$x=x_0+ph/2$ with cell center $x_0$, the quadratic loss is
$ah^2(1-p^2)/4$ regardless of $v$. Removing a common phase, the harmonic
chord error is the sum in (6) with $-\Delta$ replaced by
$2\pi(x_0-1/2)$, prior to maximizing over the global phase.

For $0\le p<1$, $0<\lambda\le3\pi/8$, the argument $\gamma_\lambda$ of
$E_\lambda$ belongs to $[0,\lambda]$. Its imaginary part is nonnegative
by concavity of sine. The sector bound follows from the interpolation
remainder
$$
 E_\lambda(p)=\frac{\lambda^2}{2}(1-p^2)
 \mathbb E\exp(i\lambda(-U+pV+W)),
$$
where $(U,V,W)$ is uniform on the triangle of nonnegative weights
summing to one. This is the second divided difference at $-1,p,1$
times $p^2-1$, by the
[Genocchi–Hermite formula](https://arxiv.org/abs/math/0502036).
The triangle moments are $\mathbb EV=1/3$, $\mathbb EV^2=1/6$.

The possible relative angles from the cell centers have spacing
$8\beta$ modulo $2\pi$. Their nearest distance to zero is $\Delta$.
The two signs of $p$ conjugate the two errors. For
$A=\gamma_{3\beta}+\gamma_\beta\in[0,4\beta]$ the least attainable
angle distance between the summands is $|A-\Delta|$. Indeed the next
center is at distance $8\beta-\Delta$ and $8\beta-\Delta-A\ge|A-\Delta|$.
This proves the upper bound in (6) initially over $[0,1]$. Reflect about
$1/2$ when the nearest center is on the other side. Reflection conjugates
$D$ up to a constant phase and sends the offset to its negative in the
limiting local model.

### Prove strict curvature and optimize the offset

Write $Z=\overline{E_{3\beta}}+e^{-i\Delta}E_\beta$ and
$T=Z/(5\beta^2(1-p^2))$. Then $|T|\le1$. At zero,
$\Re T(0)\ge0.9\operatorname{sinc}^2(3\beta/2)>0.800$,
with $\operatorname{sinc} z=\sin z/z$. The low harmonic has nonnegative
real part there. For $p\ge0.45$, $1-p^2\le0.7975$. Thus zero already
beats all such points, even before exploiting the quadratic penalty.

Throughout the retained interval the real part of the rotated low term
is still nonnegative. Integration of $\lambda\sin(\lambda s)$ from
$p$ to 1 gives
$\Re E_\lambda\ge\lambda^2(1-p^2)\operatorname{sinc}(\lambda)/2$.
Consequently $|T|>0.705$. By the triangle formula and its first two moments,
$|T'|\le(9\cdot3\beta+\beta)/30<0.367$ and
$|T''|\le(9(3\beta)^2+\beta^2)/60<0.211$.
Twice differentiating $(1-p^2)|T|$ now gives the upper bound
$$
 -2(0.705)+4(0.45)(0.367)+0.211+0.367^2/0.705<0.
$$
This makes the second derivative of the full objective strictly below
$-ah^2/2$. At zero the derivative of the chord modulus has the sign of
$\sin\Delta$, since each $\lambda-\sin\lambda>0$.
This proves the uniqueness and root characterization used in [grid.py](grid.py).

The alternating sine series gives
$\Im E_\lambda\le p(1-p^2)\lambda^3/6$. The terms decrease since
$(1-p^{2j+2})/(1-p^{2j})\le(j+1)/j$ for $j\ge1$.
Thus $\gamma_\lambda\le p\lambda/(3\operatorname{sinc}\lambda)$
and $A<2\beta$ on the retained interval.
For fixed $p$ there, the chord modulus is smallest at $\Delta=4\beta$,
strictly so compared with any smaller $\Delta$, because $4\beta-A>A$.
Use the maximizing $p$ for $4\beta$ as a trial at every other offset.
For the largest possible value, the chord bound (4) requires $p=0$
and phase alignment, hence $\Delta=0$. These arguments concern the upper
bound until the attainability step below.

### Exclude a better bin anywhere else

Choose the nearest cell to the left of a half integer in the reflected
coordinates. Set $\phi=-\arg Z$ at the maximizing point and
$\alpha=a/g>0.347$. After optimizing the common phase, the oscillatory
profile divided by $g$ at displacement $y$ from this cell center is
$$
 f(y)=\frac{\cos(\phi-3\omega y)+\cos(\phi-\Delta+\omega y)}{2\pi}.
$$
Write $C+Ky$ for its chord through $\pm h/2$.
Choosing $v=x_0-K/(2\alpha)$ ties the full penalized profile at these
two bins. For equality in (6) it remains to show
$$
 C+Ky+\alpha(y^2-h^2/4)> f(y) \tag{7}
$$
at every other grid point. This is necessary because an interpolating
chord alone provides only an upper bound.

Here $-0.60\beta\le\phi\le1.15\beta$ and $|\phi-\Delta|\le4\beta$.
Indeed $\phi$ lies between $\gamma_{3\beta}$ and $\Delta-\gamma_\beta$.
The low to high modulus ratio is at most $1/(9\operatorname{sinc}(3\beta))$
by the triangle and real-part bounds. If the second angle is larger,
the increase over $\gamma_{3\beta}$ is at most that ratio times $4\beta$
since the angular difference is at most $\pi/2$. Combine with
$\gamma_{3\beta}\le0.45\beta/\operatorname{sinc}(3\beta)$.

For $q\ge8$, direct substitution gives
$$
 C=\frac{\cos\phi\cos(3\beta)+\cos(\phi-\Delta)\cos\beta}{2\pi}>0.295,
\qquad
 |K|\le(3|\phi|+|\phi-\Delta|)/4<0.185 .
$$
On $|y|\le0.30$ the high cosine is positive and $f''\le\pi/8<2\alpha$.
Strict concavity of $f-\alpha y^2$ then gives (7) outside the chord.
For $0.30\le|y|\le0.75$ the absolute high angle lies between 1.29 and
$2\pi-1.29$, so $f<0.21$. Completing the square bounds the left side
of (7) below by $0.295-0.347/256-0.185^2/(4\cdot0.347)>0.26$,
using $y^2>h^2/4$. For $|y|\ge0.75$ the lower quadratic with
$0.347$ and slope penalty $0.185$ increases in $|y|$ and already
exceeds $1/\pi$ at 0.75.

For $2\le q\le7$, $C\ge0$ and $|K|\le1$ by the formulas and the derivative
bound. This settles $|y|\ge4$ with the lower bound
$0.347(y^2-1/16)-|y|$. For each remaining $y=kh/2$, odd $k$ with
$1<|k|<8q$, [grid_check.py](grid_check.py) covers the entire rectangle
$(\phi/\beta,\Delta/\beta)\in[-0.60,1.15]\times[0,4]$ twice.
One calculation uses the direct chord, the other groups by the two
angle addition formulas and changes the partition. All signs are strict.
The smallest logged lower margin exceeds 0.035. This proves (7).
The constructed center and phase are approachable by the phase argument
in [PHASE.md](PHASE.md), yielding equality. The same proof covers the
whole family of sampling gains, using only the lower bound on $\alpha$.

### Size of the parity effect

Let $U_q$ denote the upper bound (4) and $L_{\min}$ the optimal loss.
As $q\to\infty$ after the large-time limit,
$$
 q^2 L_{\min}\longrightarrow a/4+5\pi g/32,\qquad
 U_q-L_{\min}=\frac{9\pi^3g}{1280q^4}+O(q^{-6}).
$$
At $p=0$, put $u=1-\cos(3\beta)$ and $w=1-\cos\beta$.
The difference of chord moduli for the two offsets equals
$2uw(1-\cos(4\beta))/(u+w+|u+we^{-4i\beta}|)$.
This gives $(18/5)\beta^4+O(\beta^6)$. Moving to the maximizing
$p$ changes the value by $O(\beta^6)$, since the derivative at zero
is $O(\beta^4)$ and the strict curvature is at least $ah^2/2$ in magnitude.
The latter estimate follows by maximizing a quadratic upper bound.
[The numerical checks](results/grid.txt) include $q=10^7$ and $10^{18}$.
At those factors the result is a calculation of the limiting model,
with no implied finite-time accuracy or sample-rate requirement.

### Arithmetic and challenges

The root computation uses derivatives and bisection. When a derivative
ball includes zero, strict curvature bounds root distance. A second
method subtracts the chord term by term in a degree-85 power series and
compares values at trisection points. In $q^2Z$ the sum of omitted terms
is at most $8(3\pi/4)^2(3\beta)^{84}/86!<10^{-105}$ by geometric
majorization. Strong concavity resolves overlapping comparisons by
discarding both outer thirds if the value difference is smaller than
$a(v-u)^2/4$ at the two interior points $u,v$ in the scaled model.
The two methods agree on 30 unshifted even-grid trials and 100 offset
trials. The scale $a$ is shared. Two earlier all-cell maximizers also
recover the unshifted result at 16 grid sizes.
[Additional finite witnesses](results/offset.txt) target tied bins on purpose.
They check the transfer back to the original integral for selected cases.
