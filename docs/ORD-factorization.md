<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->


# From walk coefficients to the signed order series

**Mathematical note, January 2, 2027.** This is an informal derivation
for a future formalization. It adds no Lean theorem or executable
guarantee. The [ORD proofs](proof-ORD.md) use the hypotheses in
[the specification](statements.md#ord-sum-a-bound-on-the-full-sum-over-integer-tuples).
The distinction between an enumeration key and a tail estimate matters
even for two real couplings.

## Recover the detector amplitude by regrouping

Use a finite, scalar, translation-invariant Hermitian stencil on
$\mathbb Z^d$, a point source at $y$, a detector at $x$, and $r=x-y$.
List each nonzero offset pair once, using distinct columns $z_j$ of $Z$
up to sign. Include a real diagonal $h_0$ (zero if absent). At $+z_j$
use $h_j$, at $-z_j$ use $\overline{h_j}$. All other weights vanish. The operator uses $f(x-z)$.
Take signed time $T$ equal to the supplied time in the repository
convention and its negative in the physical convention. Set $w_j=T h_j$.
The reverse scaled hop is $\overline{w_j}$ since $T$ is real.

Index **directed** hops, including the diagonal, by $s$. Write $v_s$ for
the offset and $b_s=iT h_s$ for its multiplier. For a vector of natural
multiplicities $a$ put
$$
 |a|=\sum_s a_s,\qquad V(a)=\sum_s a_s v_s,\qquad
 W(a)=\prod_s b_s^{a_s}/a_s!,\qquad
 c_l(r)=\sum_{|a|=l,\ V(a)=r} W(a).
$$
Products of zero powers are one. The sum is finite. For $l>0$ mark
one occurrence using $l=\sum_s a_s$. Dropping it gives the exact
identity $a_sW(a)=b_sW(a-e_s)$ when $a_s>0$. For fixed $s$ this is a
bijection of the admissible indices with the smaller fiber. Consequently
$$
 l c_l(r)=\sum_s b_s c_{l-1}(r-v_s),\qquad c_0(r)=\mathbf 1_{r=0}.
$$
Induction gives $c_l(r)=(iT)^l(H^l\delta_y)(x)/l!$. This proof uses no
division by a hop and includes collisions of displacements.

By FRG-T the norm of the difference between the unique infinite
solution at the detector and the sum through degree $L$ is at most
$(|T|\sum_s |h_s|)^{L+1}/(L+1)!$. This tends to zero by the ratio test.
The total absolute mass over **all** multiplicities is
$$
 \sum_a |W(a)|=\prod_s e^{|b_s|}
   =\exp\left(|T h_0|+2\sum_j |w_j|\right).
$$
Thus one may regroup by total degree, by displacement, and then by the
signed differences $n_j=a_{j,+}-a_{j,-}$, in any order. For fixed $n_j$
all pairs of counts occur once as
$(\max(n_j,0)+u,\max(-n_j,0)+u)$ for $u\ge0$. The diagonal contributes
$e^{iT h_0}$. Opposite multipliers have product $-|w_j|^2$, so, writing
$p=|n|$ and $w_*=w$ for $n\ge0$ and $\bar w$ otherwise, define
$$
 A_p(q)=\sum_{u\ge0}\frac{(-q)^u}{u!(p+u)!},\qquad
 C_n(w)=(i w_*)^p A_p(|w|^2).
$$
The resulting identity is
$$
 u(T,x)=e^{iT h_0}\sum_{n\in\mathbb Z^m:\ Zn=r}\prod_j C_{n_j}(w_j).
$$
The regrouped series is absolutely summable even without a rank
assumption. This supplies the same coefficient as Fourier extraction
by elementary discrete sums. The rank hypothesis enters when a
single integer is used to enumerate each feasible tuple.

## Two separate bounds at every rate

**Unit bound.** Specialize the identity just derived to one spatial
dimension, one column $+1$, $T=1$, source zero, detector $n$, diagonal
zero and weights $w,\bar w$. Only the single order $n$ is feasible.
FRG-N gives norm one for the lattice solution, hence $|C_n(w)|\le1$.
There is no use of the unit bound in deriving the identity. Alternatively
the absolutely summable Laurent coefficients of
$\exp(iw s+i\bar w s^{-1})$ have inverse given by $-w$, with
$C_{-n}(-w)=\overline{C_n(w)}$. Taking the constant coefficient gives
$\sum_n|C_n(w)|^2=1$. A safe absolute majorant before cancellation
in this product is $e^{4|w|}$, accounting for all four directed counts.

**Factorial bound.** Work with the real series directly. On $|q|\le R$
the absolute series is bounded termwise by $R^u/u!$, and the derivative
series starting at $u=1$ by $R^{u-1}/(u-1)!$. Thus termwise
differentiation is valid on every compact interval. Reindex the derivative
and compare coefficients to get
$$
 A'_p=-A_{p+1},\qquad A_p=(p+1)A_{p+1}-q A_{p+2}.
$$
Indeed the two terms on the right in the second identity contribute
the numerator $(p+1)+u$ over $u!(p+u+1)!$ with sign $(-1)^u$,
including at $u=0$. Differentiate
$E_p(q)=A_p(q)^2+q A_{p+1}(q)^2$ to obtain
$$
 E'_p=-2 A_p A_{p+1}+ A_{p+1}^2-2q A_{p+1}A_{p+2}
      =-(2p+1)A_{p+1}^2.
$$
For $q\ge0$ this gives $A_p(q)^2\le E_p(q)\le E_p(0)=1/(p!)^2$.
Therefore
$$
 |C_n(w)|\le\min\{1,\,|w|^{|n|}/|n|!\}.
$$
The argument includes $p=0$ and $w=0$. It imposes no assumption on
the initial ratios. Using ORD-PAIR to bound a **particular partial sum**
still requires the first-omitted ratio test.

## Which keys justify the ORD tail

When the key is the free coordinate $t=\pm e_f^\mathsf{T}$, use
$x_{\rm tail}\ge |w_f|$ with $x_{\rm tail}<N+2$. The factorial bound
on factor $f$ discharges the exterior requirement. All other factors
and the diagonal have norm at most one. The zero key for independent
columns has no exterior. These arguments do not give a factorial
bound in an arbitrary integer linear form.

For example, take $Z=(1,2)$, $t=(1,-1)$, $r=0$, $N=2$, $w_1=w_2=1/2$
and diagonal zero. The two-row matrix with rows $Z,t$ squares to $3I$,
so ORD-INDEX applies. Every solution has $n=(2l,-l)$ and key $3l$.
Only $l=0$ is retained. For $l=\pm1$ each product has phase $-i$.
The first two alternating terms give lower bounds $11/96$ and $7/16$
for the moduli of the two factors. For $|l|\ge2$ the factorial bound
gives $2^{-3|l|}/((2|l|)!\,|l|!)$ with successive ratios at most $1/720$.
The reverse triangle inequality gives the following lower bound for the modulus of the omitted sum.
$$
 2(11/96)(7/16)-\frac{1/1536}{1-1/720}
   =55003/552192 > 1/21.
$$
Yet substituting $x_{\rm tail}=1/2$ into the two-sided key tail gives
$1/21$. The missing premise is precisely the exterior factor bound.
A successful integer check alone cannot authorize that substitution.

## A conservative alternative for mixed keys

Suppose each key determines at most one feasible tuple. For a nonzero
integer key row put $B=\max_j |t_j|$, $K=\lfloor N/B\rfloor$ and
$X=\sum_{t_j\ne0}|w_j|$. Assume $X<K+2$. At key $k$ outside the
window, $M=\sum_{t_j\ne0}|n_j|$ is at least $b=\lceil |k|/B\rceil$,
which is at least $K+1$. On the active coordinates apply the factorial
bounds and take a single term of the multinomial expansion of $X^M/M!$.
Use unit bounds elsewhere. The product is bounded by $X^M/M!\le X^b/b!$
since the successive ratios from $K+1$ on are at most $X/(K+2)<1$.
Each bucket $b$ holds at most $2B$ signed keys. Thus a valid bound is
$
  \frac{2B X^{K+1}}{(K+1)!\,(1-X/(K+2))}.
$
For the counterexample it gives $4/9$. This is a separate estimate on
the product. It does not supply the individual small factor required
by ORD-SUM. Its dependence on $B$ can make it expensive. A coordinate
key remains preferable where available.

## Reproduction and scope

Run `python3 -IBS docs/replay/2027-01-02-ORD-coefficients.py.txt` from
the repository root. The script compares finite formal coefficients with
exact rational arithmetic. It checks 289 energy coefficients, 21 norm
identities, and 9,344 nonzero site and degree entries from signed walks
in dimensions one to three through degree eight. Both finite maps
discard zeros before equality testing. Changes to the derivative,
multiplicity, time sign and direction are caught. It also checks the
rational inequalities in two unsafe key choices. These finite tests
establish neither the analytic limits nor the translation from a file.
The existing Lean implementation still needs the general regrouping,
the all-rate factor bounds, and a connection between the mathematical hypotheses
and the actual input and rounding code.

## Independent challenge

The separate mathematical check ran against `7de80f9` on January 2
using CPython 3.12.14 and standard library arithmetic. UTC host records
bracket 06:04:42 to 06:08:16. The referee's own observations were 06:05:02
to 06:07:30 (148 seconds). The referee compared 12,843 Taylor entries
including zero coefficients and 325 energy coefficients. Four changes of
orientation, conjugation, diagonal or time produced mismatches. I adopted
the marked-count reduction and single-offset unit proof, accounted for
all four directed counts in the optional autocorrelation argument and
included the primitive mixed-key example above. At unit weight, even
the first three absolute contributions at zero lag in the four-index
calculation sum to 9, larger than the single-array majorant $e^2$.

## AI use

Codex assisted with the derivation, exact controls and drafting. A
separate fresh context examined the mathematical route. No claim of
priority or human review is made.
