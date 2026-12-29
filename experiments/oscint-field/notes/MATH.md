# Reconstructing the numerical argument

[Tools and examples](../README.md) · [Results and controls](RESULTS.md) · [Prior work](SOURCES.md)

These are mathematical arguments and computations for review. The solver uses floating point to find witnesses and ball arithmetic to check bounds. The measurement design uses rational arithmetic. The arguments have no Lean proof here. An archived file alone establishes nothing about the fit until the computations and assumptions have been checked.

## What three measurements can decide

Suppose two **fixed** curves give predictions $a_i,b_i$ on a finite grid of distinct increasing coordinates $t_i$. Each curve may have its own freely chosen offset and slope. At row $i$ allow each a hard error of $e_i/2+r s_i$, $e_i\ge0$, $s_i>0$, $r\ge0$. Errors may be chosen separately within these bounds. There are no distributional assumptions. Write $d_i=a_i-b_i$. The sets of possible observed vectors intersect exactly when there exist $p,m$ with

$$
 |d_i-p-m(t_i-t_0)|\le e_i+2r s_i \qquad\text{for all }i.
$$

Necessity follows by subtraction. For sufficiency absorb the chosen line in one model, then take the midpoint between the adjusted curves row by row. Combined base errors also work for the separation test with unequal known splits by choosing points in the overlapping intervals.

For $i<j<k$, take $c=(t_k-t_j,t_i-t_k,t_j-t_i)$ on these indices and zero elsewhere. Define

$$
 r_* = \max\left(0,\max_{i<j<k}
 \frac{|c^\top d|-\sum |c_l|e_l}{2\sum |c_l|s_l}\right).
$$

**Claim.** The sets are disjoint for $0\le r<r_*$ and intersect at and above $r_*$. Any maximizing triple for $r_*>0$ attains the full-grid threshold. Two points alone always admit an affine fit.

**Argument.** Each contrast annihilates both affine columns. Thus the triangle inequality gives the lower bound. On three rows the two-column affine design has rank two. Its image is precisely the null plane of $c^\top$. The image of the allowed residual box under this scalar functional is the entire interval with radius $\sum |c_l|(e_l+2rs_l)$. Hence the bound is sufficient on that triple. Each row defines a closed convex strip in the two-dimensional space $(p,m)$. At $r_*$ every triple intersects, so all strips intersect by the finite planar [Helly theorem](https://ntrs.nasa.gov/api/citations/19670003768/downloads/19670003768.pdf#page=12). This is a specialization of classical approximation and convexity arguments. It gives no priority claim. For higher polynomial drift Helly's dimension changes. The implementation uses exactly two nuisance parameters.

**Constructive verification.** [design.py](../oscint_field/design.py) starts with three rows, evaluates the restricted maximum over triples and builds a feasible affine line. For $E_i=e_i+2rs_i$ intersect the slope intervals

$$
 \frac{d_j-d_i-(E_i+E_j)}{t_j-t_i}\le m\le
 \frac{d_j-d_i+(E_i+E_j)}{t_j-t_i}.
$$

At any surviving slope the intercept intervals intersect pairwise, so a common intercept exists. Add a row violating the current line most in scaled units, repeat and stop only after checking all rows or reporting a budget failure. Successful output supplies a lower witness (the triple when positive) and upper witness (one line covering all rows). These can be checked in linear work without trusting the search or invoking Helly. The algorithm examines $\binom{k}{3}$ contrasts once each for $k$ working rows plus the line solves and grid passes. It caps $k$ at 96. This makes no subcubic worst-case claim for uncapped inputs. The 46-date example used five working rows, ten contrasts instead of enumerating all 15,180. [plans.py](../plans.py) also solves a separate inequality LP via SciPy/HiGHS. Tests check all triples on 60 additional grids with nonuniform scales and large translated axes.

For measured values $y_i$, test each curve against $y_i$ by replacing $d$ with $a-y$ or $b-y$ and halving both $e,s$. This returns the minimum per-model multiplier allowing those observations. Disjoint sets can both exclude the measurements. The threshold is about fixed candidates, with any model discrepancy included in the error. It gives no bound on parameter estimation, detection significance, or any untested curve.

## Continuous harmonic search

Write $T$ for training span, $c$ for its midpoint, $u_i=2(t_i-c)/T$, and $w_i=\sigma_i^{-2}/\sum\sigma_k^{-2}$. Normalize the nonconstant training response to $z_i=(y_i-\bar y_w)/s_y$, with $s_y^2=\sum w_i(y_i-\bar y_w)^2$. The design row $X_i$ has a constant then pairs $(\cos,\sin)(\pi T f_j u_i)$ for the fixed frequencies followed by the free ones. The augmented weighted Gram matrix $G(f)$ appends the response column $z$ to this design. With $v=(\beta,-1)$,

$$
 F(f)=\min_\beta v^\top G(f)v
 =\min_\beta\sum_i w_i(X_i\beta-z_i)^2.
$$

Multiply by $s_y^2\sum\sigma_k^{-2}$ to recover the weighted residual sum of squares. A floating variable-projection search proposes a rational point. The proof paths check that point and cover the entire reciprocal-period rectangle, regardless of the optimizer's termination message. Units are supplied by the experimenter.

### Two vertex constructions

The direct route uses real trigonometric evaluations and explicit square-root weighted rows. The spectral route uses trigonometric products expressed as sums and differences of frequencies, with complex moments of $w$ and $wz$. For frequency $\nu$ put $v=T\nu$, choose nearest integer $k$ and set $x=\pi(v-k)u_i/2$. Then $|x|\le\pi/4$. Factor out $\exp(i\pi k u_i)$ and expand the rest using [Jacobi–Anger](https://dlmf.nist.gov/10.12).

$$
 e^{2ix}=J_0(2)+2\sum_{j=1}^{30}i^jJ_j(2)T_j(x)+R,\qquad
 |R|\le \frac{2\cdot32}{31\cdot31!}.
$$

Here $T_j$ is a Chebyshev polynomial. The alternating Bessel series gives $|J_j(2)|\le1/j!$ for the omitted terms. The factorial tail ratio is at most $1/32$. The same error works on each moment since $\sum w_i |z_i|\le1$ by Cauchy–Schwarz. The [OscInt rational kernel](../../../python/oscint_cert/kernels.py) bounds the retained coefficients at 64 decimal digits. Cached monomial moments handle the $k$ panels. All further rounding, including polynomial evaluation, is enclosed separately by Arb.

### Bounding the continuum

For a box with full frequency widths $W_j$ (zero on fixed lines) put

$$
 d_j=(\pi T W_j)^2/8,\quad M=\sum w_i u_i^2,\quad Z=\sum w_i |z_i|u_i^2,\quad D_0=\sum_j d_j.
$$

Let $I G$ be convex multilinear interpolation of vertex matrices. The one-coordinate chord error is at most width squared times maximum absolute second derivative divided by eight. Apply to bilinear forms with unit vectors to bound block operator norms. Tensor interpolation telescopes with the same sum of errors since each interpolation is a convex average. For two distinct pairs $j,k$ the bound is $M(d_j+d_k)$. A self-pair gives $2Md_j$ by the double-angle formula for its outer product. The intercept and response cross blocks give $Md_j$ and $Zd_j$. Other blocks are exact. Charge each mixed product using $2ab\le a^2+b^2$ to obtain

$$
 G(f)\succeq I G(f)-D,\quad
 D=\operatorname{diag}\left(MD_0,\ \{[M(D_0+(n+1)d_j)+Zd_j]I_2\}_{j=1}^n,\ ZD_0\right),
$$

where $n$ counts all frequency pairs.

The direct implementation recomputes the loading by a scalar argument. Along coordinate $j$ write the linear combination of one augmented row as $h+b\cos(\theta-\phi)$ where $b$ is the Euclidean coefficient norm of pair $j$. Its square has second derivative in angle bounded by $2b^2+2b|h|$. Bound $|h|$ by the intercept magnitude, sum of other pair norms and response coefficient magnitude times $|z_i|$. Apply the chord bound, charge each mixed product separately, then sum over coordinates. This yields the same diagonal. See [both implementations](../oscint_field/proof.py).

For a threshold $L$, require every vertex of $G-D$ to have positive definite design block and bottom Schur complement greater than $L$. Equivalently subtract $L$ in the bottom-right entry and test positive definiteness. Convexity and the inequality above imply $F(f)>L$ throughout, and full design rank. One path checks elimination pivots, the other leading principal minors and a determinant ratio. They split the longest free axis into two or three parts respectively. Arb precision is 144 or 160 bits.

Let $U$ be the witness upper endpoint rounded up on a $10^{-18}$ lattice. Discard boxes passing $L=U$, keep those passing only $L=U-\text{gap}$, and subdivide all others. A complete cover proves global value in $[\max(0,U-\text{gap}),U]$. Keeping the potentially negative threshold during traversal matters for exact fits. If depth, budget, rank or arithmetic checks fail the path cannot establish this result. A global optimizer exists by continuity on the compact rectangle with full rank. All such optimizers lie in retained boxes.

### Localization and sensitivity

Enclose the retained frequency hull and solve interval normal equations for all its linear minimizers. Only attempt isolation in a sufficiently narrow interior hull. In full normalized parameters $(\beta,T f_{\rm free})$ write $r$ for weighted residuals and $J$ for their Jacobian. Check strict positivity of the Hessian $J^\top J+\sum_i r_i\nabla^2r_i$ of half the squared norm over the entire product box. Thus there is at most one stationary point there. Interior attainment supplies at least one. Ignoring the residual term would invalidate this test.

[refine.py](../oscint_field/refine.py) encloses the root by intersecting with interval Newton steps $x_0-H(B)^{-1}g(x_0)$ using a verified solve. The second route rotates each pair by $\pi/4$ and intersects with $x_0-Ag(x_0)+(I-AH(B))(B-x_0)$ using a midpoint inverse preconditioner. Both follow by averaging Hessians on a segment from $x_0$ to the root. Root existence came from the coverage and interior test. The enclosures after undoing scaling and rotation must overlap. This uses 196-bit arithmetic. The final printed decimal balls are numerical enclosures conditional on the supplied data.

For a guard of $q$ cycles per span, [sensitivity.py](../oscint_field/sensitivity.py) covers each outer slab $|f_j-f_j^{\rm trial}|\ge q/T$ separately, splitting by sign and retaining other coordinates. Tiny slabs may be conservatively enlarged. Let $L$ be the smallest normalized lower bound there (slab gap $10^{-5}$). Distance to any fixed model set is 1-Lipschitz by the triangle inequality. If $L>U$, **every** training perturbation with

$$
 \left(\sum_i w_i|\delta y_i|^2\right)^{1/2}
 < \tfrac12 s_y(\sqrt L-\sqrt U)
$$

leaves all global fits strictly inside the coordinate guard. The original witness distance can grow and the outside distance can shrink by at most that norm each. The proof uses the original scale in physical units. It fixes axes, weights, bands and components. The radius is sufficient, may be conservative, and says nothing about statistical coverage, uniqueness after perturbation or future errors.


## Minimum campaign span at fixed error

For a fixed multiplier $r$, call a contiguous candidate window sufficient if its threshold exceeds $r$. Sufficiency is monotone under adding points. Every disjoint triple defines a sufficient window from its first to its last point. Conversely a sufficient window contains a disjoint triple by the preceding contrast argument. Thus the minimum window span and minimum triple span coincide.

Sweep the right endpoint forward and advance the left endpoint while the current window is sufficient. Save the best span among the supporting triples returned by successful checks. Any left endpoint passed over previously already gave a sufficient window ending no later, hence cannot start a shorter new optimum. Once a window fails, shrinking it further also fails. This gives fewer than twice the number of grid rows in restricted design solves. It is a bound on solver calls, not elapsed time. The result minimizes the coordinate difference between first and last settings. It does not minimize wait from today or accommodate exposure duration, changeover delays, clouds, instrument access or correlations. Remove unavailable rows before planning.

[windows.py](../windows.py) checks strict separation and minimum span via exhaustive triple visits using a separate implementation on common integer lattices. It also recovers the minimum observed tolerances with [independent inequality checks](../plans.py). The time-window mode uses at most 512 candidate rows, with the same 96-row working-set cap per solve.
