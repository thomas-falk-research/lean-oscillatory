<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
SPDX-License-Identifier: CC-BY-4.0
-->

# How many linear Filon panels suffice?

Use this planner when you can integrate an amplitude chord against the **original phase** with a known error budget. It gives a conditional bound and the least uniform count meeting that bound. It needs no sampled data or external packages. The [derivation](BOUND.md) is a paper argument with a rational finite check, developed with AI assistance. This experimental calculation has no Lean or checker status.

From this directory, with Python 3.14, run

```bash
python3 -IBS budget.py phase=monotone length=6 omega=-1 floor=1 curvature=1 allowance=1/10 tolerance=2.4 panels=1
```

This returns JSON. The requested panel is sufficient. The interpolation bound is 2.2916221986, the total is **2.3916221986** and the least sufficient count is one. Changing just the first-order coefficient to 0.384665 with the other bounds unchanged gives 2.40799 at one panel and first passes at two. Even integrating the simple subinterval chord bound over all levels at length six gives $3-(π/2-1)$ before the allowance. These comparisons concern sufficient bounds. A particular amplitude or phase can admit a sharper analysis.

For example, take $f(x)=x^2/12$ and $φ(x)=x+x^2/12$ on $[0,6]$. The curvature mass is one and the speed increases from one to two. The example assumes you can supply the weighted chord integral to absolute error 0.1. The planner does not compute that integral. To try the affine phase $φ(x)=x$ at tolerance 2.1 using the same allowance, run Python from this directory.

```python
from budget import plan

answer = plan(phase="affine", length="6", omega="-1", floor="1",
              curvature="1", allowance="1/10", tolerance="2.1", panels="1")
print(answer["requested"]["status"], answer["least_sufficient"]["panels"])
```

The affine chord estimate gives 2 before the allowance, so equality passes. Using the monotone class instead makes this request inconclusive.

## What to establish before using a count

The target is $I=\int f(x)\exp(iωφ(x))\,dx$ on a finite interval. On each of $n$ equal panels replace only $f$ by its endpoint chord, and call the resulting exact integral $Q_n$. Supply real bounds on the **whole interval** that hold after remeshing.

| Input | Meaning |
|---|---|
| `phase` | `monotone` requires a real twice continuously differentiable phase with **monotone derivative**, increasing or decreasing in the weak sense. `affine` requires a constant derivative. |
| `length`, `panels` | Positive interval length $D$ in coordinate units and a proposed count $n$ from 1 through $10^{12}$. |
| `omega`, `floor` | Nonzero signed frequency $ω$ such that $ωφ$ is in radians. A positive lower bound $ν$ on $\lvert φ' \rvert$ in phase units per coordinate unit. Either derivative sign is allowed. |
| `curvature` | $C≥\int \lvert f'' \rvert$, in amplitude units per coordinate unit, for a complex twice continuously differentiable amplitude. A verified uniform bound on $\lvert f'' \rvert$ times $D$ suffices. |
| `allowance` | $E≥0$ covering the absolute error of the computed approximation to $Q_n$ at every count you use. Zero assumes exact weighted interpolant integration. |
| `tolerance` | Inclusive total absolute tolerance, nonnegative, in amplitude times coordinate units like $E$. |

For exact nodes, absolute errors $e_j$ in the integrals of the linear hat functions times the exponential cost at most $\sum_j |f_j|e_j$. For exact moments, a common nodal error $δ$ costs at most $Dδ$ because the hats are nonnegative and sum to one. When both errors occur use the **computed** nodal magnitudes in the first sum and add the nodal allowance. Include phase, rounding and summation errors too. If the bound depends on the count, first establish a common allowance or recheck each mesh separately. For instance at $D=|ω|=ν=C=1$ and tolerance 0.15, a fixed allowance of 0.1 first passes at two panels. A bill of 0.1 per panel already exceeds the tolerance there.

For $h=D/n$, $k=|ω|ν$, the planner takes the smallest applicable bound per unit curvature mass, multiplies by $C$ once and adds $E$. The JSON field `per_mass` gives the individual bounds, including area $h^2/8$, first order $0.3819370331h/k$ and the high-frequency estimates. All are nondecreasing in $h$. Binary search therefore finds the least sufficient integer for this criterion at fixed $E$. It makes no claim of lowest cost or actual error. At $kh=24$ the split estimate beats both the first-order and variation estimates. For an affine phase there is also a $2/k^2$ cap.

Use strings of at most 40 characters for numeric data, with ASCII digits, optional leading minus and either a decimal point with digits on both sides or an integer denominator after a slash. Counts require positive integers without leading zeros. Invalid input exits 2. A completed calculation exits 0 even for `inconclusive`. Read `requested.status` for the supplied count. Search returns `found`, `beyond_limit` or `no_count_by_bound`. The last occurs if the allowance already exceeds tolerance, or uses it all with positive curvature. Unknown functional assumptions require abstention outside this scalar interface.

## Failure controls

* Merely monotone phase is insufficient. Let $θ=2x+\sin(2x)/2$, with speed between 1 and 3. On $[0,2a]$ take $a=Nπ$, $N$ a positive integer. The central unit-height tent obeys $T(x)+T(x+a)=1$ on $[0,a]$, and the exponential is periodic with period $π$. Thus the first-order coefficient at speed floor one is $|\int_0^a e^{iθ}dx|/4$. In the real part, $\cos(2x)\cos(\sin(2x)/2)$ integrates to zero by its sine primitive. The other term is at most $-23\sin^2(2x)/48$ by the cubic sine bound. The coefficient is at least $23a/384$, unbounded as $N$ increases.
* With $f=1$, $ω=1$ and $φ=x+x^2$ on $[0,1]$, the chord of the phase is $2x$. Substituting it strictly decreases the real integral by monotonicity of cosine on $[0,2]$, despite zero amplitude curvature.
* For $f=x^3(1-x)^3$, both the amplitude and second derivative vanish at both ends of $[0,1]$. With phase $x$ and frequency one the one-panel real error exceeds $1/280$ since $\cos x>1/2$ and $\int_0^1 f=1/140$. Endpoint samples alone cannot certify zero curvature.

## Replay

```bash
python3 -IBS check_bound.py
python3 -IBS test_budget.py -v
```

Check both exit statuses. The first verifies the finite cover, rounding and lower example. The second compares 864 parameter combinations with direct enumeration through 64 panels, checks the selected count and its predecessor when present, and tests sign, limits, refusal and command output. The analytic reduction and the user's functional assumptions still require separate scrutiny.
