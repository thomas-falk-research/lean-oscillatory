# What if a fitted amplitude is wrong or a reading is lost?

Use [the gain planner](../oscint_field/gains.py) after exporting a grid from [two fits](../README.md#from-two-fits-to-a-measurement-plan). Each curve can have its own constant multiplicative gain and arbitrary affine drift. Every gain lies in $[1-g,1+g]$, with $0\le g<1$. This models, for example, an uncertain fitted amplitude. An instrument with an unknown gain can often be explained by different gain values under rival hypotheses. Requiring the *same* value for both is a stronger restriction and can overstate distinguishability.

## Run a campaign check

From `experiments/oscint-field` with Python 3.14, supply the existing grid and **individual** hard error multiplier. This example allows a 10% gain error and any one missing reading. It checks the three previously archived observations separately from the new schedule.

```sh
out=$(mktemp -d)
set -- evidence/peg-rival.csv --gain .1 --radius 20 --one-loss --observations evidence/peg-rival-short.csv
python3.14 -B -m oscint_field.gains "$@" > "$out/plan.json"
python3.14 -I check_gains.py "$@" "$out/plan.json"
```

A successful plan gives the exact coordinates in `schedule.axis`. Omit `--one-loss` if every reading is guaranteed. Acquire the listed rows, then supply an ordered `axis,value` CSV of actual readings with at least three distinct grid coordinates. Keep the coordinate convention, data units and sign from the [source](SOURCES.md). For example, 51 Peg uses the supplied Julian dates and signed velocities in m/s. Record timing, channel mapping, saturation and other quality checks separately. The planner accepts **any** ordered subset for scoring. Compare it with the scheduled dates before relying on loss coverage. The observation keys `first` and `second` each report either an `overlap` (compatible) or a `separation` (rejected). If both fail, revisit the models or tolerances. If both fit, abstain.

The planner exits 0 for a schedule, 2 with JSON for no schedule, 3 for caught data or budget errors. Argument syntax errors can also exit 2 without a report. Use the independent [verifier](../check_gains.py) with the intended inputs and options even on a no-schedule report. Verification checks the claimed mathematical decision, including all shorter spans. It does not authenticate data or check a fit. The Python entry point is `oscint_field.gains.plan("evidence/peg-rival.csv", "20", ".1", one_loss=True)` after importing the module. Use strings for exact input.

Grid columns are `axis,first,second,base,scale`. Set $E_i=e_i+2rs_i$ using combined base $e_i\ge0$, individual scale $s_i>0$ and requested radius $r\ge0$. Each model gets $E_i/2$ **after** applying the gain. If the combined base bounds pre-gain roundoff, multiply that part by $1+g$ before planning. The replay below treats the exported centers as given and uses the advertised base as a post-gain allowance. Inflating the rival base by $1+g$ left all six no-loss spans unchanged. Standard deviations and training stability radii do not establish hard bounds.

## What changes on the archived grids?

Run `python3.14 -B gain_study.py` for all 30 cases and their controls. The following spans use $g=0.10$. A dash means no qualifying schedule. The last three columns all assume no loss. The two boxes permit independent amplitude errors at each row, before or after subtracting the chord joining each full grid's endpoints. The latter removes the arbitrary affine baseline. Both enlarge the coherent uncertainty set modulo drift. The shared comparison forces a single gain for both models.

| Pair and individual radius | Fixed, no loss | Independent gains | With one loss | Shared | Raw box | Chord box |
|---|---:|---:|---:|---:|---:|---:|
| 51 Peg rival, 20 m/s (days) | 2.910081 | 2.910081 | 116.652014 | 2.910081 | 2.910081 | 2.910081 |
| 51 Peg published period, 2 m/s (days) | 2.034676 | 2.935301 | 2.995312 | 2.034676 | 9.95941 | 3.927384 |
| SF without M2, 0.20 m (UTC hours) | 8 | 9 | 10 | 9 | 11 | 9 |
| SF locked M2, 0.20 m (UTC hours) | – | – | – | – | – | – |
| Optical carrier, 0.002 power fraction (V) | 1.6 | 3.2 | 4.0 | 1.6 | – | 5.2 |

The six dates in the one-loss rival plan span 116.652014 days even at zero gain error. All six archived velocities together fit the first model and reject the second. The closer pair already rejected both on the original short triple at zero gain error.

At 10% the optical planner selects 1.6, 2.4, 4 and 4.8 V. Only four of 560 triples separate and the shortest spans 4.8 V. The four settings trade one extra reading for a third less voltage range. The observed carrier fractions at those settings fit the neighboring interpolation alone. At 25% **no triple separates**. Four settings spanning 3.6 V still separate, yet their readings reject both. At 40% even the complete grid permits overlap. The optical allowance is 0.20 percentage points, smaller than some [observed residuals](RESULTS.md). No hardware performance or physical error guarantee follows.

These are retrospective stress tests on known records. The gain levels are illustrative. No independent acquisition or estimate of gain stability was available. A constant gain cannot generally absorb frequency error, phase drift, time jitter or nonlinear baseline changes. The voltage axis models drift with bias. SF uses elapsed hours from 1 June 2025 UTC and heights in metres relative to MLLW. The same station and its constants were used previously. The published Peg period draws on the historical record. See [limitations and provenance](SOURCES.md). Keep these examples out of operational decisions.

## Why at most four settings suffice

This is a finite-dimensional argument for review, developed with AI assistance. It has no Lean proof here. For two curves $a,b$ and coordinates $t$, intersection is equivalent to

$$
 |u a_i-v b_i-p-m(t_i-t_0)|\le E_i
$$

for some gains $u,v$ and line $p,m$. Subtract the adjusted predictions for necessity. Conversely take their midpoint after applying the line to one model. For measurements replace one template by the observed values, hold its multiplier at 1 and halve $E$. Feasibility includes equality.

Each row is a convex slab in four variables. All row slabs contain the origin. Add the gain box as one more convex set. By finite [Helly](https://ntrs.nasa.gov/api/citations/19670003768/downloads/19670003768.pdf#page=12), any infeasible system has an infeasible subfamily of at most five sets. One must be the box. This leaves **at most four rows**. With measurements there are three free variables, again giving at most four rows.

For a sharp example take $t=(0,1,2,3)$, $a=(0,0,3,9)$, $b=(0,0,3,11)$, $g=1/4$, $E_i=2r$. In lexicographic order the four triples fit even at zero error with $v=3/4$ and $u=3/4,11/12,13/12,5/4$ respectively. But $c=(1,-3,3,-1)$ annihilates both affine columns and $a$, with $c^Tb=-2$. Hence $16r\ge2v\ge3/2$. Equality holds at $r=3/32$, $u=1$, $v=3/4$, $p=-3/16$, $m=3/8$.

### Finding and checking witnesses

Set $L=1-g$, $U=1+g$, $z=u/v$. At fixed $z\in[L/U,U/L]$ scale both gains and the line down together until $v=\max(L,L/z)$. This can only shrink residuals. Every [affine triple](MATH.md) with contrast $c$ then imposes

$$
 L|z c^Ta-c^Tb|\le\min(1,z)\sum_i |c_i| E_i.
$$

These are four linear inequalities in one ratio. The planner tries the surviving point nearest 1. A violating triple cuts the interval. An empty interval is witnessed by at most two conflicting triples. For measured data, use $z=u$ with $v=1$ throughout. A feasible result supplies gains and a line for direct substitution.

On the conflicting rows seek $c$ annihilating the affine columns with

$$
 |c^T(a-b)| > g(|c^Ta|+|c^Tb|)+\sum_i|c_i| E_i .
$$

Omit the second gain term for measured $b$. Such a functional exists by separation from the closed sum of the affine subspace, centered gain segments and error box (the latter sets are compact). Normalize $\sum|c_i|=1$, orient the left side positively and fix signs of all coordinates and gain projections. On each compact polytope the difference is linear. At a positive maximizing vertex with $k$ nonzero coordinates there are two affine equalities and normalization. At most one additional gain projection vanishes, since both vanishing makes strict separation impossible. Thus $k\le4$. On four rows the extra equality must be independent, so signed maximal minors of the three annihilated columns suffice. The verifier checks the line cancellation and all gain corners directly.

### Losing one reading

Start with any strict support. Only a loss common to all supports found so far can still defeat the plan. Test the window without that row. Either it admits overlap or a new support omits the row. At most four such tests are needed. Remove redundant supports while their intersection stays empty. For a minimal family of $m$ supports choose a point in all except the $j$th for each $j$. These points are distinct and each support already contains $m-1$ of them. The union therefore needs at most $m+m(4-(m-1))=m(6-m)\le9$ settings. This upper bound concerns one **known erasure**, with unchanged tolerances. It gives no protection against a silently corrupted value.

Success is monotone under adding rows. Sweep the right endpoint and advance the left endpoint while successful. Every skipped start already worked with an earlier or equal end. The report also supplies a line and gains for the largest strictly shorter block beginning at each possible start, if large enough to matter, optionally with one specified deletion. These witnesses exclude every shorter selection by restriction. The objective is elapsed span before loss, with arbitrary ties. Waiting time, setting count, switch costs and exposure time are outside it.

Limits are 512 input rows, 96 ratio trials per comparison and the existing 96 working rows per affine solve. Exhaustion is inconclusive. The standalone verifier limits report size to 16 MB. Both implementations use Python rational arithmetic and share the model assumptions. The tests also clip gain polygons for all subsets on 120 small generated grids.
