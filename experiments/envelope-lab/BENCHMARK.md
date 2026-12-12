# What the speed measurements support

[Measurement plan](review/TIMING.md) · [Code](timings.py) · [Raw run 1](results/timing.jsonl) · [Raw run 2](results/timing2.jsonl) · [All ratios and ranges](results/paired.txt)

### Measured tasks

**Peak.** Return the continuous peak, a near-optimal positive frequency,
the quarter-bin maximum and their difference at scaled tolerance $10^{-8}$.
All three paths run the same global subdivision and grid search, including
setup and result formatting inside `solve`. The [new method](ALGORITHM.md)
reuses one expansion for the whole region. The [other two](rivals.py)
evaluate the previous Bessel and endpoint formulas point by point.
One uses the [prior implementation](reference/legacy.py) at its original
accuracy. The other adapts the expansion order and endpoint truncation
to the requested tolerance. This tests the benefit of the expansion
when both methods can use the reduced accuracy.

**Finite record.** Compute one complex coefficient at $t=4096$, $x=4083.5$.
Compare the image and moment method with the literal $M$-term sum, a
symmetry-paired sum and the geometric integral with a different contour.
All four must achieve complex radius less than $10^{-11}/4096$.
This times `finite`, excluding the extra continuous reference value that
the CLI also prints. It cannot establish throughput for computing an
entire spectrum by FFT.

### Paired results

Within each block take the fastest alternative's time divided by the new
time. Report the median of those ratios across the nine blocks. This
retrospective choice favors the competition and avoids selecting one
weak comparison method. The median wall times in milliseconds are for the
new method. In each pair the first number is the original run and the
second is the run from a separate source extraction.

| Task | Cold ms | Cold ratio | Warm ms | Warm ratio |
|---|---:|---:|---:|---:|
| Peak, $4096$ | 4.4343 / 4.1209 | 5.656 / 5.780 | 0.8113 / 0.8168 | 27.276 / 26.380 |
| Peak, $10^6$ | 0.9629 / 0.9144 | 3.721 / 3.694 | 0.5890 / 0.6073 | 5.458 / 5.445 |
| Peak, $10^{12}$ | 0.6816 / 0.6759 | 3.117 / 3.030 | 0.6935 / 1.0421 | 3.091 / 2.159 |
| Peak, $10^{18}$ | 0.7044 / 0.6623 | 3.258 / 3.338 | 0.6111 / 0.5900 | 3.945 / 3.909 |
| Record, $M=8167$ | 3.2491 / 3.2485 | 1.761 / 1.804 | 0.7918 / 0.7941 | 3.478 / 3.444 |
| Record, $M=12288$ | 2.9633 / 2.9626 | 1.817 / 1.862 | 0.4913 / 0.4970 | 4.683 / 5.000 |

The new method won 144 of 144 peak blocks and 71 of 72 record blocks
on both clocks. The losing record block had wall ratio 0.996 and CPU
ratio 0.997. Warm peak speed at $10^{12}$ varied materially. The best
warm ratio is specific to the smallest $t$, where changing the Bessel
order point by point is particularly expensive. Extrapolating it to
other inputs would overstate the evidence. The two per-method summaries
give [run 1](results/timing.txt) and [run 2](results/timing2.txt) medians,
ranges, CPU measurements, load averages and temperatures. Their `wins`
counts indicate how often the new method was faster than that row.

### Conditions and limits

Intel Core Ultra 7 155H, Linux x86-64, CPython 3.14.4, python-flint 0.9.0,
FLINT 3.6.0 with one thread. A single low-priority process shuffled
the call order with seed 661827. Each run has 360 measured calls.
The second run used the same ordering. Before each cold call the harness
clears the Python method caches. Libraries, imports and system caches
remain resident. Before warm blocks it runs each method once. The
readings of the package temperature sensor span 47–110 °C. Process
scheduling, other users, core choice, clocks and cooling were uncontrolled.
CPU time corroborates much of the wall-time effect but shares the same
frequency and thermal constraints. The blocks are descriptive paired
observations with correlated errors. There is no inference of 216 independent
experiments, a speed record or a general advantage over other libraries.

Outputs must agree within overlapping enclosures and the peak methods
must pick the same grid witness for these inputs. The timing harness
uses common code. [Different integrals and a different optimizer](recheck.py)
test the answers outside the timed section. The shifted-grid extension
came later and has no timing claim.

### Reproduce

```bash
python3 paired.py
python3 timings.py results/timing.jsonl
python3 timings.py results/timing2.jsonl
PYTHON=python3 bash replay.sh --timings
python3 paired.py timing-repeat.jsonl
```

The first three commands read historical measurements, the last two
collect and summarize a new run. The optional timing mode writes
`timing-repeat.jsonl` in the current packet directory. Use a fresh copy
for another repeat if you want to retain each file.
