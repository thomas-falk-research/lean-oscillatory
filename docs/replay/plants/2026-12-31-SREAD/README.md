# SPARSE-READ and supplementary TAIL controls

The pinned Lean environment is required. Run
`python3 -I docs/replay/plants/2026-12-31-SREAD/readplants.py.txt` at the project root after building
`OscInt.Statements.FiniteRangePropagation`. The script used for the record was the same file in
a temporary directory. See `run.txt` for UTC times and the command with its repository path.

The script places the frozen SPARSE definitions, the new SPARSE-READ draft and the new sanity
layer into a temporary Lean module, dropping their import sections. It keeps the upstream
frozen propagation import. Each altered copy changes only the first indicated substring. The
control log abbreviates the temporary file path. The unchanged baseline must compile and each
alteration must fail at its designated test. Every change has a separate rational counterexample.

* At ±1 and ±i the corresponding signed coordinate is ±1. Altering that clip to zero would
  admit the point interval [0,0]. The orthogonal coordinate is zero and the exact probability
  one still passes its own check.
* At (0.3001,−0.4001) the true probability is 0.25014002. Dropping the magnitude of the
  imaginary component admits an upper end of 0.249981. Swapping the observables would put
  the negative coordinate into a strictly positive interval.
* At the right endpoint of [−0.200001,−0.2] the midpoint error is exactly half a tick.
  Using the left endpoint as the estimate doubles the error. The data obey the reading
  definition. As an amplitude example use this real value with zero imaginary part, zero
  radius, exact imaginary interval and probability 0.04.
* At the two orders −1 and 1 the exact products are one, with factors of modulus one.
  Each factor is multiplied by 1.01. With no exterior error, counting only one retained
  order would give half the actual error. The compiler failure alone does not establish
  this fact.

These are eight specific rejected changes. They do not establish general coverage. The tests
of the earlier predicates supplement the SPARSE freeze. They precede the SPARSE-READ freeze.
