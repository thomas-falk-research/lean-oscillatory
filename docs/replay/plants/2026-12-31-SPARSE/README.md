# SPARSE controls before the freeze

From the repository root with the pinned Lake environment, build
`OscInt.Front.UserSimParts` and run `python3 -I docs/replay/plants/2026-12-31-SPARSE/plants.py.txt`.
The output gives the SHA-256 of both draft inputs, running interpreter and compiler, replacement
strings, compiler diagnostics and exit statuses. The command in `run.txt` uses the repository path
for reproduction. The run used the identical script in a temporary directory. The script folds
the draft statement and its sanity layer into one compilation unit, brings the old data import
to the top and shortens each temporary filename in the log. The baseline compiled cleanly.

A failed proof script alone would be insufficient evidence. Each control has an exact witness.

* TAIL removes one of the two sides in the conclusion. With zero factors, an empty retained
  set, N = 0, g = 10 and x = 1/10, take nonzero terms only at ±1, both 1/10.
  The sum 1/5 exceeds 2/19 and lies below 4/19. A stronger bound could still imply the weaker
  test by transitivity. The explicit sum is what refutes this change.
* BOX replaces the squared modulus by the square of the real part. Take w equal to the tested
  centre (3/10, 4/10). The interval contains 1/4 and excludes 9/100. Moving the upper endpoint
  inward by one tick also violates the cover condition, even though the centre is still inside.
* ENTRY reverses only the time in the conclusion. For the three-offset physical chain of
  USER-SIM-1 the forward intervals are entirely positive. At the negative time the two components
  are strictly negative. The script evaluates the Taylor polynomial by grouping paths by their
  step counts, independently of the Gaussian recurrence. Right steps exceed left steps by one,
  so the multinomial coefficient divided by total factorial gives the three reciprocal factorials.
  Both signs use HOP-E's rational remainder inequality. This control relies on that existing
  theorem and the identification of its data. It does not rely on the SPARSE statements.

These tests address three specific false changes. They do not detect every weakening or common
convention error. The generic sanity terms and the individual endpoint checks are in
`OscInt/Front/SparseSeriesSanity.lean`.
