<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->


# ORD controls before the freeze

Build `OscInt.Front.FiniteRangePropagationSanity` with Lake at the repository pin.
Run `python3 -I docs/replay/plants/2027-01-01-ORD/plants.py.txt` from the repository
root. The script compiles a temporary copy of the draft followed by its sanity
layer. It moves the existing import to the top, removes the redundant draft
import and shortens temporary filenames in the output. The baseline must pass.
For each change the compiler must report an error in the named test and the
independent computation must exhibit the defect. A mismatch in the generic
reader alone would only test the shape of the conclusion.

* INDEX. With columns 2 and 3 and displacement 1, the second coordinate is
  the key. Both solutions in the unit window sit on its boundary. A strict
  cutoff drops both, including the key −1 with first coordinate 2.
* SUM. The same system has a gap at zero. With the factors of `two_omissions`,
  the only nonzero terms are −i/10 at each of the two boundary keys. At N=0,
  the window is empty. One tail gives 2/19, below the actual modulus 1/5.
  Both tails give 4/19. The one-sided conclusion implies the weaker estimate,
  so the counterexample to the changed statement matters here.
* PAIR. For z=1+2i a negative first order needs real component 2. Using the
  forward weight gives −2 instead. Separately the step at order magnitude 1
  and squared modulus 1/100 is −1/200, which detects loss of the sign.
* PERIOD. On the six-site ring used by `ring_six`, the infinite and periodic
  walk counts agree through degree 4. At degree 5, ten paths reach +1 and one
  more reaches −5. Changing the guaranteed degree to N+1 fails. Like SUM,
  this is a false strengthening. The path computation tests the extra degree.

The source hashes, versions, diagnostics and exit codes are in `plants.out`.
These tests cover the five displayed changes only.
