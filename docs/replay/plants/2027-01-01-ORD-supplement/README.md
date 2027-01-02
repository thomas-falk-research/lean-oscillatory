<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->


# ORD supplementary controls

The blind reviews identified gaps in the concrete tests after the first freeze.
The four statements, initial sanity tests and original controls remain untouched.
This second run includes `OscInt/Front/SparseOrdersControls.lean`. Build
`OscInt.Front.FiniteRangePropagationSanity` then run
`python3 -I docs/replay/plants/2027-01-01-ORD-supplement/plants.py.txt`
from the checkout root. The script compiles one temporary file per variant
and normalises the path in the compiler output.

The mixed key distinguishes a signed row from its componentwise absolute value.
The contribution of an infeasible tuple is tested directly. Two independent
changes to the closed form of the real pair term affect its sign and magnitude.
The periodic controls test translation and orientation for complex hoppings
on two rings. Only the larger ring distinguishes conjugation at the chosen
site. On the smaller ring both directed weights contribute. The exact arithmetic
at the top of `plants.out` explains each rejection.
