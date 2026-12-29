<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
SPDX-License-Identifier: CC-BY-4.0
-->

# Detector placement under calibration uncertainty

Given two finite Hermitian network models, an instrument calibration, eligible ports and time windows, and a launch budget, the planner chooses a count experiment with a bounded probability of declaring the wrong model. It can also return a witness that the specified measurements cannot distinguish the models, a budget lower bound, or an unresolved result.

With Python and python-flint installed, run the following from this directory.

```sh
python3 planner.py examples/locked-14.json > plan.json
python3 verify.py examples/locked-14.json plan.json
python3 planner.py examples/locked-14.json --counts 2
```

The worked request chooses source 0 and detector 5 in the interval [0.70, 0.75]. It uses 24 launches and declares the alternative model on two or more clicks. Its larger conditional error bound is 3.722%, rounded up, under the supplied model and instrument assumptions.

The 118-request synthetic campaign produced 46 plans, 39 impossibility results and 33 unresolved cases. The full-array comparison against a published 11-waveguide device found 49 of 88 power readings outside the assumed envelopes. The hardware error guarantee remains unverified. The public numerical data originate with Yang et al. [Paper](https://doi.org/10.1038/s41467-023-44185-z) · [Source workbook, version 3](https://doi.org/10.6084/m9.figshare.24587775.v3)

The [findings](FINDINGS.txt) give the budgets, counterexamples and measured discrepancies. The [methods](METHODS.txt) describe the observation model and the scope of the Lean lemmas. The [replay instructions](REPLAY.txt) list the pinned versions and the checks against the archived results.

Codex drafted the implementation and ran the reported experiments. Its Lean proofs were already present in the 7 December 2026 research packet before this branch was prepared. Promotion to a stamped OscInt library claim would require a separate maintainer review under the repository's contribution process.
