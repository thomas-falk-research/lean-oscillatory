<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# OscInt for researchers — from a dispersive estimate to a checked bound

Can a wave on an infinite chain have amplitude at least $1/2$ at any site at time $t=16$?
For the model and normalisation below, **no**. The following example explains how to select a theorem,
reproduce a certificate with Python and recognise when the checker must withhold a verdict.

For other problems start with [which theorem to use](which-theorem.md) and [applications](applications.md).
For a Lean project use the [downstream guide](downstream.md) and [compiled examples](cookbook.md).

## Choose the physical and mathematical model

Take the free discrete Schrödinger equation $i u' + \Delta u=0$ on $\mathbb Z$, with
$\Delta f(x)=f(x+1)+f(x-1)-2f(x)$. The coupling is one in these time units.
Assume $\lVert f\rVert_1=1$ for the initial datum $f$. A unit impulse qualifies.
A state normalised in $\ell^2$ alone need not qualify.

[LS-D](../OscInt/Statements/LatticeGroup.lean) bounds the modulus of the solution at every site.
In dimension one and for $t\ne0$ it gives

$$
|u(t,x)|\le B(t)=\min\left\{1,\frac{8(1+\sqrt{7})}{6\pi}(2|t|)^{-1/3}\right\}.
$$

The factor $2$ in the time argument and division by $2\pi$ come from the normalised propagator.
The [kernel integral](../OscInt/Statements/LatticeCubeRoot.lean) uses a different convention.
For a ring or open chain, check [FR-P or FC-P](../OscInt/Statements/FiniteRing.lean) before
transferring an infinite-line estimate. Losses, measurement noise and calibration require separate evidence.

## Reproduce the numerical check

Use Python 3.12 or later and run the Bash block from the root of a clean
[OscInt v0.8.0 checkout](https://github.com/thomas-falk-research/lean-oscillatory/tree/ba6df4cd4cd2931333dbb66ec426c6f28a30553a).
The release contains 129 statements. The development tree contains 141 and has a different registry hash.
For a separate [detector example with Lean verification](../experiments/ring-lab/README.md#check-a-detector-result-in-lean),
use development commit `64cccb7c800a6935561e9233038d9b4f9f340696`.
Obtain the expected digest independently from the [release notes](release-notes/v0.8.0.md) before relying on
the example. Computing that digest from the registry you just downloaded only tests local consistency.

```bash
(
  set -eu
  cd python
  out=$(mktemp -d)
  printf 'Evidence directory %s\n' "$out"
  pin=575d6d3dc0f385a0b09ba321fc48b7f49249db4b50e09047fb54e1fdd72e3257
  registry=../stamps/statements.json
  for format in 0.2 0.3; do
    python3 -B -m oscint_cert make lattice-envelope --inputs '{"d":1,"t":"16"}' \
      --contract "$format" --statements "$registry" > "$out/$format.cert.json"
    set --
    if [ "$format" = 0.3 ]; then set -- --require-format 0.3; fi
    rc=0
    python3 -B -m oscint_cert check "$out/$format.cert.json" --statements "$registry" \
      --expect-statements-sha256 "$pin" "$@" > "$out/$format.verdict.json" \
      2> "$out/$format.stderr" || rc=$?
    printf '%s\n' "$rc" > "$out/$format.exit"
    cat "$out/$format.stderr" >&2
    cat "$out/$format.verdict.json"
    case "$format/$rc" in 0.2/0|0.3/2) ;; *) exit 1 ;; esac
  done
  python3 -I - "$out" <<'PY'
import hashlib, json, sys
from fractions import Fraction
from pathlib import Path
out = Path(sys.argv[1])
for fmt, expected in [("0.2", "CERTIFIED"), ("0.3", "UNRESOLVED")]:
    v = json.loads((out / f"{fmt}.verdict.json").read_bytes())
    raw = (out / f"{fmt}.cert.json").read_bytes()
    if (v["format"] != f"oscint-verdict/{fmt}"
            or v["certificate_sha256"] != hashlib.sha256(raw).hexdigest()
            or json.loads(raw)["inputs"] != {"d": 1, "t": "16"}):
        raise SystemExit("Unexpected format, certificate or inputs")
    if (v["status"] != expected or v["statements_pinned"] is not True
            or v["statement"]["label"] != "LS-D" or v["kind"] != "lattice-envelope"):
        raise SystemExit("Unexpected verdict")
    if fmt == "0.2" and Fraction(v["recomputed"]["hi"]) >= Fraction(1, 2):
        raise SystemExit("The bound does not establish a strict gap")
    if fmt == "0.3" and (v["accepted"] is not None or len(v["reasons"]) != 1
                         or "no acceptance manifest was given" not in v["reasons"][0]):
        raise SystemExit("Unexpected reason for abstention")
    print(fmt, expected)
PY
)
```

| Format | Expected check result | Interpretation |
|---|---|---|
| [0.2](contract/certificate-v0.2.md) | `CERTIFIED`, exit 0 | The checked upper endpoint is below $1/2$. Confirm `statements_pinned` is true and the assumption `unit-l1-datum` applies. |
| [0.3](contract/certificate-v0.3.md) | `UNRESOLVED`, exit 2 | This theorem-bearing certificate also requires an independently pinned acceptance manifest covering LS-D. [None is in force](acceptance/README.md). |

The two runs illustrate separate contracts. Choose the required assurance before computing.
Never use a 0.2 result to override an unresolved 0.3 decision. A wrong registry pin gives exit 3
and no verdict. A successful `make` command only writes a candidate certificate.

**Read the interval correctly.** The checker encloses $B(16)$, about 0.48737. Only the upper endpoint
bounds the actual amplitude from above. Its lower endpoint gives no lower bound on the wave at any site.
For the stricter target $|u|<0.48$, this estimate alone leaves the question open. A site-specific
kernel calculation could be more informative. Increasing arithmetic precision cannot lower $B(16)$ to 0.48.

**Cross-check by hand.** In $B(16)$ the denominator contains $\sqrt[3]{32}$.
Use $2.64<\sqrt7<2.65$, $3.17<\sqrt[3]{32}<3.18$ and $3.1<\pi<22/7$.
Substituting the smaller numerator and larger denominator gives a lower bound above 0.48.
Reversing the choices gives an upper bound below 0.5. This checks both threshold comparisons
independently of the numerical checker.

## What to report

- **Mathematics.** Give the equation, sign, units, boundary conditions, datum, norm and time. Cite
  `LS-D`, `OscInt.Statements.LatticeSchrodingerDispersiveStatement` and
  `OscInt.API.latticeSchrodingerDispersive`. Compare the [statement](statements.md) with the
  [review and replay evidence](STATUS.md). The statements are machine-checked. Statement fidelity has
  been reviewed by AI referees, not yet by a human expert.
- **Software.** Cite [Falk III, OscInt v0.8.0](https://doi.org/10.5281/zenodo.24738728) for this example.
  Record the source commit, Lean and Mathlib pins if used, checker version, contract and independently
  obtained registry digest. See [citation guidance](../README.md#how-to-cite) for other revisions and sources.
- **Computation.** Preserve the inputs, raw certificates, verdicts, diagnostics and exit codes, including
  unresolved or rejected cases. The Python and Rust implementations provide experimental numerical
  evidence. The [consumer workflow](consumer/README.md) shows how to check the same certificate with
  both and compare exact intervals. Neither checker is formally verified.
- **Interpretation.** State which hypotheses you established independently. A certificate cannot establish
  that an experiment implements this equation. For a discrepancy, retain a minimal example and see
  [support](../SUPPORT.md) or the [security policy](../SECURITY.md).
