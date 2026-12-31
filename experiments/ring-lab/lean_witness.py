# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Emit a Lean proof candidate for one sparse-series detector output.

Only a successful check of the emitted theorem gives evidence about its literal
model. Read the generated inputs. The sparse plan is deliberately unused.
"""
import argparse
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from sparse_series import Invalid, Limit, decode, model, require, scalar, wire


def mul(z, w):
    x, y = z
    a, b = w
    return x*a - y*b, x*b + y*a


def data(q, claim):
    model(q)
    require(type(claim) is dict and set(claim) == {"format", "request", "plan", "output"}
            and claim["format"] == "sparse-series-experiment/1", "record")
    require(wire(q) == wire(claim["request"]), "request mismatch")
    p = q["digits"]
    units = 10**(p + 4)
    o = claim["output"]
    require(type(o) is dict and set(o) == {"scale", "real", "imag", "probability"}
            and type(o["scale"]) is int and o["scale"] == units, "scale")
    ticks = []
    for key in ["real", "imag", "probability"]:
        pair = o[key]
        require(type(pair) is list and len(pair) == 2 and all(type(x) is int for x in pair),
                "endpoint type")
        lo, hi = pair
        require((0 if key == "probability" else -units) <= lo <= hi <= units
                and hi-lo <= 10000, "endpoint range or width")
        ticks.append((lo, hi))

    # Keep time signed. For the physical convention negate the Hamiltonian once.
    sign = -1 if q["convention"] == "physical" else 1
    d = len(q["source"])
    rows = {}
    if scalar(q["diagonal"]):
        rows[(0,)*d] = (sign*scalar(q["diagonal"]), Q(0))
    for z, re, im in q["pairs"]:
        x, y = sign*scalar(re), sign*scalar(im)
        rows[tuple(z)] = x, y
        rows[tuple(-i for i in z)] = x, -y
    D = lcm(*(v.denominator for pair in rows.values() for v in pair))
    c = {z: (int(x*D), int(y*D)) for z, (x,y) in sorted(rows.items())}
    return scalar(q["time"]), D, c, ticks


def fits(z, den, r, ticks, units):
    x, y = (Q(a,den) for a in z)
    ranges = [(max(-1,a-r), min(1,a+r)) for a in (x,y)]
    ranges.append((sum(max(0,abs(a)-r)**2 for a in (x,y)),
                   min(1,sum((abs(a)+r)**2 for a in (x,y)))))
    return all(Q(l,units) <= a <= b <= Q(h,units)
               for (l,h),(a,b) in zip(ticks,ranges))


def search(t, D, c, source, detector, ticks, units):
    """Untrusted search. The kernel recomputes the walk, mass and inequalities."""
    a, b = t.numerator, t.denominator
    mass = sum(abs(x)+abs(y) for x,y in c.values())
    rate = abs(t)*Q(mass,D)
    r = rate
    walk = {source:(1,0)}
    z = walk.get(detector,(0,0))
    phase = (1,0)
    den = 1
    for n in range(13):
        if n:
            # Bound the naive kernel computation, independently of Python's caching.
            if len(c)**n > 25000:
                break
            nxt = {}
            for site, v in walk.items():
                for offset, h in c.items():
                    dest = tuple(i+j for i,j in zip(site,offset))
                    x,y = mul(v,h)
                    u,w = nxt.get(dest,(0,0))
                    nxt[dest] = u+x, w+y
            walk = nxt
            phase = mul(phase,(0,a))
            k = b*D*n
            den *= k
            r = r*rate/(n+1)
            x,y = mul(phase,walk.get(detector,(0,0)))
            z = k*z[0]+x, k*z[1]+y
        if fits(z,den,r,ticks,units):
            return n,z,mass
    raise Limit("no Taylor witness within the search budget")


def site(z):
    return "![" + ", ".join(map(str,z)) + "]"


def emit(q, claim):
    t, D, c, boxes = data(q,claim)
    y, x = tuple(q["source"]), tuple(q["detector"])
    d, p = len(y), q["digits"]
    n, (u,v), mass = search(t,D,c,y,x,boxes,10**(p+4))
    a,b = t.numerator,t.denominator
    stencil = "{" + ", ".join(map(site,c)) + "}" if c else "∅"
    coeff = "".join(f"if z = {site(z)} then ⟨{re}, {im}⟩ else\n  "
                    for z,(re,im) in c.items()) + "0"
    R,I,P = map(str, boxes)
    return f"""import OscInt

-- Independent detector check. The model below uses u' = i H u.
-- For physical input H is minus the physical Hamiltonian. Time retains its sign.
namespace SparseDetector

open OscInt.Statements

def offsets : Finset (Fin {d} → ℤ) := {stencil}
def coeff ({"z" if c else "_z"} : Fin {d} → ℤ) : GaussianInt :=
  {coeff}
def source : Fin {d} → ℤ := {site(y)}
def detector : Fin {d} → ℤ := {site(x)}
noncomputable def hopping (z : Fin {d} → ℤ) : ℂ :=
  GaussianInt.toComplex (coeff z) / (({D} : ℕ) : ℂ)

theorem hermitian : IsHermitianHopping {d} offsets hopping := by
  have symm : ∀ z ∈ offsets, -z ∈ offsets ∧ coeff (-z) = star (coeff z) := by decide
  intro z hz
  obtain ⟨hz', he⟩ := symm z hz
  refine ⟨hz', ?_⟩
  unfold hopping
  rw [he, map_div₀, map_natCast]
  exact congrArg (fun t : ℂ => t / (({D} : ℕ) : ℂ)) (GaussianInt.toComplex_star (coeff z))

set_option maxHeartbeats 3000000 in
theorem detector_bounds :
    (∃! u : ℝ → LatticeL2 {d},
      IsFiniteRangeSolution {d} offsets hopping (lp.single 2 source 1) u) ∧
    ∀ u : ℝ → LatticeL2 {d}, IsFiniteRangeSolution {d} offsets hopping (lp.single 2 source 1) u →
      let w := u ((({a} : ℤ) : ℝ) / (({b} : ℕ) : ℝ)) detector
      SparseContains {p} {R} w.re ∧ SparseContains {p} {I} w.im ∧
        SparseContains {p} {P} (‖w‖ ^ 2) := by
  apply OscInt.API.sparseEntry {d} offsets hopping coeff {D} (by decide) (fun _ _ => rfl)
    hermitian ({a}) {b} (by decide) source detector {n} {p} {R} {I} {P}
  have num : gaussTaylorNum {d} offsets coeff {D} ({a}) {b} source {n} detector = ⟨{u}, {v}⟩ := by
    decide
  have total : (∑ z ∈ offsets, (|(coeff z).re| + |(coeff z).im| : ℤ)) = {mass} := by decide
  unfold gaussMass
  rw [num, ← Int.cast_sum, total]
  norm_num [SparseFits, SparseCover, SparseSpan, sparseScale, max_def, min_def, abs_eq_max_neg,
    GaussianInt.toComplex_def', Complex.div_re, Complex.div_im, Complex.normSq_apply,
    hopRadius, Nat.factorial]

#print axioms detector_bounds
end SparseDetector
"""


def read(p):
    with p.open("rb") as f:
        return decode(f.read(65537))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("result", type=Path)
    parser.add_argument("destination", type=Path, help="new .lean file, never overwritten")
    args = parser.parse_args()
    try:
        require(args.destination.suffix == ".lean", "expected a new .lean path")
        text = emit(read(args.request), read(args.result))
        with args.destination.open("x", encoding="utf-8") as f:
            f.write(text)
    except (OSError, Invalid) as exc:
        print(f"INVALID {exc}", file=sys.stderr)
        return 2
    except Limit as exc:
        print(f"UNRESOLVED {exc}", file=sys.stderr)
        return 3
    return 0


if __name__ == "__main__":
    sys.exit(main())
