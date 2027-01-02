# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Generate small Lean witnesses for the order list and signed factors of one plan."""
import argparse
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import sparse_series as sparse


def inverse(columns, dim, free):
    """Row-reduce the augmented columns, carrying the identity on the right."""
    m = len(columns)
    key = [int(i == free) for i in range(m)]
    left = [[z[i] for z in columns] for i in range(dim)] + [key]
    rows = [list(map(Q, row)) + [Q(i == j) for j in range(dim+1)]
            for i, row in enumerate(left)]
    scale = Q(1)
    for i in range(m):
        k = next((j for j in range(i, dim+1) if rows[j][i]), None)
        if k is None:
            raise sparse.Invalid("no left inverse")
        rows[i], rows[k] = rows[k], rows[i]
        pivot = rows[i][i]
        scale *= pivot
        rows[i] = [x / pivot for x in rows[i]]
        for j, row in enumerate(rows):
            if j != i:
                rows[j] = [x - row[i]*y for x, y in zip(row, rows[i])]
    scaled = [[scale*x for x in row[m:]] for row in rows[:m]]
    sparse.require(scale and scale.denominator == 1 and
                   all(x.denominator == 1 for row in scaled for x in row), "nonintegral inverse")
    weights = [[int(x) for x in row] for row in scaled]
    for i in range(m):
        for j in range(m):
            sparse.require(sum(weights[i][k]*left[k][j] for k in range(dim+1)) ==
                           scale*int(i == j), "inverse identity")
    return key, [row[:-1] for row in weights], [row[-1] for row in weights], int(scale)


def rows_for(columns, delta, inv, cutoff):
    """Cross-check the precise signed quotient and the residual, including unused axes."""
    key, weights, b, scale = inv
    rows = []
    for k in range(-cutoff, cutoff + 1):
        vals = [sum(x*y for x, y in zip(row, delta)) + z*k for row, z in zip(weights, b)]
        w = [(a // abs(scale)) * (1 if scale > 0 else -1) for a in vals]
        if sum(x*y for x, y in zip(key, w)) != k:
            continue
        if all(sum(z[i]*u for z, u in zip(columns, w)) == y for i, y in enumerate(delta)):
            rows.append(w)
    return rows


def coefficient(rate, k, g):
    """Check stopping, rounding and direction by direct powers and factorials."""
    a, b, d = rate
    p = abs(k)
    if p > 256:
        raise sparse.Limit("coefficient order")
    re, im = Q(1), Q(0)
    x, y = Q(b if k < 0 else -b, d), Q(a, d)
    for _ in range(p):
        re, im = re*x - im*y, re*y + im*x
    q = x*x + y*y
    s = Q(1, factorial(p))
    for n in range(1, 193):
        term = (-q)**n / (factorial(n)*factorial(p+n))
        if q <= (n+1)*(p+n+1) and g*(abs(re)+abs(im))*abs(term) <= 1:
            rounded = (int(re*s*g // 1), int(im*s*g // 1))
            sparse.require(rounded == sparse.factor(rate, k, g), "factor disagreement")
            return n, rounded
        s += term
    raise sparse.Limit("series order")


def data(q, claim):
    """Reject altered records before printing any witness."""
    sparse.check(q, sparse.wire(claim))
    m, plan = sparse.model(q), claim["plan"]
    inv = inverse(m.vectors, len(m.delta), plan["free"])
    rows = rows_for(m.vectors, m.delta, inv, plan["cutoff"])
    sparse.require(sparse.wire(rows) == sparse.wire(plan["orders"]), "order scan disagreement")
    pairs = {(i, k) for w in rows for i, k in enumerate(w)}
    return m, plan, inv, {ik: coefficient(m.rates[ik[0]], ik[1], m.scale) for ik in sorted(pairs)}

def vec(xs):
    return "![" + ", ".join(str(i) for i in xs) + "]"


def rat(x):
    v = Q(x)
    return f"({v.numerator}/{v.denominator})"


def emit(q, claim, *, full=False):
    m, p, (key, weights, b, scale), factors = data(q, claim)
    d, size, g = len(m.delta), len(m.vectors), m.scale
    if p["cutoff"] > 12 or len(factors) > 32 or any(
            abs(k) > 12 or n > 12 for (_, k), (n, _) in factors.items()):
        raise sparse.Limit("Lean example size")
    rows = "[" + ", ".join(vec(w) for w in p["orders"]) + "]"
    x = Q(0)
    if p["free"] is not None:
        re, im, den = m.rates[p["free"]]
        x = Q(abs(re)+abs(im), den)
    a = "true" if q["convention"] == "physical" else "false"
    text = f"""import OscInt

/-! Literal order and pair witnesses. Check all inputs against the intended model.
The time-zero convention removes all active hopping pairs. The conditional estimate takes
factor bounds. Only a reading theorem discharges them on this instance. -/

namespace SparseOrdersWitness
open OscInt.Statements

def source : Fin {d} → ℤ := {vec(q['source'])}
def detector : Fin {d} → ℤ := {vec(q['detector'])}
def displacement : Fin {d} → ℤ := detector - source
def columns : Fin {size} → Fin {d} → ℤ := {vec(map(vec, m.vectors))}
def key : Fin {size} → ℤ := {vec(key)}
def weights : Fin {size} → Fin {d} → ℤ := {vec(map(vec, weights))}
def b : Fin {size} → ℤ := {vec(b)}
def D : ℤ := {scale}
def N : ℕ := {p['cutoff']}
def rows : List (Fin {size} → ℤ) := {rows}
def physical : Bool := {a}
noncomputable def signedTime : ℝ := if physical then -{rat(q['time'])} else {rat(q['time'])}

theorem geometry : displacement = ({vec(m.delta)} : Fin {d} → ℤ) ∧
    OrderInverse columns key weights b D := by
  unfold OrderInverse
  decide

set_option maxHeartbeats 3000000 in
theorem rowEquality : orderRows columns displacement key weights b D N = rows := by
  decide

theorem complete :
    (∀ w, w ∈ rows ↔ orderMatches columns displacement w ∧ (orderKey key w).natAbs ≤ N) ∧
    rows.Pairwise (fun u v => orderKey key u < orderKey key v) := by
  rw [← rowEquality]
  exact (OscInt.API.orderIndex _ _ _ _ _ _ _ _ _ geometry.2).2

theorem budget : 2 * ({rat(x)} : ℝ) ^ (N+1) /
    (((N+1).factorial : ℝ) * (1 - {rat(x)} / ((N : ℝ) + 2))) ≤ {p['tail_ticks']} / {g} := by
  norm_num [N, Nat.factorial]

theorem estimate (A B : (Fin {size} → ℤ) → Fin ({size}+1) → ℂ)
    (h : OrderBounds columns displacement key N {rat(x)} {g} A B) :
    Summable (orderTerm columns displacement A) ∧
    ‖(∑' w, orderTerm columns displacement A w) - (rows.map (fun w => ∏ j, B w j)).sum‖ ≤
      {p['tail_ticks']} / {g} + (rows.length : ℝ) * ((1 + 3 / {g}) ^ ({size}+1) - 1) := by
  obtain ⟨hs, err⟩ := OscInt.API.orderSum _ _ _ _ _ _ _ _ _ _ _ _ _ geometry.2 h
  rw [rowEquality] at err
  exact ⟨hs, err.trans (add_le_add budget le_rfl)⟩

#print axioms complete
#print axioms estimate
"""
    for i, (a, b, den) in enumerate(m.rates):
        _, re, im = q["pairs"][i]
        text += f"""
noncomputable def z{i} : ℂ := ⟨{a}/{den}, {b}/{den}⟩

theorem scale{i} : z{i} = (signedTime : ℂ) * (⟨{rat(re)}, {rat(im)}⟩ : ℂ) := by
  norm_num [z{i}, signedTime, physical, Complex.ext_iff, Complex.mul_re, Complex.mul_im]
"""
    for (i, k), (n, (u, v)) in factors.items():
        label = coeff_name(i, k)
        text += f"""
set_option maxHeartbeats 6000000 in
theorem {label} :
    ‖pairPower z{i} ({k}) * ((∑' j, pairTerm {abs(k)} (Complex.normSq z{i}) j : ℝ) : ℂ)
      - ⟨{u}/{g}, {v}/{g}⟩‖ ≤ 3 / {g} := by
  have dec : PairDecreasing z{i} ({k}) {n} := by
    norm_num [PairDecreasing, z{i}, Complex.normSq_apply]
  apply ((OscInt.API.orderPair z{i} ({k}) {n}).2.2 dec).2
  norm_num [PairTicks, pairPartial, pairOmitted, pairPower, z{i}, pairStep, Nat.factorial,
    Finset.sum_range_succ, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_succ]

#print axioms {label}
"""
    if full:
        text += reading(q, m, p, factors, claim["output"])
    return text + "\nend SparseOrdersWitness\n"


def coeff_name(i, k):
    return f"factor{i}_" + ("neg" if k < 0 else "pos") + str(abs(k))


def reading(q, m, p, factors, output):
    """Close the analytic and rounding hypotheses on small, interior examples."""
    g, size = m.scale, len(m.vectors)
    rates = [Q(abs(a)+abs(b), d) for a, b, d in m.rates]
    if not rates or max(rates) > 1 or len(p["orders"]) > 9:
        raise sparse.Limit("reading requires small active hops and at most nine rows")
    free = p["free"]
    x = rat(rates[free] if free is not None else 0)
    rot = sparse.factor((m.phase.numerator, 0, m.phase.denominator), 0, g, phase=True)
    # Independently choose a Taylor degree giving enough slack for the actual returned phase.
    re, im = Q(0), Q(0)
    for n in range(1, 15):
        c = m.phase**(n-1) / factorial(n-1)
        re += (0, 1, 0, -1)[n % 4]*c
        im += (-1, 0, 1, 0)[n % 4]*c
        if (2*abs(m.phase) <= n+1 and
            2*abs(m.phase)**n/factorial(n) + abs(re-Q(rot[0],g)) + abs(im-Q(rot[1],g)) <= Q(3,g)):
            break
    else:
        raise sparse.Limit("rotation check")
    def approx(pair):
        return f"⟨{pair[0]}/{g}, {pair[1]}/{g}⟩"

    def lookup(i):
        vals = [(k, rounded) for (j, k), (_, rounded) in factors.items() if j == i]
        return "".join(f"if w {i} = ({k}) then {approx(v)} else " for k, v in vals) + "0"

    exact = vec([f"value z{i} (w {i})" for i in range(size)] + ["phase"])
    est = vec([lookup(i) for i in range(size)] + ["rot"])
    total = [0, 0]
    for w in p["orders"]:
        z = rot
        for i, k in enumerate(w):
            z = sparse.mul(z, factors[i,k][1])
        total = [a+b for a, b in zip(total, z)]
    den = g**(size+1)
    error = p["tail_ticks"] * (den//g) + len(p["orders"])*((g+3)**(size+1)-den)
    if sum(map(abs,total))+error > den:
        raise sparse.Limit("cannot infer unit bound from this center")
    text = f"""
noncomputable def value (z : ℂ) (k : ℤ) : ℂ :=
  pairPower z k * ((∑' j, pairTerm k.natAbs (Complex.normSq z) j : ℝ) : ℂ)

theorem decay (z : ℂ) (x : ℝ) (hz : ‖z‖ ≤ x) (hx : x ≤ 1)
    (hs : Complex.normSq z ≤ 1) (k : ℤ) :
    ‖value z k‖ ≤ x^k.natAbs / (k.natAbs.factorial : ℝ) ∧ ‖value z k‖ ≤ 1 := by
  have hd : PairDecreasing z k 0 := by
    unfold PairDecreasing
    exact hs.trans (by simp)
  have h := ((OscInt.API.orderPair z k 0).2.2 hd).1
  have hm : ‖if k < 0 then star z else z‖ = ‖z‖ := by split <;> simp
  have hp : (0 : ℝ) < k.natAbs.factorial := by positivity
  simp only [pairPartial, Finset.sum_range_zero, Complex.ofReal_zero, mul_zero, sub_zero,
    pairOmitted, pairStep, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hp)] at h
  have hpow : ‖pairPower z k‖ ≤ x^k.natAbs := by
    rw [pairPower, norm_pow, norm_mul, Complex.norm_I, one_mul, hm]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  have h1 : ‖value z k‖ ≤ x^k.natAbs / (k.natAbs.factorial : ℝ) := by
    rw [value, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_one_div] at h
    exact h.trans (div_le_div_of_nonneg_right hpow hp.le)
  refine ⟨h1, h1.trans ((div_le_one hp).mpr ?_)⟩
  exact (pow_le_one₀ ((norm_nonneg _).trans hz) hx).trans (by exact_mod_cast Nat.factorial_pos _)
"""
    for i, xi in enumerate(rates):
        text += f"""
theorem small{i} (k : ℤ) :
    ‖value z{i} k‖ ≤ ({rat(xi)} : ℝ)^k.natAbs / (k.natAbs.factorial : ℝ) ∧
    ‖value z{i} k‖ ≤ 1 := by
  apply decay
  · exact (Complex.norm_le_abs_re_add_abs_im _).trans (by norm_num [z{i}])
  · norm_num
  · norm_num [z{i}, Complex.normSq_apply]
"""
    text += f"""
noncomputable def theta : ℝ := signedTime * {rat(q['diagonal'])}
noncomputable def phase : ℂ := Complex.exp ((theta : ℂ) * Complex.I)
noncomputable def rot : ℂ := {approx(rot)}

set_option maxHeartbeats 5000000 in
theorem rotation : ‖phase - rot‖ ≤ 3 / {g} := by
  have he := Complex.exp_bound' (x := (theta : ℂ) * Complex.I) (n := {n}) (by
    norm_num [norm_mul, theta, signedTime, physical])
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add he (Complex.norm_le_abs_re_add_abs_im _)).trans ?_)
  norm_num [rot, theta, signedTime, physical, norm_mul, Finset.sum_range_succ, Nat.factorial,
    Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply, pow_succ]

noncomputable def A (w : Fin {size} → ℤ) : Fin ({size}+1) → ℂ :=
  {exact}
noncomputable def B ({"w" if factors else "_w"} : Fin {size} → ℤ) : Fin ({size}+1) → ℂ :=
  {est}

set_option maxHeartbeats 6000000 in
theorem verified : OrderBounds columns displacement key N {x} {g} A B := by
  refine ⟨by norm_num, by norm_num, by norm_num [N], ?_⟩
  intro w hw
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases j
"""
    for i in range(size):
        text += f"    · exact (small{i} (w {i})).2\n"
    text += """    · exact le_of_eq (Complex.norm_exp_ofReal_mul_I theta)
  · intro hn j
    have member := (complete.1 w).mpr ⟨hw, hn⟩
    simp [rows] at member
"""
    if p["orders"]:
        text += "    rcases member with " + " | ".join("rfl" for _ in p["orders"]) + "\n"
        for w in p["orders"]:
            text += "    · fin_cases j\n"
            for i, k in enumerate(w):
                text += f"      · exact {coeff_name(i, k)}\n"
            text += "      · exact rotation\n"
    if free is None:
        text += "  · simp [key, orderKey, N" + (", Fin.sum_univ_succ" if size > 1 else "") + "]\n"
    else:
        text += f"""  · intro _
    refine ⟨{free}, ?_⟩
    have hk : orderKey key w = w {free} := by simp [orderKey, key, Fin.sum_univ_succ]
    rw [hk]
    exact (small{free} _).1
"""
    R, I, P = (tuple(output[key]) for key in ("real", "imag", "probability"))
    text += f"""
noncomputable def center : ℂ := ⟨{total[0]}/{den}, {total[1]}/{den}⟩
noncomputable def radius : ℝ := {error}/{den}
noncomputable def series : ℂ := ∑' w, orderTerm columns displacement A w

set_option maxHeartbeats 12000000 in
theorem actualCenter : (rows.map (fun w => ∏ j, B w j)).sum = center := by
  norm_num [rows, B, rot, center, Fin.prod_univ_succ, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

theorem proximity : SparseNear center radius series := by
  have h := (estimate A B verified).2
  rw [actualCenter] at h
  have hr : ‖series - center‖ ≤ radius := h.trans (by norm_num [radius, rows])
  refine ⟨?_, (Complex.abs_re_le_norm (series - center)).trans hr,
    (Complex.abs_im_le_norm (series - center)).trans hr⟩
  exact (norm_le_norm_sub_add series center).trans ((add_le_add hr
    (Complex.norm_le_abs_re_add_abs_im center)).trans (by norm_num [radius, center]))

set_option maxHeartbeats 3000000 in
theorem reading :
    Summable (orderTerm columns displacement A) ∧
    SparseReading {m.digits} {R} series.re ∧ SparseReading {m.digits} {I} series.im ∧
    SparseReading {m.digits} {P} (‖series‖ ^ 2) := by
  refine ⟨(estimate A B verified).1, OscInt.API.sparseRead _ _ _ _ _ _ ?_ series proximity⟩
  norm_num [SparseFits, SparseCover, SparseSpan, sparseScale, center, radius, min_def, max_def,
    abs_eq_max_neg]

#print axioms reading
"""
    return text


def read(p):
    with p.open("rb") as f:
        return sparse.decode(f.read(65537))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("result", type=Path)
    parser.add_argument("destination", type=Path, help="new .lean file, never overwritten")
    parser.add_argument("--reading", action="store_true",
                        help="also prove the sparse series reading on supported small inputs")
    args = parser.parse_args()
    try:
        sparse.require(args.destination.suffix == ".lean", "expected a new .lean path")
        text = emit(read(args.request), read(args.result), full=args.reading)
        with args.destination.open("x", encoding="utf-8") as f:
            f.write(text)
    except (OSError, sparse.Invalid) as exc:
        print(f"INVALID {exc}", file=sys.stderr)
        return 2
    except sparse.Limit as exc:
        print(f"UNRESOLVED {exc}", file=sys.stderr)
        return 3
    return 0


if __name__ == "__main__":
    sys.exit(main())
