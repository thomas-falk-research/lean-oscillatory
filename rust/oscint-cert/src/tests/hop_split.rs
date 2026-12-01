// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! The half-depth backend of `hop-entry` (`hop::taylor_numerator_split`,
//! `hop::split_walk_values`) against the direct recurrence
//! (`hop::taylor_numerator`, the checker's) and against a naive reference
//! written here from the definitions: `(H g)(s) = Σ_{z ∈ S} h(z) g(s − z)`
//! applied with exact complex rationals (`BigRational`) to every site of a
//! box that holds the support (a dense dictionary), then the Taylor sum
//! `P_N(t)(x) = Σ_{k ≤ N} (i t)^k / k! (H^k δ_y)(x)`. The reference uses
//! nothing from `hop.rs`. Every comparison is exact equality.
//!
//! The controls are the ones listed for this backend: complex Hermitian
//! coefficients, the sign and the zero of t, d = 0, N = 0, 1, odd and even,
//! parity, cancellation, colliding paths, zero coefficients, unequal
//! denominators, the geometry of source and target, a mutation control
//! (test-local copies with a deliberate error), the refusal of a hop list
//! that is not Hermitian, and a fixed-seed randomised comparison.

use crate::hop::{self, Hop, HopInputs, G};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use std::collections::HashMap;

type Q = BigRational;

fn q(p: i64, d: i64) -> Q {
    Q::new(BigInt::from(p), BigInt::from(d))
}

/// A complex rational `re + i im` (the reference's own type).
#[derive(Debug, Clone, PartialEq)]
struct Cq {
    re: Q,
    im: Q,
}

impl Cq {
    fn new(re: Q, im: Q) -> Cq {
        Cq { re, im }
    }
    fn zero() -> Cq {
        Cq::new(Q::zero(), Q::zero())
    }
    fn one() -> Cq {
        Cq::new(Q::one(), Q::zero())
    }
    fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }
    fn add(&self, o: &Cq) -> Cq {
        Cq::new(&self.re + &o.re, &self.im + &o.im)
    }
    fn mul(&self, o: &Cq) -> Cq {
        Cq::new(
            &self.re * &o.re - &self.im * &o.im,
            &self.re * &o.im + &self.im * &o.re,
        )
    }
    fn scale(&self, k: &Q) -> Cq {
        Cq::new(&self.re * k, &self.im * k)
    }
}

/// `p1/d1 + i p2/d2`.
fn cq(p1: i64, d1: i64, p2: i64, d2: i64) -> Cq {
    Cq::new(q(p1, d1), q(p2, d2))
}

/// A hop list as the tests write it.
type Hops = Vec<(Vec<i64>, Cq)>;

/// `z` and `−z` with `h` and `conj h` (one entry when `z = 0`, and then `h`
/// must be real).
fn pair(z: &[i64], h: Cq) -> Hops {
    let minus: Vec<i64> = z.iter().map(|c| -c).collect();
    if minus == z {
        assert!(h.im.is_zero(), "an entry at z = 0 is real");
        return vec![(z.to_vec(), h)];
    }
    let conj = Cq::new(h.re.clone(), -h.im.clone());
    vec![(z.to_vec(), h), (minus, conj)]
}

/// Every site of the box `y + [−radius, radius]^d` (one site when d = 0).
fn box_sites(y: &[i64], radius: i64) -> Vec<Vec<i64>> {
    let mut sites = vec![Vec::new()];
    for &yc in y {
        let mut longer = Vec::new();
        for s in &sites {
            for c in (yc - radius)..=(yc + radius) {
                let mut t = s.clone();
                t.push(c);
                longer.push(t);
            }
        }
        sites = longer;
    }
    sites
}

/// What the reference computes: `(H^k δ_y)(x)` for `k = 0, …, N`, and the
/// Taylor centre `P_N(t)(x)`.
struct Reference {
    powers: Vec<Cq>,
    centre: Cq,
}

/// The naive reference. `g_k = H^k δ_y` is held on every site of the box
/// `y ± k R` (R the largest modulus of an offset coordinate), which holds
/// its support; a site outside that box has value 0, so nothing is
/// truncated.
fn reference(hops: &Hops, t: &Q, n: u32, y: &[i64], x: &[i64]) -> Reference {
    let r = hops
        .iter()
        .flat_map(|(z, _)| z.iter().map(|c| c.abs()))
        .max()
        .unwrap_or(0);
    let mut g: HashMap<Vec<i64>, Cq> = HashMap::from([(y.to_vec(), Cq::one())]);
    let at_x = |g: &HashMap<Vec<i64>, Cq>| g.get(x).cloned().unwrap_or_else(Cq::zero);
    let mut powers = vec![at_x(&g)];
    for k in 1..=i64::from(n) {
        let mut next: HashMap<Vec<i64>, Cq> = HashMap::new();
        for s in box_sites(y, k * r) {
            // (H g)(s) = Σ_z h(z) g(s − z)
            let mut value = Cq::zero();
            for (z, h) in hops {
                let from: Vec<i64> = s.iter().zip(z).map(|(a, b)| a - b).collect();
                if let Some(gv) = g.get(&from) {
                    if !gv.is_zero() {
                        value = value.add(&h.mul(gv));
                    }
                }
            }
            next.insert(s, value);
        }
        g = next;
        powers.push(at_x(&g));
    }
    // Σ_k (i t)^k / k! (H^k δ_y)(x)
    let it = Cq::new(Q::zero(), t.clone());
    let mut coefficient = Cq::one();
    let mut centre = powers[0].clone();
    for (k, value) in powers.iter().enumerate().skip(1) {
        coefficient = coefficient.mul(&it).scale(&q(1, k as i64));
        centre = centre.add(&coefficient.mul(value));
    }
    Reference { powers, centre }
}

/// One input of the comparison.
#[derive(Debug, Clone)]
struct Case {
    hops: Hops,
    t: Q,
    n: u32,
    y: Vec<i64>,
    x: Vec<i64>,
}

fn case(hops: &Hops, t: Q, n: u32, y: &[i64], x: &[i64]) -> Case {
    Case {
        hops: hops.clone(),
        t,
        n,
        y: y.to_vec(),
        x: x.to_vec(),
    }
}

fn hop_list(hops: &Hops) -> Vec<Hop> {
    hops.iter()
        .map(|(z, h)| Hop {
            z: z.clone(),
            re: h.re.clone(),
            im: h.im.clone(),
        })
        .collect()
}

/// `D` and `c` of the code (shared by both fast paths, not by the
/// reference).
fn numerators(hops: &Hops) -> (BigInt, Vec<(Vec<i64>, G)>) {
    hop::gaussian_numerators(&hop_list(hops))
}

fn factorial(n: u32) -> BigInt {
    (1..=n).fold(BigInt::one(), |f, k| f * BigInt::from(k))
}

/// What one comparison found.
struct Outcome {
    /// `A_N(x)`, the same for both fast paths
    numerator: G,
    /// whether some `W_k(x)` is not real
    non_real: bool,
}

/// Every comparison for one input; panics (with the input) on any
/// disagreement:
/// 1. the split `A_N(x)` equals the direct `A_N(x)` (Gaussian integers);
/// 2. for every k ≤ N, the split `W_k(x)` equals `D^k` times the
///    reference's `(H^k δ_y)(x)`;
/// 3. `A_N(x) / ((bD)^N N!)` equals the reference's centre (rationals), for
///    both fast paths;
/// 4. where the checker's `hop::centre` admits the input, its numerator and
///    denominator are the same.
fn compare(case: &Case) -> Outcome {
    let Case { hops, t, n, y, x } = case;
    let n = *n;
    let (dd, c) = numerators(hops);
    let (a, b) = (t.numer().clone(), t.denom().clone());
    let direct = hop::taylor_numerator(&c, &dd, &a, &b, y, x, n, None).expect("direct");
    let split = hop::taylor_numerator_split(&c, &dd, &a, &b, y, x, n).expect("split");
    assert_eq!(split, direct, "split against direct: {case:?}");
    let walk = hop::split_walk_values(&c, y, x, n).expect("split walk");
    assert_eq!(walk.len(), n as usize + 1);
    let want = reference(hops, t, n, y, x);
    let mut dk = BigInt::one();
    let mut non_real = false;
    for (k, (w, r)) in walk.iter().zip(&want.powers).enumerate() {
        let scaled = r.scale(&Q::from_integer(dk.clone()));
        assert_eq!(
            Cq::new(Q::from_integer(w.re.clone()), Q::from_integer(w.im.clone())),
            scaled,
            "W_{k}(x) against D^{k} (H^{k} δ_y)(x): {case:?}"
        );
        non_real |= !w.im.is_zero();
        dk *= &dd;
    }
    let den = num_traits::pow(&b * &dd, n as usize) * factorial(n);
    for (name, g) in [("split", &split), ("direct", &direct)] {
        let p = Cq::new(
            Q::new(g.re.clone(), den.clone()),
            Q::new(g.im.clone(), den.clone()),
        );
        assert_eq!(p, want.centre, "{name} centre against the reference: {case:?}");
    }
    let inputs = HopInputs {
        hops: hop_list(hops),
        t: t.clone(),
        degree: n,
        source: y.clone(),
        target: x.clone(),
        digits: 10,
    };
    if let Ok(centre) = hop::centre(&inputs) {
        assert_eq!(centre.numerator, split, "hop::centre: {case:?}");
        assert_eq!(centre.denominator, den, "hop::centre: {case:?}");
    }
    Outcome {
        numerator: split,
        non_real,
    }
}

/// Three complex Hermitian hop lists with non-real coefficients, in d = 1,
/// 2 and 3 (the third with a zero entry at z = 0).
fn complex_stencils() -> Vec<Hops> {
    let one: Hops = [
        pair(&[1], cq(1, 3, 2, 3)),
        pair(&[2], cq(0, 1, -1, 2)),
        pair(&[0], cq(1, 5, 0, 1)),
    ]
    .concat();
    let two: Hops = [
        pair(&[1, 0], cq(0, 1, 1, 1)),
        pair(&[0, 1], cq(2, 3, -1, 3)),
        pair(&[1, 1], cq(1, 2, 1, 4)),
        pair(&[0, 0], cq(-1, 3, 0, 1)),
    ]
    .concat();
    let three: Hops = [
        pair(&[1, 0, 0], cq(1, 2, 1, 2)),
        pair(&[0, 1, 0], cq(0, 1, -1, 1)),
        pair(&[0, 0, 1], cq(1, 3, -2, 5)),
        pair(&[0, 0, 0], Cq::zero()),
    ]
    .concat();
    vec![one, two, three]
}

/// The inputs of the complex controls: each stencil at a source away from
/// the origin, targets at and around it, t < 0 and t > 0, N = 0 … 12.
fn complex_cases() -> Vec<Vec<Case>> {
    let sources: [Vec<i64>; 3] = [vec![-7], vec![5, -3], vec![2, -1, 4]];
    let shifts: [Vec<Vec<i64>>; 3] = [
        vec![vec![0], vec![1], vec![-3], vec![5]],
        vec![vec![0, 0], vec![1, 0], vec![-2, 1], vec![2, 3]],
        vec![vec![0, 0, 0], vec![1, 0, 0], vec![-1, 1, 0], vec![1, -1, 2]],
    ];
    let times = [q(-3, 2), q(2, 7)];
    let degrees = [0u32, 1, 2, 3, 4, 5, 7, 8, 11, 12];
    complex_stencils()
        .iter()
        .zip(sources.iter().zip(&shifts))
        .map(|(hops, (y, shifts))| {
            let mut cases = Vec::new();
            for shift in shifts {
                let x: Vec<i64> = y.iter().zip(shift).map(|(a, b)| a + b).collect();
                for t in &times {
                    for &n in &degrees {
                        cases.push(case(hops, t.clone(), n, y, &x));
                    }
                }
            }
            cases
        })
        .collect()
}

#[test]
fn complex_hermitian_coefficients() {
    for (j, cases) in complex_cases().iter().enumerate() {
        let mut non_real = 0;
        for c in cases {
            if compare(c).non_real {
                non_real += 1;
            }
        }
        // the control is complex: walk values W_k(x) off the real axis,
        // where a misplaced or missing conjugation changes the result
        assert!(
            non_real > cases.len() / 4,
            "stencil {j}: {non_real} of {} inputs",
            cases.len()
        );
    }
    // the conjugation is placed on the walk from the target: with h(1) = i,
    // h(-1) = -i, (H δ_0)(1) = i, and W_1(1) = conj(V_0(1)) U_1(1) = i, not -i
    let hops: Hops = pair(&[1], cq(0, 1, 1, 1));
    let (_, c) = numerators(&hops);
    let w = hop::split_walk_values(&c, &vec![0], &vec![1], 3).expect("Hermitian");
    let i = |re: i64, im: i64| G {
        re: BigInt::from(re),
        im: BigInt::from(im),
    };
    // (H^2 δ_0)(1) = 0 (parity); (H^3 δ_0)(1) = 3 i^2 (-i) = 3i (three paths:
    // two steps right and one left, each with product i · i · (-i))
    assert_eq!(w, vec![i(0, 0), i(0, 1), i(0, 0), i(0, 3)]);
}

#[test]
fn negative_and_zero_time() {
    for hops in complex_stencils() {
        let d = hops[0].0.len();
        let y: Vec<i64> = (0..d as i64).map(|j| 3 - 2 * j).collect();
        let mut x = y.clone();
        x[0] += 1;
        for t in [q(-5, 3), q(-1, 1), q(-2, 9)] {
            for n in [1u32, 4, 7] {
                for target in [&y, &x] {
                    let o = compare(&case(&hops, t.clone(), n, &y, target));
                    assert!(!o.numerator.is_zero(), "t = {t}, N = {n}: a nonzero control");
                }
            }
        }
        // t = 0 = 0/1: A_N = (b D)^N N! δ_y(x) = D^N N! δ_y(x), so P = δ_y(x)
        let (dd, _) = numerators(&hops);
        for n in [0u32, 1, 6] {
            let at_y = compare(&case(&hops, Q::zero(), n, &y, &y)).numerator;
            let den = num_traits::pow(dd.clone(), n as usize) * factorial(n);
            assert_eq!(
                at_y,
                G {
                    re: den,
                    im: BigInt::zero()
                },
                "t = 0, N = {n}"
            );
            assert!(compare(&case(&hops, Q::zero(), n, &y, &x)).numerator.is_zero());
        }
    }
}

#[test]
fn dimension_zero() {
    // S = {∅} with a real coefficient h: (H^k δ)(∅) = h^k, so
    // P = Σ_{k ≤ N} (i t h)^k / k!, written here as a scalar series
    for h in [q(2, 1), q(-3, 7), q(0, 1)] {
        let hops: Hops = vec![(vec![], Cq::new(h.clone(), Q::zero()))];
        for t in [q(1, 2), q(-3, 1), Q::zero()] {
            for n in [0u32, 1, 2, 5, 12, 23, 24] {
                let o = compare(&case(&hops, t.clone(), n, &[], &[]));
                let ith = Cq::new(Q::zero(), &t * &h);
                let (mut term, mut sum) = (Cq::one(), Cq::one());
                for k in 1..=i64::from(n) {
                    term = term.mul(&ith).scale(&q(1, k));
                    sum = sum.add(&term);
                }
                let (dd, _) = numerators(&hops);
                let den = num_traits::pow(t.denom() * &dd, n as usize) * factorial(n);
                let got = Cq::new(
                    Q::new(o.numerator.re.clone(), den.clone()),
                    Q::new(o.numerator.im, den),
                );
                assert_eq!(got, sum, "h = {h}, t = {t}, N = {n}");
            }
        }
    }
    // S empty in d = 0: P = 1 for every N
    for n in [0u32, 3, 24] {
        let o = compare(&case(&Hops::new(), q(5, 4), n, &[], &[]));
        assert_eq!(
            o.numerator.re,
            num_traits::pow(BigInt::from(4), n as usize) * factorial(n)
        );
        assert!(o.numerator.im.is_zero());
    }
}

#[test]
fn degrees_zero_one_odd_and_even() {
    let hops = &complex_stencils()[0];
    let (dd, c) = numerators(hops);
    assert_eq!(dd, BigInt::from(30));
    let (a, b) = (BigInt::from(-3), BigInt::from(2));
    let y = vec![4i64];
    for shift in [-3i64, -2, -1, 0, 1, 2, 3] {
        let x = vec![4 + shift];
        let delta = BigInt::from(i64::from(shift == 0));
        // N = 0: A_0 = δ_y(x)
        let a0 = hop::taylor_numerator_split(&c, &dd, &a, &b, &y, &x, 0).expect("N = 0");
        assert_eq!(
            a0,
            G {
                re: delta.clone(),
                im: BigInt::zero()
            }
        );
        // N = 1: A_1 = b D δ_y(x) + i a c(x − y), c = D h
        let a1 = hop::taylor_numerator_split(&c, &dd, &a, &b, &y, &x, 1).expect("N = 1");
        let cz = hops
            .iter()
            .find(|(z, _)| z[0] == shift)
            .map(|(_, h)| h.scale(&Q::from_integer(dd.clone())))
            .unwrap_or_else(Cq::zero);
        let (cre, cim) = (cz.re.to_integer(), cz.im.to_integer());
        // i a (cre + i cim) = -a cim + i a cre
        let want = G {
            re: &b * &dd * &delta - &a * &cim,
            im: &a * &cre,
        };
        assert_eq!(a1, want, "N = 1, x - y = {shift}");
    }
    // odd and even N, through all three comparisons
    for hops in complex_stencils().iter().take(2) {
        let d = hops[0].0.len();
        let y = vec![-2i64; d];
        let mut x = y.clone();
        x[d - 1] += 2;
        for n in 0..=13u32 {
            compare(&case(hops, q(5, 6), n, &y, &x));
            compare(&case(hops, q(5, 6), n, &y, &y));
        }
    }
}

#[test]
fn parity_sublattice() {
    // the diagonal steps ±(1, 1), ±(1, −1) keep s1 + s2 mod 2: every walk
    // from y stays on y + {s1 + s2 even}; a target off it has entry exactly
    // 0 (and the split's two walks live on disjoint cosets)
    let diag: Hops = [pair(&[1, 1], cq(1, 2, 1, 3)), pair(&[1, -1], cq(-2, 3, 1, 1))].concat();
    let y = vec![3i64, -8];
    for n in [0u32, 1, 2, 5, 8, 11] {
        for (shift, on) in [
            ([0i64, 0], true),
            ([1, 1], true),
            ([2, 0], true),
            ([1, 0], false),
            ([0, 3], false),
        ] {
            let x = vec![y[0] + shift[0], y[1] + shift[1]];
            let o = compare(&case(&diag, q(7, 4), n, &y, &x));
            if !on {
                assert!(o.numerator.is_zero(), "off the sublattice: N = {n}, x = {x:?}");
            } else if n >= 2 {
                assert!(!o.numerator.is_zero(), "on the sublattice: N = {n}, x = {x:?}");
            }
        }
    }
    // the nearest-neighbour line: (H^k δ_y)(x) = 0 when k and x − y have
    // different parities; at an odd distance every even k gives 0 while
    // the odd ones do not
    let line: Hops = pair(&[1], cq(1, 1, -1, 2));
    let (_, c) = numerators(&line);
    let w = hop::split_walk_values(&c, &vec![10], &vec![13], 9).expect("Hermitian");
    for (k, wk) in w.iter().enumerate() {
        assert_eq!(wk.is_zero(), k % 2 == 0 || k < 3, "k = {k}: {wk:?}");
    }
    for n in 0..=9 {
        compare(&case(&line, q(-1, 3), n, &[10], &[13]));
    }
    // steps ±2 only: odd targets are never reached
    let even: Hops = pair(&[2], cq(3, 1, 1, 1));
    for n in [0u32, 3, 6, 10] {
        assert!(compare(&case(&even, q(1, 1), n, &[0], &[1])).numerator.is_zero());
        assert!(compare(&case(&even, q(1, 1), n, &[0], &[-5])).numerator.is_zero());
        compare(&case(&even, q(1, 1), n, &[0], &[4]));
    }
}

#[test]
fn cancellation_at_some_depth() {
    // h(0) = 1, h(±1) = 1 ± i, h(±2) = ∓i: the two-step paths to y + 2 are
    // (1, 1) with (1 + i)^2 = 2i and (0, 2), (2, 0) with 2 · 1 · (−i):
    // (H^2 δ_y)(y + 2) = 0, although y + 2 is reached; likewise at y − 2
    let hops: Hops = [
        pair(&[0], cq(1, 1, 0, 1)),
        pair(&[1], cq(1, 1, 1, 1)),
        pair(&[2], cq(0, 1, -1, 1)),
    ]
    .concat();
    let y = vec![-6i64];
    for shift in [2i64, -2] {
        let x = vec![-6 + shift];
        let r = reference(&hops, &q(1, 1), 4, &y, &x);
        assert!(r.powers[2].is_zero(), "the cancellation happens: {:?}", r.powers);
        assert!(!r.powers[1].is_zero() && !r.powers[3].is_zero());
        let (_, c) = numerators(&hops);
        let w = hop::split_walk_values(&c, &y, &x, 6).expect("Hermitian");
        assert!(w[2].is_zero() && !w[1].is_zero() && !w[3].is_zero());
    }
    // the split's walks at depth 2 and 3 hold the cancelled sites (V_2,
    // U_2 for N ≥ 4): every comparison, through N = 9
    for n in 0..=9u32 {
        for shift in [-4i64, -2, 0, 1, 2, 4] {
            compare(&case(&hops, q(-2, 3), n, &y, &[-6 + shift]));
        }
    }
    // a real cancellation with unequal denominators: h(0) = −2, h(±1) = 1,
    // h(±2) = 1/4; to 2 in two steps: (1, 1) gives 1, (0, 2) and (2, 0)
    // give 2 · (−2) · (1/4) = −1
    let more: Hops = [
        pair(&[0], cq(-2, 1, 0, 1)),
        pair(&[1], cq(1, 1, 0, 1)),
        pair(&[2], cq(1, 4, 0, 1)),
    ]
    .concat();
    let r = reference(&more, &q(1, 1), 2, &[0], &[2]);
    assert!(r.powers[2].is_zero());
    for n in 0..=8u32 {
        compare(&case(&more, q(3, 2), n, &[0], &[2]));
    }
}

#[test]
fn colliding_paths() {
    // in d = 2 with steps e1, e2 and e1 + e2 (and their negatives) the site
    // y + (1, 1) is reached in one step and in two (e1 then e2, e2 then
    // e1), y + (2, 1) in two ways at depth 2 and many at depth 3
    let hops: Hops = [
        pair(&[1, 0], cq(1, 2, 1, 3)),
        pair(&[0, 1], cq(-1, 1, 2, 1)),
        pair(&[1, 1], cq(1, 4, 0, 1)),
    ]
    .concat();
    let y = vec![-4i64, 9];
    let r = reference(&hops, &q(1, 1), 3, &y, &[-3, 10]);
    // depth 2: (1,0)+(0,1) twice, and (1,1)+(0,0) is not a step: 2 h(e1) h(e2)
    let h1 = cq(1, 2, 1, 3);
    let h2 = cq(-1, 1, 2, 1);
    assert_eq!(r.powers[2], h1.mul(&h2).scale(&q(2, 1)));
    for n in 0..=10u32 {
        for shift in [[1i64, 1], [2, 1], [2, 2], [0, 0], [-1, 2]] {
            compare(&case(&hops, q(3, 5), n, &y, &[y[0] + shift[0], y[1] + shift[1]]));
        }
    }
}

#[test]
fn zero_coefficients_in_the_list() {
    // zero entries next to nonzero ones (D, the walk and the pairing ignore
    // them; the reach of the checker counts them)
    let hops: Hops = [
        pair(&[1], cq(1, 2, 1, 2)),
        pair(&[3], Cq::zero()),
        pair(&[0], Cq::zero()),
        pair(&[2], cq(0, 1, 1, 3)),
    ]
    .concat();
    for n in [0u32, 1, 4, 9, 14] {
        for x in [0i64, 1, 2, 3, -5] {
            compare(&case(&hops, q(-4, 3), n, &[0], &[x]));
        }
    }
    // only zero entries: H = 0, P = δ_y(x), A_N = (b D)^N N! δ_y(x), D = 1
    let zeros: Hops = [pair(&[1, 0], Cq::zero()), pair(&[0, 2], Cq::zero())].concat();
    for n in [0u32, 2, 7] {
        let at_y = compare(&case(&zeros, q(5, 2), n, &[1, 1], &[1, 1])).numerator;
        assert_eq!(
            at_y.re,
            num_traits::pow(BigInt::from(2), n as usize) * factorial(n)
        );
        assert!(at_y.im.is_zero());
        assert!(compare(&case(&zeros, q(5, 2), n, &[1, 1], &[2, 1]))
            .numerator
            .is_zero());
    }
}

#[test]
fn unequal_denominators() {
    let hops: Hops = [
        pair(&[1, 0], cq(1, 6, 1, 4)),
        pair(&[0, 1], cq(-2, 9, 3, 35)),
        pair(&[1, -1], cq(5, 7, 0, 1)),
        pair(&[0, 0], cq(-11, 12, 0, 1)),
    ]
    .concat();
    let (dd, _) = numerators(&hops);
    assert_eq!(dd, BigInt::from(1260), "lcm(6, 4, 9, 35, 7, 12)");
    for n in [0u32, 1, 3, 6, 9] {
        for shift in [[0i64, 0], [1, 0], [2, -1], [-1, 3]] {
            compare(&case(&hops, q(-7, 11), n, &[2, 2], &[2 + shift[0], 2 + shift[1]]));
        }
    }
}

#[test]
fn source_and_target_geometry() {
    let hops = &complex_stencils()[1];
    // source = target, away from the origin
    for n in [0u32, 1, 2, 9, 16] {
        compare(&case(hops, q(1, 3), n, &[-7, 13], &[-7, 13]));
    }
    // arbitrary source and target
    for n in [3u32, 8, 12] {
        compare(&case(hops, q(-9, 4), n, &[-7, 13], &[-5, 12]));
        compare(&case(hops, q(-9, 4), n, &[100, -250], &[98, -247]));
    }
    // the farthest target: y + N z is reached only by N steps z (z = (1, 1)
    // is the only offset with coordinate sum 2), so P = (i t)^N / N! h(z)^N
    let h = cq(1, 2, 1, 4);
    for n in [1u32, 2, 5, 8] {
        let t = q(-3, 2);
        let y = [6i64, -1];
        let x = [6 + i64::from(n), -1 + i64::from(n)];
        let o = compare(&case(hops, t.clone(), n, &y, &x));
        let mut want = Cq::one();
        for k in 1..=i64::from(n) {
            want = want.mul(&Cq::new(Q::zero(), t.clone())).mul(&h).scale(&q(1, k));
        }
        let (dd, _) = numerators(hops);
        let den = num_traits::pow(t.denom() * &dd, n as usize) * factorial(n);
        assert_eq!(
            Cq::new(
                Q::new(o.numerator.re.clone(), den.clone()),
                Q::new(o.numerator.im, den)
            ),
            want
        );
    }
    // targets outside the reach: exactly 0
    for n in [0u32, 1, 4, 7] {
        let far = 2 * i64::from(n) + 1;
        assert!(compare(&case(hops, q(5, 1), n, &[0, 0], &[far, 0]))
            .numerator
            .is_zero());
        assert!(compare(&case(hops, q(5, 1), n, &[3, 3], &[3 - far, 3 + far]))
            .numerator
            .is_zero());
    }
}

/// The mutations of the test-local copy of the half-depth evaluation.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Variant {
    /// as `hop::taylor_numerator_split`
    Faithful,
    /// `p = ⌈k/2⌉`, `q = ⌊k/2⌋`: also correct (`⟨H^p δ_x, H^q δ_y⟩` for any
    /// split `p + q = k`)
    CeilFirst,
    /// `Σ_s V_p(s) U_q(s)`, no conjugation
    NoConjugation,
    /// `Σ_s V_p(s) conj(U_q(s))`, the conjugation on the walk from the source
    ConjugateSource,
    /// `p = q = ⌊k/2⌋` also for odd k
    FloorBoth,
}

/// A copy of the half-depth evaluation written here (pairs of `BigInt`,
/// its own walk), with a switch for the mutations.
#[allow(clippy::too_many_arguments)]
fn split_copy(
    c: &[(Vec<i64>, G)],
    dd: &BigInt,
    a: &BigInt,
    b: &BigInt,
    y: &[i64],
    x: &[i64],
    n: u32,
    variant: Variant,
) -> (BigInt, BigInt) {
    type Z = (BigInt, BigInt);
    type Walk = HashMap<Vec<i64>, Z>;
    let mul = |p: &Z, q: &Z| (&p.0 * &q.0 - &p.1 * &q.1, &p.0 * &q.1 + &p.1 * &q.0);
    let conj = |p: &Z| (p.0.clone(), -p.1.clone());
    let walk = |from: &[i64], depth: u32| -> Walk {
        let mut w: Walk = HashMap::from([(from.to_vec(), (BigInt::one(), BigInt::zero()))]);
        for _ in 0..depth {
            let mut next: Walk = HashMap::new();
            for (s, v) in &w {
                for (z, cz) in c {
                    let to: Vec<i64> = s.iter().zip(z).map(|(p, q)| p + q).collect();
                    let add = mul(&(cz.re.clone(), cz.im.clone()), v);
                    let e = next.entry(to).or_insert((BigInt::zero(), BigInt::zero()));
                    e.0 += add.0;
                    e.1 += add.1;
                }
            }
            w = next;
        }
        w
    };
    let ia: Z = (BigInt::zero(), a.clone());
    let mut power: Z = (BigInt::one(), BigInt::zero());
    let mut big_a: Z = (BigInt::from(i64::from(x == y)), BigInt::zero());
    for k in 1..=n {
        let (p, q) = match variant {
            Variant::CeilFirst => (k - k / 2, k / 2),
            Variant::FloorBoth => (k / 2, k / 2),
            _ => (k / 2, k - k / 2),
        };
        let (v, u) = (walk(x, p), walk(y, q));
        let mut wk: Z = (BigInt::zero(), BigInt::zero());
        for (s, vs) in &v {
            if let Some(us) = u.get(s) {
                let term = match variant {
                    Variant::NoConjugation => mul(vs, us),
                    Variant::ConjugateSource => mul(vs, &conj(us)),
                    _ => mul(&conj(vs), us),
                };
                wk.0 += term.0;
                wk.1 += term.1;
            }
        }
        power = mul(&power, &ia);
        let s = b * dd * BigInt::from(k);
        let t = mul(&power, &wk);
        big_a = (&big_a.0 * &s + t.0, &big_a.1 * &s + t.1);
    }
    big_a
}

#[test]
fn mutation_controls() {
    // each mutation of the copy is detected, on every complex stencil, by
    // the comparison with the direct recurrence; the faithful copy and the
    // other correct split agree everywhere
    for (j, cases) in complex_cases().iter().enumerate() {
        for variant in [
            Variant::Faithful,
            Variant::CeilFirst,
            Variant::NoConjugation,
            Variant::ConjugateSource,
            Variant::FloorBoth,
        ] {
            let mut detected = 0;
            for case in cases {
                let (dd, c) = numerators(&case.hops);
                let (a, b) = (case.t.numer().clone(), case.t.denom().clone());
                let direct =
                    hop::taylor_numerator(&c, &dd, &a, &b, &case.y, &case.x, case.n, None).expect("direct");
                let copy = split_copy(&c, &dd, &a, &b, &case.y, &case.x, case.n, variant);
                if (copy.0, copy.1) != (direct.re, direct.im) {
                    detected += 1;
                }
            }
            eprintln!(
                "stencil {j}, {variant:?}: {detected} of {} inputs disagree",
                cases.len()
            );
            match variant {
                Variant::Faithful | Variant::CeilFirst => assert_eq!(detected, 0, "stencil {j}, {variant:?}"),
                _ => assert!(detected > 0, "stencil {j}, {variant:?} is not detected"),
            }
        }
    }
    // the blind spots that make the complex controls necessary: with real
    // coefficients both conjugation mutations agree with the direct
    // recurrence, and at x = y (where (H^k δ_y)(y) is real) the misplaced
    // conjugation agrees too
    let real: Hops = [pair(&[1, 0], cq(1, 2, 0, 1)), pair(&[0, 1], cq(-3, 1, 0, 1))].concat();
    let complex = &complex_stencils()[1];
    for (hops, x, variants) in [
        (
            &real,
            vec![1i64, 2],
            vec![Variant::NoConjugation, Variant::ConjugateSource],
        ),
        (complex, vec![0i64, 0], vec![Variant::ConjugateSource]),
    ] {
        let (dd, c) = numerators(hops);
        let (a, b) = (BigInt::from(2), BigInt::from(3));
        for n in 0..=8 {
            let direct = hop::taylor_numerator(&c, &dd, &a, &b, &vec![0, 0], &x, n, None).expect("direct");
            for &v in &variants {
                assert_eq!(
                    split_copy(&c, &dd, &a, &b, &[0, 0], &x, n, v),
                    (direct.re.clone(), direct.im.clone())
                );
            }
        }
    }
}

#[test]
fn a_list_that_is_not_hermitian_is_refused() {
    let g = |re: i64, im: i64| G {
        re: BigInt::from(re),
        im: BigInt::from(im),
    };
    let (d, a, b) = (BigInt::one(), BigInt::one(), BigInt::one());
    let refused: Vec<Vec<(Vec<i64>, G)>> = vec![
        // one direction only (PROP-R's control; the direct recurrence
        // computes it, the identity does not hold)
        vec![(vec![1], g(1, 2))],
        // the partner not conjugated
        vec![(vec![1], g(1, 2)), (vec![-1], g(1, 2))],
        // an on-site entry that is not real
        vec![(vec![0], g(3, 1))],
        // the partner with a zero coefficient
        vec![(vec![2, 1], g(0, 1)), (vec![-2, -1], g(0, 0))],
    ];
    for c in &refused {
        let y = vec![0; c[0].0.len()];
        let err = hop::taylor_numerator_split(c, &d, &a, &b, &y, &y, 3).expect_err("not Hermitian");
        assert!(matches!(err, crate::num::CalcError::Internal(_)), "{err:?}");
        assert!(hop::taylor_numerator(c, &d, &a, &b, &y, &y, 3, None).is_ok());
    }
    // Hermitian as a function: entries with one offset summed (the
    // checker rejects such lists before; the function is what counts here)
    // and zero partners
    let accepted: Vec<Vec<(Vec<i64>, G)>> = vec![
        vec![(vec![1], g(1, 2)), (vec![-1], g(1, -1)), (vec![-1], g(0, -1))],
        vec![(vec![3], g(0, 0)), (vec![-3], g(0, 0))],
        vec![(vec![3], g(0, 0))],
        vec![],
    ];
    for c in &accepted {
        let y = vec![5i64];
        let x = vec![6i64];
        assert_eq!(
            hop::taylor_numerator_split(c, &d, &a, &b, &y, &x, 5).expect("Hermitian"),
            hop::taylor_numerator(c, &d, &a, &b, &y, &x, 5, None).expect("direct")
        );
    }
}

#[test]
fn the_corner_of_the_envelope() {
    // 16 entries, N = 32, about 2000 sites, D = 999999, coefficient
    // numerators near 10^6, t = -10^6/999999: the corner of item 4' on
    // which `hop_entry::the_envelope_of_item_4_prime` checks the checker's
    // centre against its oracle. Here: split = direct = the checker's
    // centre (the reference of this file is too slow on 2000 sites of
    // 600-digit rationals to be run on every test run)
    let offsets = [1i64, 2, 3, 4, 5, 6, 7, 31];
    let hops: Hops = offsets
        .iter()
        .enumerate()
        .flat_map(|(j, &k)| {
            pair(
                &[k],
                cq(1_000_000 - 7 * j as i64, 999, -1_000_000 + 11 * j as i64, 1001),
            )
        })
        .collect();
    let t = q(-1_000_000, 999_999);
    let (dd, c) = numerators(&hops);
    assert_eq!(dd, BigInt::from(999_999));
    let (a, b) = (t.numer().clone(), t.denom().clone());
    let (y, x) = (vec![0i64], vec![3i64]);
    let split = hop::taylor_numerator_split(&c, &dd, &a, &b, &y, &x, 32).expect("split");
    let direct = hop::taylor_numerator(&c, &dd, &a, &b, &y, &x, 32, None).expect("direct");
    assert_eq!(split, direct);
    assert!(!split.re.is_zero() && !split.im.is_zero());
    let inputs = HopInputs {
        hops: hop_list(&hops),
        t,
        degree: 32,
        source: y,
        target: x,
        digits: 100,
    };
    assert!(hop::admit(&inputs).expect("admitted").envelope);
    assert_eq!(hop::centre(&inputs).expect("decided").numerator, split);
}

/// SplitMix64, a fixed-seed generator (no dependency).
struct Mix(u64);

impl Mix {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next() % ((hi - lo + 1) as u64)) as i64
    }
    /// a small rational, zero with probability about 1/5
    fn small(&mut self) -> Q {
        if self.range(0, 4) == 0 {
            Q::zero()
        } else {
            q(self.range(-5, 5), self.range(1, 6))
        }
    }
}

/// A random Hermitian hop list in dimension d: one to `pairs` offsets
/// (none in one list of ten) with coordinates in `[-r, r]`, complex
/// coefficients with denominators up to 6 (some zero, some real), the
/// on-site entry real.
fn random_hops(g: &mut Mix, d: usize, pairs: i64, r: i64) -> Hops {
    let mut hops: Hops = Vec::new();
    let count = if g.range(0, 9) == 0 { 0 } else { g.range(1, pairs) };
    for _ in 0..count {
        let z: Vec<i64> = (0..d).map(|_| g.range(-r, r)).collect();
        let minus: Vec<i64> = z.iter().map(|c| -c).collect();
        if hops.iter().any(|(w, _)| *w == z || *w == minus) {
            continue;
        }
        let im = if z == minus { Q::zero() } else { g.small() };
        hops.extend(pair(&z, Cq::new(g.small(), im)));
    }
    hops
}

/// `y` plus `steps` offsets of the list drawn at random (a site the walk
/// can reach; `y` itself when the list is empty).
fn random_path(g: &mut Mix, hops: &Hops, y: &[i64], steps: i64) -> Vec<i64> {
    let mut x = y.to_vec();
    if hops.is_empty() {
        return x;
    }
    for _ in 0..steps {
        let (z, _) = &hops[g.range(0, hops.len() as i64 - 1) as usize];
        for (xc, zc) in x.iter_mut().zip(z) {
            *xc += zc;
        }
    }
    x
}

/// The randomised comparison in dimension d: `count` inputs from a fixed
/// seed; returns (inputs, nonzero results, results with non-real walk
/// values).
fn randomised(seed: u64, d: usize, count: usize, max_n: i64, pairs: i64, r: i64) -> (usize, usize, usize) {
    let mut g = Mix(seed);
    let (mut nonzero, mut non_real) = (0, 0);
    for _ in 0..count {
        let hops = random_hops(&mut g, d, pairs, r);
        let n = g.range(0, max_n) as u32;
        let t = match g.range(0, 9) {
            0 => Q::zero(),
            _ => q(g.range(-9, 9), g.range(1, 9)),
        };
        let y: Vec<i64> = (0..d).map(|_| g.range(-20, 20)).collect();
        let reach = i64::from(n) * r;
        // the target: the source; a few steps of the list away; many steps
        // away (up to N); a site near y, reachable or not; beyond the reach
        let (few, many) = (
            g.range(0, i64::from(n).min(3)),
            g.range(i64::from(n) / 2, i64::from(n)),
        );
        let x: Vec<i64> = match g.range(0, 9) {
            0 => y.clone(),
            1..=4 => random_path(&mut g, &hops, &y, few),
            5..=7 => random_path(&mut g, &hops, &y, many),
            8 => y.iter().map(|c| c + g.range(-2, 2)).collect(),
            _ => y.iter().map(|c| c + reach + 1 + g.range(0, 2)).collect(),
        };
        let o = compare(&case(&hops, t, n, &y, &x));
        nonzero += usize::from(!o.numerator.is_zero());
        non_real += usize::from(o.non_real);
    }
    eprintln!("d = {d}: {count} inputs, {nonzero} nonzero A_N, {non_real} with a non-real W_k(x)");
    (count, nonzero, non_real)
}

/// The randomised comparison: 400 inputs in d = 0, 1, 2, 3 (60, 120, 120,
/// 100), N up to 24, every one exactly equal in the three ways of
/// [`compare`]. Split by dimension so that the four run in parallel. The
/// counts asserted at the end are floors against a vacuous comparison
/// (most results nonzero; in d ≥ 1 a good share with a non-real `W_k(x)`,
/// where the conjugation matters), not properties of the backend.
#[test]
fn randomised_d0() {
    let (count, nonzero, _) = randomised(0x5911_7d00, 0, 60, 24, 1, 0);
    assert_eq!(count, 60);
    assert!(nonzero >= 50, "{nonzero}");
}

#[test]
fn randomised_d1() {
    let (count, nonzero, non_real) = randomised(0x5911_7d01, 1, 120, 24, 4, 3);
    assert_eq!(count, 120);
    assert!(nonzero >= 60 && non_real >= 30, "{nonzero}, {non_real}");
}

#[test]
fn randomised_d2() {
    let (count, nonzero, non_real) = randomised(0x5911_7d02, 2, 120, 24, 4, 2);
    assert_eq!(count, 120);
    assert!(nonzero >= 60 && non_real >= 30, "{nonzero}, {non_real}");
}

#[test]
fn randomised_d3() {
    let (count, nonzero, non_real) = randomised(0x5911_7d03, 3, 100, 24, 4, 1);
    assert_eq!(count, 100);
    assert!(nonzero >= 50 && non_real >= 25, "{nonzero}, {non_real}");
}
