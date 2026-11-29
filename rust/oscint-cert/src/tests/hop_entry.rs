// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! The arithmetic of `hop-entry` (contract 0.2, section 8) against
//! hand-computed values and against an oracle written here from the
//! definitions of HOP-E: `hopTaylor` and `hopApply`
//! (`p_N(x) = Σ_{k ≤ N} (it)^k/k! (H^k δ_y)(x)`,
//! `(H g)(x) = Σ_{z ∈ S} h(z) g(x − z)`), by dense application of the
//! coordinate formula on a box with exact complex rationals. The oracle does
//! not use the code under test. Orientation and sign controls: a copy of the
//! recurrence written here, with `x + z` or `(−ia)^k`, must disagree with
//! the oracle.

use crate::hop::{self, Hop, HopInputs};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

type Q = BigRational;
/// A complex rational `re + i im`.
type C = (Q, Q);

fn q(p: i64, d: i64) -> Q {
    Q::new(BigInt::from(p), BigInt::from(d))
}

fn cmul(a: &C, b: &C) -> C {
    (&a.0 * &b.0 - &a.1 * &b.1, &a.0 * &b.1 + &a.1 * &b.0)
}

fn cadd(a: &C, b: &C) -> C {
    (&a.0 + &b.0, &a.1 + &b.1)
}

fn czero() -> C {
    (Q::zero(), Q::zero())
}

/// The oracle: `hopTaylor d S h δ_y t N x` by its definition. `g` is a
/// dense array on the box `y ± N·R` (R the largest offset coordinate), which
/// holds the support of every `H^k δ_y`, k ≤ N, so nothing is truncated.
fn oracle(hops: &[(Vec<i64>, C)], t: &Q, n: u32, y: &[i64], x: &[i64]) -> C {
    let d = y.len();
    let reach = i64::from(n) * hops.iter().flat_map(|(z, _)| z.iter().map(|c| c.abs())).max().unwrap_or(0);
    let side = 2 * reach + 1;
    let size = (side as usize).pow(d as u32);
    let index = |s: &[i64]| -> Option<usize> {
        let mut i = 0usize;
        for (c, yc) in s.iter().zip(y) {
            let off = c - yc + reach;
            if off < 0 || off >= side {
                return None;
            }
            i = i * side as usize + off as usize;
        }
        Some(i)
    };
    let site_of = |mut i: usize| -> Vec<i64> {
        let mut s = vec![0i64; d];
        for j in (0..d).rev() {
            s[j] = (i % side as usize) as i64 - reach + y[j];
            i /= side as usize;
        }
        s
    };
    let mut g = vec![czero(); size];
    g[index(y).expect("y")] = (Q::one(), Q::zero());
    let at = |g: &Vec<C>| index(x).map(|i| g[i].clone()).unwrap_or_else(czero);
    let it: C = (Q::zero(), t.clone());
    let mut coef: C = (Q::one(), Q::zero()); // (it)^k / k!
    let mut p = at(&g);
    for k in 1..=n {
        // (H g)(s) = Σ_z h(z) g(s − z)
        let mut next = vec![czero(); size];
        for (i, slot) in next.iter_mut().enumerate() {
            let s = site_of(i);
            for (z, h) in hops {
                let from: Vec<i64> = s.iter().zip(z).map(|(a, b)| a - b).collect();
                if let Some(j) = index(&from) {
                    *slot = cadd(slot, &cmul(h, &g[j]));
                }
            }
        }
        g = next;
        coef = cmul(&coef, &it);
        coef = (&coef.0 / q(i64::from(k), 1), &coef.1 / q(i64::from(k), 1));
        p = cadd(&p, &cmul(&coef, &at(&g)));
    }
    p
}

/// The radius of HOP-E by its definition: `(|t| M')^{N+1}/(N+1)!`,
/// `M' = Σ (|re| + |im|)`.
fn oracle_radius(hops: &[(Vec<i64>, C)], t: &Q, n: u32) -> Q {
    let mass = hops.iter().fold(Q::zero(), |m, (_, h)| m + h.0.abs() + h.1.abs());
    let mut r = Q::one();
    for k in 1..=(n + 1) {
        r = r * t.abs() * &mass / q(i64::from(k), 1);
    }
    r
}

fn inputs(hops: &[(Vec<i64>, C)], t: Q, n: u32, y: &[i64], x: &[i64], digits: u32) -> HopInputs {
    HopInputs {
        hops: hops
            .iter()
            .map(|(z, h)| Hop {
                z: z.clone(),
                re: h.0.clone(),
                im: h.1.clone(),
            })
            .collect(),
        t,
        degree: n,
        source: y.to_vec(),
        target: x.to_vec(),
        digits,
    }
}

/// The code's centre and radius.
fn code(hops: &[(Vec<i64>, C)], t: &Q, n: u32, y: &[i64], x: &[i64]) -> (C, Q) {
    let c = hop::centre(&inputs(hops, t.clone(), n, y, x, 20)).expect("within the budget");
    ((c.re(), c.im()), c.radius)
}

fn real(v: i64) -> C {
    (q(v, 1), Q::zero())
}

/// The one-dimensional complex Hermitian hopping h(1) = i, h(-1) = -i:
/// (H g)(x) = i g(x−1) − i g(x+1).
fn hermitian_i() -> Vec<(Vec<i64>, C)> {
    vec![(vec![1], (Q::zero(), q(1, 1))), (vec![-1], (Q::zero(), q(-1, 1)))]
}

#[test]
fn hand_computed_values() {
    // d = 0, one on-site hop h(0) = 2: p_2 = 1 + 2it + (2it)^2/2 at t = 1/2
    // is 1/2 + i; M' = 2, r = (1/2 * 2)^3/3! = 1/6
    let onsite = vec![(vec![], real(2))];
    let (p, r) = code(&onsite, &q(1, 2), 2, &[], &[]);
    assert_eq!(p, (q(1, 2), q(1, 1)));
    assert_eq!(r, q(1, 6));
    // S empty: P = δ_y(x), r = 0 (0^(N+1) = 0)
    for n in [0, 1, 7] {
        assert_eq!(code(&[], &q(-3, 2), n, &[4], &[4]), ((q(1, 1), Q::zero()), Q::zero()));
        assert_eq!(code(&[], &q(-3, 2), n, &[4], &[5]), (czero(), Q::zero()));
    }
    // h(1) = i, h(-1) = -i, y = 0; M' = 2
    //   N = 0: P = δ_0, r = 2|t|
    //   N = 1: P(0) = 1, P(1) = -t, P(-1) = t, r = 2 t^2
    //   N = 2: P(0) = 1 - t^2, P(1) = -t, P(-1) = t, P(2) = P(-2) = t^2/2, r = 4|t|^3/3
    let h = hermitian_i();
    for t in [q(-3, 2), q(1, 2), Q::zero()] {
        let sq = &t * &t;
        let expect: Vec<(u32, i64, C, Q)> = vec![
            (0, 0, real(1), q(2, 1) * t.abs()),
            (0, 1, czero(), q(2, 1) * t.abs()),
            (1, 0, real(1), q(2, 1) * &sq),
            (1, 1, (-t.clone(), Q::zero()), q(2, 1) * &sq),
            (1, -1, (t.clone(), Q::zero()), q(2, 1) * &sq),
            (2, 0, (Q::one() - &sq, Q::zero()), q(4, 3) * &sq * t.abs()),
            (2, 1, (-t.clone(), Q::zero()), q(4, 3) * &sq * t.abs()),
            (2, -1, (t.clone(), Q::zero()), q(4, 3) * &sq * t.abs()),
            (2, 2, (&sq / q(2, 1), Q::zero()), q(4, 3) * &sq * t.abs()),
            (2, -2, (&sq / q(2, 1), Q::zero()), q(4, 3) * &sq * t.abs()),
            (2, 3, czero(), q(4, 3) * &sq * t.abs()),
        ];
        for (n, x, p, r) in expect {
            assert_eq!(code(&h, &t, n, &[0], &[x]), (p.clone(), r.clone()), "N = {n}, x = {x}, t = {t}");
            assert_eq!(oracle(&h, &t, n, &[0], &[x]), p, "oracle: N = {n}, x = {x}, t = {t}");
        }
    }
    // t = 0: P = δ_y and r = 0 for every N
    assert_eq!(code(&h, &Q::zero(), 5, &[0], &[0]), (real(1), Q::zero()));
    // d = 2, the four nearest neighbours with h = 1, t = 1, N = 2, x = (1, 1):
    // H^2 δ_0 (1, 1) = 2 (two paths), so P = (i)^2/2 * 2 = -1; M' = 4, r = 4^3/3! = 32/3
    let square: Vec<(Vec<i64>, C)> = [[1, 0], [-1, 0], [0, 1], [0, -1]]
        .iter()
        .map(|z| (z.to_vec(), real(1)))
        .collect();
    assert_eq!(code(&square, &q(1, 1), 2, &[0, 0], &[1, 1]), (real(-1), q(32, 3)));
    assert_eq!(oracle(&square, &q(1, 1), 2, &[0, 0], &[1, 1]), real(-1));
    // and at the source: P = 1 + 0 + (i)^2/2 * 4 = -1
    assert_eq!(code(&square, &q(1, 1), 2, &[0, 0], &[0, 0]).0, real(-1));
}

/// A small deterministic generator (no dependency).
struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 33
    }
    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next() % ((hi - lo + 1) as u64)) as i64
    }
    fn rational(&mut self) -> Q {
        q(self.range(-4, 4), self.range(1, 5))
    }
}

/// A random small Hermitian stencil in dimension d.
fn random_stencil(g: &mut Lcg, d: usize) -> Vec<(Vec<i64>, C)> {
    let mut hops: Vec<(Vec<i64>, C)> = Vec::new();
    for _ in 0..g.range(0, 3) {
        let z: Vec<i64> = (0..d).map(|_| g.range(-2, 2)).collect();
        if hops.iter().any(|(w, _)| *w == z) {
            continue;
        }
        let minus: Vec<i64> = z.iter().map(|c| -c).collect();
        if z == minus {
            hops.push((z, (g.rational(), Q::zero())));
        } else {
            let h = (g.rational(), g.rational());
            hops.push((minus, (h.0.clone(), -h.1.clone())));
            hops.push((z, h));
        }
    }
    hops
}

#[test]
fn the_code_agrees_with_the_oracle_on_random_hermitian_stencils() {
    let mut g = Lcg(0x5eed_2026_1129);
    let mut nonzero = 0;
    for case in 0..240 {
        let d = (case % 3) as usize;
        let hops = random_stencil(&mut g, d);
        let n = g.range(0, 6) as u32;
        let t = if case % 7 == 0 { Q::zero() } else { g.rational() };
        let y: Vec<i64> = (0..d).map(|_| g.range(-3, 3)).collect();
        let x: Vec<i64> = y.iter().map(|c| c + g.range(-3, 3)).collect();
        let want = oracle(&hops, &t, n, &y, &x);
        let (p, r) = code(&hops, &t, n, &y, &x);
        assert_eq!(p, want, "case {case}: d {d}, hops {hops:?}, t {t}, N {n}, y {y:?}, x {x:?}");
        assert_eq!(r, oracle_radius(&hops, &t, n), "case {case}");
        if !want.0.is_zero() || !want.1.is_zero() {
            nonzero += 1;
        }
        // the enclosures of section 8, from P, r and the modulus bounds
        let inp = inputs(&hops, t.clone(), n, &y, &x, 1 + (case % 30) as u32);
        let c = hop::centre(&inp).expect("budget");
        let digits = inp.digits;
        let (l, u) = hop::modulus_bounds(&c, digits);
        let modsq = &want.0 * &want.0 + &want.1 * &want.1;
        assert!(&l * &l <= modsq && modsq <= &u * &u, "case {case}: L^2 <= |P|^2 <= U^2");
        assert!(!l.is_negative());
        let ten = num_traits::pow(BigInt::from(10), digits as usize);
        assert!(&u - &l <= Q::new(BigInt::from(2), ten.clone()), "case {case}: U - L <= 2 * 10^-digits");
        assert_eq!(l.denom() * (ten.clone() / l.denom()), ten);
        let e = hop::enclosures(&c, digits);
        let zero = Q::zero();
        let one = Q::one();
        let amp = ((&l - &r).max(zero.clone()), (&u + &r).min(one.clone()));
        assert_eq!(e[0], (&want.0 - &r, &want.0 + &r));
        assert_eq!(e[1], (&want.1 - &r, &want.1 + &r));
        assert_eq!(e[2], amp.clone());
        assert_eq!(e[3], (&amp.0 * &amp.0, &amp.1 * &amp.1));
    }
    assert!(nonzero > 100, "only {nonzero} nonzero values");
    // the second comparison's digits
    assert_eq!(hop::second_digits(1), 12);
    assert_eq!(hop::second_digits(25), 60);
    assert_eq!(hop::second_digits(100), 210);
    assert_eq!(hop::second_digits(99), 208);
    assert_eq!(hop::second_digits(101), 210);
}

/// A copy of the recurrence of PROP-R written here from the Lean
/// definitions, with two switches for mutations: `plus` uses `x + z`
/// instead of `x − z`, `minus_i` uses `(−ia)^k` instead of `(ia)^k`.
#[allow(clippy::too_many_arguments)]
fn recurrence(c: &[(Vec<i64>, (i64, i64))], dd: i64, a: i64, b: i64, y: &[i64], x: &[i64], n: u32, plus: bool, minus_i: bool) -> (BigInt, BigInt) {
    use std::collections::HashMap;
    type G = (BigInt, BigInt);
    let gmul = |p: &G, q: &G| (&p.0 * &q.0 - &p.1 * &q.1, &p.0 * &q.1 + &p.1 * &q.0);
    let mut w: HashMap<Vec<i64>, G> = HashMap::new();
    w.insert(y.to_vec(), (BigInt::one(), BigInt::zero()));
    let mut big_a: G = if x == y { (BigInt::one(), BigInt::zero()) } else { (BigInt::zero(), BigInt::zero()) };
    let ia: G = (BigInt::zero(), BigInt::from(if minus_i { -a } else { a }));
    let mut power: G = (BigInt::one(), BigInt::zero());
    for k in 1..=n {
        // W_k(s) = Σ_z c(z) W_{k−1}(s − z): W_{k−1}(s') goes to s' + z
        let mut next: HashMap<Vec<i64>, G> = HashMap::new();
        for (s, v) in &w {
            for (z, cz) in c {
                let to: Vec<i64> = s.iter().zip(z).map(|(p, q)| if plus { p - q } else { p + q }).collect();
                let cz: G = (BigInt::from(cz.0), BigInt::from(cz.1));
                let add = gmul(&cz, v);
                let e = next.entry(to).or_insert((BigInt::zero(), BigInt::zero()));
                e.0 += add.0;
                e.1 += add.1;
            }
        }
        w = next;
        power = gmul(&power, &ia);
        let wx = w.get(x).cloned().unwrap_or((BigInt::zero(), BigInt::zero()));
        let s = BigInt::from(b * dd) * BigInt::from(k);
        let t = gmul(&power, &wx);
        big_a = (&big_a.0 * &s + t.0, &big_a.1 * &s + t.1);
    }
    big_a
}

#[test]
fn orientation_and_sign_controls() {
    let den = |b: i64, dd: i64, n: u32| -> BigInt {
        num_traits::pow(BigInt::from(b * dd), n as usize) * (1..=n).fold(BigInt::one(), |f, k| f * BigInt::from(k))
    };
    let as_c = |g: (BigInt, BigInt), den: &BigInt| -> C { (Q::new(g.0, den.clone()), Q::new(g.1, den.clone())) };
    // a complex one-directional hopping (no Hermitian hypothesis in PROP-R):
    // S = {+1}, h(1) = (1 + 2i)/3, t = -2/5, N = 4, y = 0, x = 3. Only
    // the k = 3 term reaches x = 3; an even number of steps would not see
    // the sign of (ia)^k ((ia)^2 = (-ia)^2), so the target is 3 steps away
    let one_way: Vec<(Vec<i64>, C)> = vec![(vec![1], (q(1, 3), q(2, 3)))];
    let c_int = vec![(vec![1], (1i64, 2i64))];
    let (dd, a, b, n) = (3i64, -2i64, 5i64, 4u32);
    let want = oracle(&one_way, &q(a, b), n, &[0], &[3]);
    assert!(!want.0.is_zero() && !want.1.is_zero(), "the control must be complex: {want:?}");
    let d = den(b, dd, n);
    assert_eq!(as_c(recurrence(&c_int, dd, a, b, &[0], &[3], n, false, false), &d), want);
    assert_ne!(as_c(recurrence(&c_int, dd, a, b, &[0], &[3], n, true, false), &d), want, "x + z must disagree");
    assert_ne!(as_c(recurrence(&c_int, dd, a, b, &[0], &[3], n, false, true), &d), want, "(-ia)^k must disagree");
    // the code under test, on the same input (its recurrence directly: the
    // input is not Hermitian, so it is not a certificate)
    let (code_d, code_c) = hop::gaussian_numerators(&[Hop {
        z: vec![1],
        re: q(1, 3),
        im: q(2, 3),
    }]);
    assert_eq!(code_d, BigInt::from(3));
    let got = hop::taylor_numerator(&code_c, &code_d, &BigInt::from(a), &BigInt::from(b), &vec![0], &vec![3], n, None)
        .expect("budget");
    assert_eq!(as_c((got.re, got.im), &d), want);
    // the Hermitian complex control h(1) = i, h(-1) = -i at sites an odd
    // distance from y (at an even distance the mirrored walk of x + z gives
    // the same value: P(2) = P(-2) = t^2/2 for N = 2)
    let h = hermitian_i();
    let c_h = vec![(vec![1], (0i64, 1i64)), (vec![-1], (0i64, -1i64))];
    assert_eq!(
        as_c(recurrence(&c_h, 1, a, b, &[0], &[-2], 2, true, false), &den(b, 1, 2)),
        oracle(&h, &q(a, b), 2, &[0], &[-2]),
        "the even-distance blind spot of the orientation control"
    );
    for (x, n) in [(1i64, 1u32), (1, 3), (-1, 4), (3, 5)] {
        let want = oracle(&h, &q(a, b), n, &[0], &[x]);
        let d = den(b, 1, n);
        assert_eq!(as_c(recurrence(&c_h, 1, a, b, &[0], &[x], n, false, false), &d), want);
        assert_ne!(as_c(recurrence(&c_h, 1, a, b, &[0], &[x], n, true, false), &d), want, "x + z, x = {x}, N = {n}");
        assert_ne!(as_c(recurrence(&c_h, 1, a, b, &[0], &[x], n, false, true), &d), want, "(-ia)^k, x = {x}, N = {n}");
        assert_eq!(code(&h, &q(a, b), n, &[0], &[x]).0, want);
    }
}

#[test]
fn the_budget_and_the_envelope() {
    // the reachable set and its budget
    let line: Vec<Vec<i64>> = vec![vec![1], vec![-1]];
    assert_eq!(hop::reach_within_budget(&line, &vec![0], 10).expect("small"), 21);
    assert_eq!(hop::reach_within_budget(&[], &vec![0], 256).expect("no hops"), 1);
    assert_eq!(hop::reach_within_budget(&[vec![]], &vec![], 256).expect("d = 0"), 1);
    // 10^4 sites, 64 hops, N = 64 is within the budget exactly
    assert_eq!(hop::SITE_WORK_BUDGET, 10_000 * 64 * 64);
    let four: Vec<Vec<i64>> = (0..4)
        .flat_map(|j| {
            [1i64, -1].map(|s| {
                let mut z = vec![0i64; 4];
                z[j] = s;
                z
            })
        })
        .collect();
    assert!(hop::reach_within_budget(&four, &vec![0; 4], 256).is_err());
    // the size estimate: 32 pairs of coefficients with distinct 99-digit
    // denominators (D has thousands of digits) and N = 256
    let hops: Vec<Hop> = (1..=32i64)
        .flat_map(|k| {
            let h = Q::new(BigInt::one(), num_traits::pow(BigInt::from(10), 98) + k);
            [
                Hop {
                    z: vec![k],
                    re: h.clone(),
                    im: Q::zero(),
                },
                Hop {
                    z: vec![-k],
                    re: h,
                    im: Q::zero(),
                },
            ]
        })
        .collect();
    let inp = HopInputs {
        hops,
        t: q(1, 1),
        degree: 256,
        source: vec![0],
        target: vec![0],
        digits: 5,
    };
    let start = std::time::Instant::now();
    assert!(matches!(hop::centre(&inp), Err(crate::num::CalcError::Budget(_))));
    assert!(start.elapsed() < std::time::Duration::from_secs(5), "{:?}", start.elapsed());
}

/// Revision 2 of section 8, item 5: outward rounding to `digits` decimal
/// places, written as an integer or a finite decimal.
#[test]
fn decimal_outward_rounding() {
    let cases: Vec<(Q, u32, bool, &str)> = vec![
        (q(1, 3), 2, false, "0.33"),
        (q(1, 3), 2, true, "0.34"),
        (q(-1, 3), 2, false, "-0.34"),
        (q(-1, 3), 2, true, "-0.33"),
        (q(2, 1), 5, false, "2"),
        (q(2, 1), 5, true, "2"),
        (q(-5, 2), 0, false, "-3"),
        (q(-5, 2), 0, true, "-2"),
        (q(1, 8), 3, true, "0.125"),
        (q(1, 8), 5, false, "0.125"),
        (q(-1, 1000), 2, false, "-0.01"),
        (q(-1, 1000), 2, true, "0"),
        (q(1, 1000), 2, false, "0"),
        (Q::zero(), 7, true, "0"),
        (q(12345, 100), 1, false, "123.4"),
        (q(-12345, 100), 1, false, "-123.5"),
        (q(199, 100), 1, true, "2"),
    ];
    for (x, g, up, want) in cases {
        assert_eq!(hop::decimal_outward(&x, g, up), want, "{x} at {g} places, up {up}");
    }
    // 100 places of a tiny positive number, upwards
    let tiny = Q::new(BigInt::one(), num_traits::pow(BigInt::from(10), 200));
    assert_eq!(hop::decimal_outward(&tiny, 100, true), format!("0.{}1", "0".repeat(99)));
    assert_eq!(hop::decimal_outward(&tiny, 100, false), "0");
    // every written value is a numeral of the contract and rounds outward
    let mut g = Lcg(7);
    for _ in 0..500 {
        let x = Q::new(BigInt::from(g.range(-100_000, 100_000)), BigInt::from(g.range(1, 9_999)));
        let places = g.range(0, 6) as u32;
        let scale = Q::from_integer(num_traits::pow(BigInt::from(10), places as usize));
        for up in [false, true] {
            let s = hop::decimal_outward(&x, places, up);
            let n = crate::num::read_numeral(&s).expect("a numeral of the contract");
            let v = n.value.expect("value");
            assert!(if up { v >= x } else { v <= x }, "{x} -> {s}");
            assert!((&v - &x).abs() < Q::one() / &scale, "{x} -> {s}");
            assert!((&v * &scale).is_integer());
        }
    }
}

/// 64 entries with 17-digit, pairwise distinct denominators, offsets
/// +-1..+-32: D has about 64 * 54 bits. Far outside the envelope of item 4'.
fn distinct_denominator_line(n: u32) -> HopInputs {
    let hops: Vec<Hop> = (1..=32i64)
        .flat_map(|k| {
            let re = Q::new(BigInt::one(), BigInt::from(10_000_000_000_000_001i64 + 4 * k));
            let im = Q::new(BigInt::one(), BigInt::from(10_000_000_000_000_003i64 + 4 * k));
            [
                Hop {
                    z: vec![k],
                    re: re.clone(),
                    im: im.clone(),
                },
                Hop {
                    z: vec![-k],
                    re,
                    im: -im,
                },
            ]
        })
        .collect();
    HopInputs {
        hops,
        t: q(-123_456_789, 98_765),
        degree: n,
        source: vec![0],
        target: vec![0],
        digits: 30,
    }
}

/// A corner of the envelope of item 4': 16 entries (offsets +-1..+-7 and
/// +-31 in d = 1), N = 32, the reachable set just below 2000 sites, D just
/// below 10^6 (lcm of 999 and 1001, coprime: 999999), coefficient numerators
/// of modulus up to 10^6, and t = -10^6/999999 in lowest terms.
fn envelope_corner() -> HopInputs {
    let offsets = [1i64, 2, 3, 4, 5, 6, 7, 31];
    let hops: Vec<Hop> = offsets
        .iter()
        .enumerate()
        .flat_map(|(j, &k)| {
            let re = Q::new(BigInt::from(1_000_000 - 7 * j as i64), BigInt::from(999));
            let im = Q::new(BigInt::from(-1_000_000 + 11 * j as i64), BigInt::from(1001));
            [
                Hop {
                    z: vec![k],
                    re: re.clone(),
                    im: im.clone(),
                },
                Hop {
                    z: vec![-k],
                    re,
                    im: -im,
                },
            ]
        })
        .collect();
    HopInputs {
        hops,
        t: q(-1_000_000, 999_999),
        degree: 32,
        source: vec![0],
        target: vec![3],
        digits: 100,
    }
}

/// Revision 2 of section 8, item 4' (the lead's correction of item 4): an
/// input of the conformance envelope is decided by exact arithmetic, no
/// budget of this checker refusing it; just beyond any one of its bounds
/// the input is outside, and there the budgets apply (here: refused at
/// once, before the recurrence).
#[test]
fn the_envelope_of_item_4_prime() {
    let corner = envelope_corner();
    let offsets: Vec<Vec<i64>> = corner.hops.iter().map(|h| h.z.clone()).collect();
    let reach = hop::reach_within_budget(&offsets, &corner.source, 32).expect("sites");
    assert!((1900..=2000).contains(&reach), "{reach} sites");
    let (d, _) = hop::gaussian_numerators(&corner.hops);
    assert_eq!(d, BigInt::from(999_999));
    assert!(hop::in_envelope(&corner, reach, &d));
    let adm = hop::admit(&corner).expect("admitted");
    assert!(adm.envelope);
    // decided exactly, and in agreement with the oracle
    let start = std::time::Instant::now();
    let c = hop::centre(&corner).expect("decided");
    let elapsed = start.elapsed();
    let hops: Vec<(Vec<i64>, C)> = corner.hops.iter().map(|h| (h.z.clone(), (h.re.clone(), h.im.clone()))).collect();
    let start = std::time::Instant::now();
    assert_eq!((c.re(), c.im()), oracle(&hops, &corner.t, 32, &[0], &[3]));
    eprintln!("the corner of item 4': {reach} sites, centre in {elapsed:?}, oracle in {:?}", start.elapsed());
    // one bound at a time just beyond the envelope
    let beyond = |f: &dyn Fn(&mut HopInputs)| {
        let mut i = envelope_corner();
        f(&mut i);
        let offsets: Vec<Vec<i64>> = i.hops.iter().map(|h| h.z.clone()).collect();
        let reach = hop::reach_within_budget(&offsets, &i.source, i.degree).expect("sites");
        let (d, _) = hop::gaussian_numerators(&i.hops);
        hop::in_envelope(&i, reach, &d)
    };
    assert!(beyond(&|_| {}));
    assert!(!beyond(&|i| i.degree = 33), "N = 33");
    assert!(!beyond(&|i| i.hops.push(Hop { z: vec![0], re: q(1, 1), im: Q::zero() })), "17 entries");
    assert!(!beyond(&|i| {
        // offset 32 instead of 31: the reachable set grows beyond 2000 sites
        for h in &mut i.hops {
            if h.z[0].abs() == 31 {
                h.z[0] = 33 * h.z[0].signum();
            }
        }
    }), "more than 2000 sites");
    assert!(!beyond(&|i| i.t = q(-1_000_001, 999_999)), "a time numerator above 10^6");
    assert!(!beyond(&|i| i.t = q(1, 1_000_001)), "a time denominator above 10^6");
    assert!(beyond(&|i| i.t = q(1_000_000, 1)), "a time numerator of 10^6");
    assert!(!beyond(&|i| i.hops[0].re = q(1_000_001, 999)), "a coefficient numerator above 10^6");
    assert!(!beyond(&|i| i.hops[3].im = q(-1_000_001, 1001)), "a coefficient numerator below -10^6");
    assert!(!beyond(&|i| {
        // two coprime denominators whose lcm is above 10^6
        i.hops[0].re = q(1, 1009);
        i.hops[1].re = q(1, 1009);
    }), "D above 10^6");
    assert!(beyond(&|i| {
        // a denominator of 10^6 whose lcm with the rest stays at most 10^6
        for h in &mut i.hops {
            h.re = q(1, 1_000_000);
            h.im = Q::zero();
        }
    }), "D = 10^6");
    // far beyond (64 entries, distinct 17-digit denominators, N = 64): the
    // budgets refuse it at once, before any arithmetic
    let start = std::time::Instant::now();
    let err = hop::admit(&distinct_denominator_line(64)).err().expect("outside the envelope");
    assert!(matches!(err, crate::num::CalcError::Budget(_)), "{err:?}");
    assert!(start.elapsed() < std::time::Duration::from_secs(2), "{:?}", start.elapsed());
}

/// Revision 2 of section 8, item 8: any common denominator gives the same
/// P (and r does not involve D); the code uses the least common multiple
/// of the reduced denominators.
#[test]
fn any_common_denominator_gives_the_same_centre() {
    let hops = vec![
        Hop {
            z: vec![1],
            re: q(1, 6),
            im: q(1, 4),
        },
        Hop {
            z: vec![-1],
            re: q(2, 12),
            im: q(-3, 12),
        },
        Hop {
            z: vec![0],
            re: q(-5, 9),
            im: Q::zero(),
        },
    ];
    let (d, c) = hop::gaussian_numerators(&hops);
    assert_eq!(d, BigInt::from(36), "lcm(6, 4, 9) of the reduced denominators");
    let (a, b) = (BigInt::from(-7), BigInt::from(3));
    let n = 6u32;
    let den = |dd: &BigInt| num_traits::pow(&b * dd, n as usize) * (1..=n).fold(BigInt::one(), |f, k| f * BigInt::from(k));
    let p = |dd: &BigInt, c: &[(Vec<i64>, hop::G)]| {
        let g = hop::taylor_numerator(c, dd, &a, &b, &vec![0], &vec![2], n, None).expect("small");
        (Q::new(g.re, den(dd)), Q::new(g.im, den(dd)))
    };
    let base = p(&d, &c);
    for m in [2i64, 5, 36] {
        let dd = &d * BigInt::from(m);
        let cc: Vec<(Vec<i64>, hop::G)> = c.iter().map(|(z, g)| (z.clone(), g.scale(&BigInt::from(m)))).collect();
        assert_eq!(p(&dd, &cc), base, "D * {m}");
    }
    let as_c: Vec<(Vec<i64>, C)> = hops.iter().map(|h| (h.z.clone(), (h.re.clone(), h.im.clone()))).collect();
    assert_eq!(base, oracle(&as_c, &q(-7, 3), n, &[0], &[2]));
}
