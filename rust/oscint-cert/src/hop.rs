// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! The checker's enclosure for the kind `hop-entry` (contract 0.2, section
//! 8), in exact arithmetic on Gaussian integers (pairs of `BigInt`) and
//! rationals, following the frozen Lean definitions of statement HOP-E
//! (`OscInt/Statements/FiniteRangePropagation.lean`):
//!
//! * `gaussWalk`: `W_0 = δ_y`, `W_k(x) = Σ_{z ∈ S} c(z) W_{k−1}(x − z)`;
//! * `gaussTaylorNum`: `A_0 = δ_y`, `A_k = (b D k) A_{k−1} + (i a)^k W_k`;
//! * `P = A_N(x) / ((b D)^N N!)`;
//! * `gaussMass`: `M' = Σ_{z ∈ S} (|Re c(z)| + |Im c(z)|) / D`, and
//!   `hopRadius`: `r = (|a/b| M')^{N+1} / (N+1)!`.
//!
//! `D` is the least common multiple of the denominators of every `re` and
//! `im` (1 without hops), `c(z) = D h(z)`, and `t = a/b` in lowest terms
//! with `b > 0`. No floating point.
//!
//! Statement HOP-E is frozen and proved in Lean; the kind stays gated
//! (`crate::HOP_ENTRY_GATE`). This module computes the numbers the
//! statement talks about; its own correctness is tested, not proved.

use crate::num::{CalcError, Res};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::{HashMap, HashSet};

/// A site or an offset of ℤ^d (d ≤ 4; coordinates bounded by the input
/// limits, so that every site reached fits an `i64`).
pub(crate) type Site = Vec<i64>;

/// One entry of the hop list: offset `z` and coefficient `h(z) = re + i im`.
#[derive(Debug, Clone)]
pub(crate) struct Hop {
    pub(crate) z: Site,
    pub(crate) re: BigRational,
    pub(crate) im: BigRational,
}

/// The inputs of a `hop-entry` certificate after validation (rules 1 and 2).
#[derive(Debug, Clone)]
pub(crate) struct HopInputs {
    pub(crate) hops: Vec<Hop>,
    pub(crate) t: BigRational,
    pub(crate) degree: u32,
    pub(crate) source: Site,
    pub(crate) target: Site,
    pub(crate) digits: u32,
}

/// The conformance envelope of section 8 (revision 2, item 4', the lead's
/// correction of item 4): every input with at most 16 entries, N ≤ 32, at
/// most 2000 sites in `R_N(y)`, and with `D` (the lcm of the reduced
/// coefficient denominators), the reduced time's numerator and denominator
/// and every reduced coefficient numerator at most 10^6 in modulus, is
/// decided by exact arithmetic: no budget of this checker but the site
/// budget (which the envelope satisfies) applies to it. Beyond the envelope
/// the budgets below may answer UNRESOLVED (rule 2).
pub(crate) const ENVELOPE_ENTRIES: usize = 16;
pub(crate) const ENVELOPE_DEGREE: u32 = 32;
pub(crate) const ENVELOPE_SITES: usize = 2000;
pub(crate) const ENVELOPE_BOUND: i64 = 1_000_000;

/// The work budget of the recurrence (contract 0.2, section 8: "the number
/// of sites times hops times N"): `|R_N(y)| · max(1, |S|) · max(1, N)`. The
/// conformance envelope of item 4' (at most 2000 reachable sites, N ≤ 32, at
/// most 16 entries: at most 1 024 000) is within it, so it applies to every
/// input. (The value was set for the withdrawn first envelope, 10^4 sites,
/// N ≤ 64 and 64 hops, and is unchanged.)
pub(crate) const SITE_WORK_BUDGET: u64 = 10_000 * 64 * 64;

/// A budget of this checker on the size of the numbers, outside the
/// conformance envelope only: every integer the computation builds is
/// estimated beforehand from the bit lengths of the inputs, and an estimate
/// above this many bits is UNRESOLVED (rule 2).
pub(crate) const MAX_NUMBER_BITS: u64 = 1 << 20;

/// A budget on the arithmetic of the recurrence, outside the conformance
/// envelope only, in products of 64-bit limbs (each Gaussian product of the
/// recurrence counts the product of the limb lengths of its factors, at
/// least 1). It is estimated before the recurrence starts, from the sizes
/// of the reachable sets, and counted again while it runs.
pub(crate) const LIMB_WORK_BUDGET: u64 = 4_000_000_000;

/// A Gaussian integer `re + i im`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct G {
    pub(crate) re: BigInt,
    pub(crate) im: BigInt,
}

impl G {
    pub(crate) fn zero() -> G {
        G {
            re: BigInt::zero(),
            im: BigInt::zero(),
        }
    }
    pub(crate) fn one() -> G {
        G {
            re: BigInt::one(),
            im: BigInt::zero(),
        }
    }
    pub(crate) fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }
    pub(crate) fn mul(&self, o: &G) -> G {
        G {
            re: &self.re * &o.re - &self.im * &o.im,
            im: &self.re * &o.im + &self.im * &o.re,
        }
    }
    pub(crate) fn add_assign(&mut self, o: &G) {
        self.re += &o.re;
        self.im += &o.im;
    }
    pub(crate) fn scale(&self, k: &BigInt) -> G {
        G {
            re: &self.re * k,
            im: &self.im * k,
        }
    }
    fn limbs(&self) -> u64 {
        self.re.bits().max(self.im.bits()) / 64 + 1
    }
}

fn add_site(s: &[i64], z: &[i64]) -> Site {
    s.iter().zip(z).map(|(a, b)| a + b).collect()
}

/// `D`, the least common multiple of the denominators of every `re` and
/// `im` (1 without hops), and `c(z) = D h(z)`.
pub(crate) fn gaussian_numerators(hops: &[Hop]) -> (BigInt, Vec<(Site, G)>) {
    let mut d = BigInt::one();
    for h in hops {
        d = d.lcm(h.re.denom());
        d = d.lcm(h.im.denom());
    }
    let to_int = |q: &BigRational| -> BigInt { (q * BigRational::from_integer(d.clone())).to_integer() };
    let c = hops
        .iter()
        .map(|h| {
            (
                h.z.clone(),
                G {
                    re: to_int(&h.re),
                    im: to_int(&h.im),
                },
            )
        })
        .collect();
    (d, c)
}

/// The size of `R_N(y)` (`hopReach`: `R_0 = {y}`, `R_{k+1} = R_k ∪ (R_k + S)`),
/// or a budget error as soon as `|R_k| · max(1, |S|) · max(1, N)` exceeds
/// [`SITE_WORK_BUDGET`].
#[cfg(test)]
pub(crate) fn reach_within_budget(offsets: &[Site], y: &Site, n: u32) -> Res<usize> {
    reach_sizes(offsets, y, n).map(|sizes| sizes.last().copied().unwrap_or(1))
}

/// The sizes `|R_0(y)|, …, |R_N(y)|` (the last repeated once the set stops
/// growing), within [`SITE_WORK_BUDGET`] as [`reach_within_budget`].
pub(crate) fn reach_sizes(offsets: &[Site], y: &Site, n: u32) -> Res<Vec<usize>> {
    let factor = (offsets.len().max(1) as u64) * u64::from(n.max(1));
    let mut reach: HashSet<Site> = HashSet::new();
    reach.insert(y.clone());
    let mut frontier: Vec<Site> = vec![y.clone()];
    let mut sizes = vec![1usize];
    for _ in 0..n {
        let mut next = Vec::new();
        for s in &frontier {
            for z in offsets {
                let t = add_site(s, z);
                if !reach.contains(&t) {
                    reach.insert(t.clone());
                    next.push(t);
                    if reach.len() as u64 * factor > SITE_WORK_BUDGET {
                        return Err(CalcError::Budget(format!(
                            "more than {} reachable sites for {} hops and N = {n} (the budget of sites times hops times N is {SITE_WORK_BUDGET})",
                            SITE_WORK_BUDGET / factor,
                            offsets.len()
                        )));
                    }
                }
            }
        }
        sizes.push(reach.len());
        if next.is_empty() {
            sizes.resize(n as usize + 1, reach.len());
            break;
        }
        frontier = next;
    }
    Ok(sizes)
}

/// `gaussWalk` and `gaussTaylorNum` at the target: returns `A_N(x)`. The
/// walk numerators are kept on their support (zero values dropped);
/// `W_k(s) = Σ_z c(z) W_{k−1}(s − z)` is accumulated by sending each
/// `W_{k−1}(s')` to `s' + z`, the same sum.
/// `limb_budget` is [`LIMB_WORK_BUDGET`] outside the conformance envelope
/// and `None` inside it.
#[allow(clippy::too_many_arguments)]
pub(crate) fn taylor_numerator(
    c: &[(Site, G)],
    d_den: &BigInt,
    a: &BigInt,
    b: &BigInt,
    y: &Site,
    x: &Site,
    n: u32,
    limb_budget: Option<u64>,
) -> Res<G> {
    let delta = |s: &Site| if s == y { G::one() } else { G::zero() };
    let mut w: HashMap<Site, G> = HashMap::new();
    w.insert(y.clone(), G::one());
    let mut big_a = delta(x);
    let ia = G {
        re: BigInt::zero(),
        im: a.clone(),
    };
    let mut ia_k = G::one();
    let c_limbs = c.iter().map(|(_, g)| g.limbs()).max().unwrap_or(1);
    let mut work: u64 = 0;
    let bd = b * d_den;
    for k in 1..=n {
        let w_limbs = w.values().map(G::limbs).max().unwrap_or(1);
        work = work.saturating_add((w.len() as u64) * (c.len() as u64) * w_limbs * c_limbs);
        if let Some(budget) = limb_budget {
            if work > budget {
                return Err(CalcError::Budget(format!(
                    "the arithmetic of the recurrence exceeds {budget} limb products at step {k}"
                )));
            }
        }
        let mut next: HashMap<Site, G> = HashMap::new();
        for (s, ws) in &w {
            for (z, cz) in c {
                if cz.is_zero() {
                    continue;
                }
                next.entry(add_site(s, z)).or_insert_with(G::zero).add_assign(&cz.mul(ws));
            }
        }
        next.retain(|_, g| !g.is_zero());
        w = next;
        ia_k = ia_k.mul(&ia);
        let wk_x = w.get(x).cloned().unwrap_or_else(G::zero);
        let mut a_k = big_a.scale(&(&bd * BigInt::from(k)));
        a_k.add_assign(&ia_k.mul(&wk_x));
        big_a = a_k;
    }
    Ok(big_a)
}

/// The centre `P` (as `A_N(x)` over the positive integer `(bD)^N N!`) and
/// the radius `r` of HOP-E, exactly.
#[derive(Debug, Clone)]
pub(crate) struct Centre {
    pub(crate) numerator: G,
    pub(crate) denominator: BigInt,
    pub(crate) radius: BigRational,
}

impl Centre {
    pub(crate) fn re(&self) -> BigRational {
        BigRational::new(self.numerator.re.clone(), self.denominator.clone())
    }
    pub(crate) fn im(&self) -> BigRational {
        BigRational::new(self.numerator.im.clone(), self.denominator.clone())
    }
}

fn factorial(n: u32) -> BigInt {
    (1..=n).fold(BigInt::one(), |acc, k| acc * BigInt::from(k))
}

fn bits_of(q: &BigRational) -> u64 {
    q.numer().bits() + q.denom().bits()
}

/// Whether the inputs are in the conformance envelope (revision 2 of
/// section 8, item 4'), given the size of `R_N(y)` and `D`.
pub(crate) fn in_envelope(inp: &HopInputs, reach: usize, d_den: &BigInt) -> bool {
    let bound = BigInt::from(ENVELOPE_BOUND);
    let small = |x: &BigInt| x.abs() <= bound;
    inp.hops.len() <= ENVELOPE_ENTRIES
        && inp.degree <= ENVELOPE_DEGREE
        && reach <= ENVELOPE_SITES
        && small(d_den)
        && small(inp.t.numer())
        && small(inp.t.denom())
        && inp.hops.iter().all(|h| small(h.re.numer()) && small(h.im.numer()))
}

/// The centre and radius for validated inputs. Inside the conformance
/// envelope no budget but the site budget (which the envelope satisfies)
/// applies; outside it, the size and limb budgets as well.
pub(crate) fn centre(inp: &HopInputs) -> Res<Centre> {
    let adm = admit(inp)?;
    let n = inp.degree;
    let limb_budget = (!adm.envelope).then_some(LIMB_WORK_BUDGET);
    let numerator = taylor_numerator(&adm.c, &adm.d_den, &adm.a, &adm.b, &inp.source, &inp.target, n, limb_budget)?;
    let denominator = num_traits::pow(&adm.b * &adm.d_den, n as usize) * factorial(n);
    let radius = num_traits::pow(adm.base, (n + 1) as usize) / BigRational::from_integer(factorial(n + 1));
    Ok(Centre {
        numerator,
        denominator,
        radius,
    })
}

/// What [`admit`] found: the numbers the recurrence starts from and
/// whether the inputs are in the conformance envelope.
pub(crate) struct Admission {
    pub(crate) envelope: bool,
    pub(crate) d_den: BigInt,
    pub(crate) c: Vec<(Site, G)>,
    pub(crate) a: BigInt,
    pub(crate) b: BigInt,
    /// `|t| M'`, the base of the radius
    pub(crate) base: BigRational,
}

/// Every budget decision made before the arithmetic: the site budget (for
/// every input), and outside the conformance envelope the size estimates
/// and the estimated limb work. A budget error is UNRESOLVED (rule 2).
pub(crate) fn admit(inp: &HopInputs) -> Res<Admission> {
    let n = inp.degree;
    let offsets: Vec<Site> = inp.hops.iter().map(|h| h.z.clone()).collect();
    let sizes = reach_sizes(&offsets, &inp.source, n)?;
    let (d_den, c) = gaussian_numerators(&inp.hops);
    let envelope = in_envelope(inp, sizes.last().copied().unwrap_or(1), &d_den);
    let a = inp.t.numer().clone();
    let b = inp.t.denom().clone();
    // M' = Σ (|re| + |im|), and the base |t| M' of the radius
    let mass = inp
        .hops
        .iter()
        .fold(BigRational::zero(), |acc, h| acc + h.re.abs() + h.im.abs());
    let base = inp.t.abs() * &mass;
    if !envelope {
        // estimates of the sizes, before anything large is built
        let nn = u64::from(n) + 1;
        let fact_bits = nn * (64 - u64::from(n + 1).leading_zeros() as u64);
        let c_bits = c.iter().map(|(_, g)| g.re.bits().max(g.im.bits())).max().unwrap_or(0);
        let hop_bits = 64 - (c.len() as u64 + 1).leading_zeros() as u64;
        let estimates = [
            ("the radius", nn * bits_of(&base) + fact_bits),
            ("the denominator of the centre", nn * (b.bits() + d_den.bits()) + fact_bits),
            (
                "the numerator of the centre",
                nn * (c_bits + hop_bits + a.bits() + b.bits() + d_den.bits() + 2) + fact_bits,
            ),
        ];
        for (what, bits) in estimates {
            if bits > MAX_NUMBER_BITS {
                return Err(CalcError::Budget(format!(
                    "{what} would need about {bits} bits (at most {MAX_NUMBER_BITS} outside the conformance envelope)"
                )));
            }
        }
        // the limb work: step k multiplies at most |R_{k-1}| · |S| numbers
        // of at most (k-1)(c + hops) bits by numbers of c bits
        let c_limbs = c_bits / 64 + 1;
        let estimate = (1..=u64::from(n)).fold(0u64, |acc, k| {
            let w_limbs = (k - 1) * (c_bits + hop_bits) / 64 + 1;
            let sites = sizes[(k - 1) as usize] as u64;
            acc.saturating_add(sites * c.len() as u64 * w_limbs * c_limbs)
        });
        if estimate > LIMB_WORK_BUDGET {
            return Err(CalcError::Budget(format!(
                "the arithmetic of the recurrence would need about {estimate} limb products (at most {LIMB_WORK_BUDGET} outside the conformance envelope)"
            )));
        }
    }
    Ok(Admission {
        envelope,
        d_den,
        c,
        a,
        b,
        base,
    })
}

/// `L ≤ |P| ≤ U` with `L = l/10^g`, `U = u/10^g`, `l = floor(10^g |P|)`,
/// `u = ceil(10^g |P|)` (so `U − L ≤ 10^(−g)`, within the `2·10^(−g)` of
/// section 8), by the integer square root of
/// `floor(10^(2g) |A|^2 / den^2)` (`floor(sqrt(y)) = isqrt(floor(y))` for
/// `y ≥ 0`); `u = l` exactly when `10^g |P|` is an integer.
pub(crate) fn modulus_bounds(c: &Centre, g: u32) -> (BigRational, BigRational) {
    let s = &c.numerator.re * &c.numerator.re + &c.numerator.im * &c.numerator.im;
    let scale = num_traits::pow(BigInt::from(10), g as usize);
    let x = &s * &scale * &scale;
    let den2 = &c.denominator * &c.denominator;
    let l = (&x / &den2).sqrt();
    let u = if &l * &l * &den2 == x { l.clone() } else { &l + 1 };
    (
        BigRational::new(l, scale.clone()),
        BigRational::new(u, scale),
    )
}

/// The four enclosures of section 8, in the order `re`, `im`, `amplitude`,
/// `probability`, with the modulus at `g` digits.
pub(crate) fn enclosures(c: &Centre, g: u32) -> [(BigRational, BigRational); 4] {
    let r = &c.radius;
    let (re, im) = (c.re(), c.im());
    let (l, u) = modulus_bounds(c, g);
    let zero = BigRational::zero();
    let one = BigRational::one();
    let amp_lo = (&l - r).max(zero.clone());
    let amp_hi = (&u + r).min(one);
    [
        (&re - r, &re + r),
        (&im - r, &im + r),
        (amp_lo.clone(), amp_hi.clone()),
        (&amp_lo * &amp_lo, &amp_hi * &amp_hi),
    ]
}

/// `x` rounded outward to `g` decimal places (revision 2 of section 8,
/// item 5): down for a lower end, up for an upper end, to a multiple of
/// `10^(−g)`, written as an integer when that multiple is an integer and
/// otherwise as a finite decimal without trailing zeros. A numeral of the
/// contract (section 2 of rev 3).
pub(crate) fn decimal_outward(x: &BigRational, g: u32, up: bool) -> String {
    let scale = num_traits::pow(BigInt::from(10), g as usize);
    let scaled = x * BigRational::from_integer(scale.clone());
    let m = if up { scaled.ceil() } else { scaled.floor() }.to_integer();
    let (q, r) = m.abs().div_rem(&scale);
    let sign = if m.is_negative() { "-" } else { "" };
    if r.is_zero() {
        return format!("{sign}{q}");
    }
    let mut frac = format!("{:0>width$}", r.to_string(), width = g as usize);
    while frac.ends_with('0') {
        frac.pop();
    }
    format!("{sign}{q}.{frac}")
}

/// The digits of the second comparison (section 8): `2·digits + 10`,
/// capped at 210.
pub(crate) fn second_digits(digits: u32) -> u32 {
    (2 * digits + 10).min(210)
}
