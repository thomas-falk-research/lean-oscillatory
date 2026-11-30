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
/// decided by exact arithmetic: no budget of this checker applies to it
/// (the site budget is evaluated only outside it). Beyond the envelope the
/// budgets below may answer UNRESOLVED (rule 2).
pub(crate) const ENVELOPE_ENTRIES: usize = 16;
pub(crate) const ENVELOPE_DEGREE: u32 = 32;
pub(crate) const ENVELOPE_SITES: usize = 2000;
pub(crate) const ENVELOPE_BOUND: i64 = 1_000_000;

/// The site budget (contract 0.2, section 8: "the number of sites times
/// hops times N"), evaluated outside the conformance envelope only, before
/// anything else is built: `ρ_{⌊N/2⌋} · max(1, |S|) · max(1, N)`, with
/// `ρ_j` the number of sites within `j` live hops of the target, the largest
/// set the target-cone recurrence holds (ADOPT-R22; 0.5.0 before it used
/// `|R_k(y)|` of the direct recurrence for every input). Every input of the
/// envelope of item 4' would be within it (at most 2000 · 16 · 32 =
/// 1 024 000). (The value was set for the withdrawn first envelope, 10^4
/// sites, N ≤ 64 and 64 hops, and is unchanged; Python's is 2 · 10^7.)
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
/// growing), within [`SITE_WORK_BUDGET`] as [`reach_within_budget`]. Since
/// the ADOPT-R22 proposal the admission uses [`reach_capped`] (the
/// envelope) and [`cone_distances`] (the budget) instead.
#[cfg_attr(not(test), allow(dead_code))]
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

/// `min(|R_N(y)|, cap + 1)` (`hopReach` of every offset, also of those with
/// coefficient 0), by a frontier search that stops as soon as it holds more
/// than `cap` sites: the envelope's condition `|R_N(y)| ≤ 2000` with
/// `cap = 2000` costs at most `2001 · |S|` site additions.
pub(crate) fn reach_capped(offsets: &[Site], y: &Site, n: u32, cap: usize) -> usize {
    let mut reach: HashSet<Site> = HashSet::new();
    reach.insert(y.clone());
    if reach.len() > cap {
        return cap + 1;
    }
    let mut frontier: Vec<Site> = vec![y.clone()];
    for _ in 0..n {
        let mut next = Vec::new();
        for s in &frontier {
            for z in offsets {
                let t = add_site(s, z);
                if !reach.contains(&t) {
                    reach.insert(t.clone());
                    if reach.len() > cap {
                        return cap + 1;
                    }
                    next.push(t);
                }
            }
        }
        if next.is_empty() {
            break;
        }
        frontier = next;
    }
    reach.len()
}

/// The target cone (ADOPT-R22 proposal, outside the conformance envelope
/// only). With `S*` the offsets of the entries with `c(z) ≠ 0`, `R*_j` their
/// `hopReach` and `T_k = x − R*_{N−k}(0)` (the sites from which the target
/// is reachable in `N − k` live hops), by induction on `k`: for `t ∈ T_k`
/// and `z ∈ S*`, `t − z ∈ T_{k−1}` (`x − t + z ∈ R*_{N−k}(0) + S* ⊆
/// R*_{N−k+1}(0)`), so `W_k` on `T_k` is formed exactly, by the same sums,
/// from `W_{k−1}` on `T_{k−1}`; and `x ∈ T_k` for every `k`, so the values
/// `W_k(x)` are those of the full walk. No property of `H` is used (not the
/// Hermitian condition, not an adjoint identity).
///
/// Returns `{t: j}` for the sites `t = x − (a sum of j live offsets)`,
/// `j ≤ depth` the least such, and the sizes `ρ_0, …, ρ_depth`
/// (`ρ_j = |R*_j(0)|`, the same from `x` or `y`); `None` as soon as more than
/// `cap` sites are held.
pub(crate) fn cone_distances(
    c: &[(Site, G)],
    x: &Site,
    depth: u32,
    cap: usize,
) -> Option<(HashMap<Site, u32>, Vec<usize>)> {
    let mut neg: Vec<Site> = Vec::new();
    for (z, cz) in c {
        if !cz.is_zero() {
            let m: Site = z.iter().map(|v| -v).collect();
            if !neg.contains(&m) {
                neg.push(m);
            }
        }
    }
    let mut dist: HashMap<Site, u32> = HashMap::new();
    dist.insert(x.clone(), 0);
    if dist.len() > cap {
        return None;
    }
    let mut sizes = vec![1usize];
    let mut frontier: Vec<Site> = vec![x.clone()];
    for j in 1..=depth {
        let mut next = Vec::new();
        for s in &frontier {
            for z in &neg {
                let t = add_site(s, z);
                if !dist.contains_key(&t) {
                    dist.insert(t.clone(), j);
                    if dist.len() > cap {
                        return None;
                    }
                    next.push(t);
                }
            }
        }
        sizes.push(dist.len());
        if next.is_empty() {
            sizes.resize(depth as usize + 1, dist.len());
            break;
        }
        frontier = next;
    }
    Some((dist, sizes))
}

/// `A_N(x)` by the target-cone recurrence: the same Gaussian integer as
/// [`taylor_numerator`]. Steps with `N − k > ⌊N/2⌋` are those of
/// [`taylor_numerator`]; at a step with `N − k ≤ ⌊N/2⌋` the walk is kept
/// only on `T_k = {t : dist(t) ≤ N − k}` (`dist` from [`cone_distances`]
/// with depth `⌊N/2⌋`). Every map held has at most `ρ_{⌊N/2⌋}` keys: for
/// `k < N − ⌊N/2⌋` the keys are in `R*_k(y)`, `k ≤ ⌊N/2⌋`; afterwards in
/// `T_k`, of size `ρ_{N−k} ≤ ρ_{⌊N/2⌋}`. The limb products are counted as in
/// [`taylor_numerator`] and refused beyond `limb_budget`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn taylor_numerator_cone(
    c: &[(Site, G)],
    d_den: &BigInt,
    a: &BigInt,
    b: &BigInt,
    y: &Site,
    x: &Site,
    n: u32,
    dist: &HashMap<Site, u32>,
    limb_budget: u64,
) -> Res<G> {
    let mut w: HashMap<Site, G> = HashMap::new();
    w.insert(y.clone(), G::one());
    let mut big_a = if x == y { G::one() } else { G::zero() };
    let ia = G {
        re: BigInt::zero(),
        im: a.clone(),
    };
    let mut ia_k = G::one();
    let c_limbs = c.iter().map(|(_, g)| g.limbs()).max().unwrap_or(1);
    let mut work: u64 = 0;
    let bd = b * d_den;
    let h1 = n / 2;
    for k in 1..=n {
        let w_limbs = w.values().map(G::limbs).max().unwrap_or(1);
        work = work.saturating_add((w.len() as u64) * (c.len() as u64) * w_limbs * c_limbs);
        if work > limb_budget {
            return Err(CalcError::Budget(format!(
                "the arithmetic of the recurrence exceeds {limb_budget} limb products at step {k}"
            )));
        }
        let need = n - k;
        let mut next: HashMap<Site, G> = HashMap::new();
        for (s, ws) in &w {
            for (z, cz) in c {
                if cz.is_zero() {
                    continue;
                }
                let t = add_site(s, z);
                if need <= h1 {
                    match dist.get(&t) {
                        Some(&j) if j <= need => {}
                        _ => continue,
                    }
                }
                next.entry(t).or_insert_with(G::zero).add_assign(&cz.mul(ws));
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

/// The same `A_N(x)` as [`taylor_numerator`], from walks of half depth: an
/// identical-result backend, kept apart from the verdict path (which uses
/// [`taylor_numerator`]); the identity it rests on is not a frozen
/// statement of the repository. It has no budget of its own: one would be
/// set if the backend were ever used for a verdict.
///
/// The values `W_k(x)` come from [`split_walk_values`]; the recurrence
/// `A_0 = δ_y(x)`, `A_k = (b D k) A_{k−1} + (i a)^k W_k(x)` is that of
/// [`taylor_numerator`]. The hop list must be Hermitian (see
/// [`split_walk_values`]); otherwise an internal error.
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn taylor_numerator_split(
    c: &[(Site, G)],
    d_den: &BigInt,
    a: &BigInt,
    b: &BigInt,
    y: &Site,
    x: &Site,
    n: u32,
) -> Res<G> {
    let w_x = split_walk_values(c, y, x, n)?;
    let ia = G {
        re: BigInt::zero(),
        im: a.clone(),
    };
    let mut ia_k = G::one();
    let bd = b * d_den;
    // A_0 = W_0(x) = δ_y(x)
    let mut big_a = w_x[0].clone();
    for (k, wk_x) in (1..=n).zip(&w_x[1..]) {
        ia_k = ia_k.mul(&ia);
        let mut a_k = big_a.scale(&(&bd * BigInt::from(k)));
        a_k.add_assign(&ia_k.mul(wk_x));
        big_a = a_k;
    }
    Ok(big_a)
}

/// `W_0(x), …, W_N(x)` (`W_k = D^k H^k δ_y`, the walk of
/// [`taylor_numerator`]) from walks of depth at most `⌈N/2⌉`.
///
/// With `⟨f, g⟩ = Σ_s conj(f(s)) g(s)` (conjugate-linear in `f`) and
/// `(H g)(s) = Σ_z h(z) g(s − z)`, substituting `u = s − z`:
/// `⟨f, H g⟩ = Σ_u g(u) conj(Σ_z conj(h(z)) f(u + z))`, and for a Hermitian
/// list (`h(−z) = conj h(z)`), `Σ_z conj(h(z)) f(u + z) = Σ_z h(z) f(u − z)
/// = (H f)(u)`: `⟨f, H g⟩ = ⟨H f, g⟩`. Hence, with `p = ⌊k/2⌋` and
/// `q = k − p`, `(H^k δ_y)(x) = ⟨δ_x, H^k δ_y⟩ = ⟨H^p δ_x, H^q δ_y⟩`, and
/// multiplying by the positive integer `D^k = D^p D^q`:
///
/// `W_k(x) = Σ_s conj(V_p(s)) U_q(s)`, `V_p = D^p H^p δ_x` (the walk from the
/// target, conjugated), `U_q = D^q H^q δ_y` (the walk from the source),
///
/// both built as in [`taylor_numerator`] (`c(z) = D h(z)` sent from `s` to
/// `s + z`, zero values dropped). The `V` walk reaches depth `⌊N/2⌋`, the `U`
/// walk `⌈N/2⌉`; at most three maps are held at once.
///
/// Hermitian is checked on `c` as a function of the offset (the
/// coefficients of entries with one offset summed, an absent offset 0):
/// `c(−z) = conj c(z)` for every `z`, which is the condition of section 8
/// on `h` (`D > 0`). A list that is not Hermitian is an internal error: the
/// checker rejects such inputs before any arithmetic.
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn split_walk_values(c: &[(Site, G)], y: &Site, x: &Site, n: u32) -> Res<Vec<G>> {
    let stencil = hermitian_stencil(c)?;
    let unit = |s: &Site| HashMap::from([(s.clone(), G::one())]);
    // V_p from x (conjugated in the pairing), U_q from y
    let (mut v, mut v_depth) = (unit(x), 0u32);
    let (mut u, mut u_depth) = (unit(y), 0u32);
    let mut out = Vec::with_capacity(n as usize + 1);
    out.push(conj_pairing(&v, &u));
    for k in 1..=n {
        let p = k / 2;
        let q = k - p;
        while u_depth < q {
            u = walk_step(&stencil, &u);
            u_depth += 1;
        }
        while v_depth < p {
            v = walk_step(&stencil, &v);
            v_depth += 1;
        }
        out.push(conj_pairing(&v, &u));
    }
    Ok(out)
}

/// The nonzero coefficients of `c` with entries of one offset summed, after
/// checking `c(−z) = conj c(z)` for every offset (an absent offset is 0).
fn hermitian_stencil(c: &[(Site, G)]) -> Res<Vec<(Site, G)>> {
    let mut merged: Vec<(Site, G)> = Vec::new();
    let mut index: HashMap<Site, usize> = HashMap::new();
    for (z, cz) in c {
        match index.get(z) {
            Some(&i) => merged[i].1.add_assign(cz),
            None => {
                index.insert(z.clone(), merged.len());
                merged.push((z.clone(), cz.clone()));
            }
        }
    }
    let zero = G::zero();
    for (z, cz) in &merged {
        let minus: Site = z.iter().map(|v| -v).collect();
        let partner = index.get(&minus).map_or(&zero, |&i| &merged[i].1);
        if partner.re != cz.re || partner.im != -&cz.im {
            return Err(CalcError::Internal(format!(
                "the half-depth evaluation needs a Hermitian hop list: c({minus:?}) is not the conjugate of c({z:?})"
            )));
        }
    }
    merged.retain(|(_, cz)| !cz.is_zero());
    Ok(merged)
}

/// One step of the walk: `next(s + z) += c(z) w(s)`, zero values dropped.
fn walk_step(stencil: &[(Site, G)], w: &HashMap<Site, G>) -> HashMap<Site, G> {
    let mut next: HashMap<Site, G> = HashMap::new();
    for (s, ws) in w {
        for (z, cz) in stencil {
            next.entry(add_site(s, z))
                .or_insert_with(G::zero)
                .add_assign(&cz.mul(ws));
        }
    }
    next.retain(|_, g| !g.is_zero());
    next
}

/// `Σ_s conj(v(s)) u(s)` over the common support: the first argument is
/// the conjugated one.
fn conj_pairing(v: &HashMap<Site, G>, u: &HashMap<Site, G>) -> G {
    let mut acc = G::zero();
    for (s, vs) in v {
        if let Some(us) = u.get(s) {
            // (vr − i vi)(ur + i ui)
            acc.re += &vs.re * &us.re + &vs.im * &us.im;
            acc.im += &vs.re * &us.im - &vs.im * &us.re;
        }
    }
    acc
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
/// envelope no budget applies (the direct recurrence); outside it, the site
/// budget on the target cone and the size and limb budgets (the cone
/// recurrence).
pub(crate) fn centre(inp: &HopInputs) -> Res<Centre> {
    let adm = admit(inp)?;
    let n = inp.degree;
    let numerator = match (adm.envelope, &adm.cone) {
        // inside the envelope: the direct recurrence with no budget, as before
        (true, _) => taylor_numerator(&adm.c, &adm.d_den, &adm.a, &adm.b, &inp.source, &inp.target, n, None)?,
        // outside it (ADOPT-R22 proposal): the target-cone recurrence, the same number
        (false, Some(dist)) => taylor_numerator_cone(
            &adm.c, &adm.d_den, &adm.a, &adm.b, &inp.source, &inp.target, n, dist, LIMB_WORK_BUDGET,
        )?,
        (false, None) => {
            return Err(CalcError::Internal("hop-entry: no target cone for an input outside the envelope".into()))
        }
    };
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
    /// outside the envelope: the target cone's distance map (ADOPT-R22)
    pub(crate) cone: Option<HashMap<Site, u32>>,
    pub(crate) d_den: BigInt,
    pub(crate) c: Vec<(Site, G)>,
    pub(crate) a: BigInt,
    pub(crate) b: BigInt,
    /// `|t| M'`, the base of the radius
    pub(crate) base: BigRational,
}

/// Every budget decision made before the arithmetic, all outside the
/// conformance envelope: the site budget on the target cone, the size
/// estimates and the estimated limb work. A budget error is UNRESOLVED
/// (rule 2).
pub(crate) fn admit(inp: &HopInputs) -> Res<Admission> {
    let n = inp.degree;
    let offsets: Vec<Site> = inp.hops.iter().map(|h| h.z.clone()).collect();
    // the envelope's `|R_N(y)| ≤ 2000` by a capped search (inside it the site
    // budget, at most 2000 · 16 · 32 = 1 024 000, never applied)
    let reach = reach_capped(&offsets, &inp.source, n, ENVELOPE_SITES);
    let (d_den, c) = gaussian_numerators(&inp.hops);
    let envelope = in_envelope(inp, reach, &d_den);
    // outside the envelope (ADOPT-R22 proposal): the site budget on the
    // largest set the cone recurrence holds, `ρ_{⌊N/2⌋} · max(1, |S|) ·
    // max(1, N) ≤ SITE_WORK_BUDGET`, before anything else is built
    let mut cone = None;
    let mut rho: Vec<usize> = Vec::new();
    if !envelope {
        let factor = (offsets.len().max(1) as u64) * u64::from(n.max(1));
        let cap = (SITE_WORK_BUDGET / factor) as usize;
        match cone_distances(&c, &inp.target, n / 2, cap) {
            Some((dist, sizes)) => {
                cone = Some(dist);
                rho = sizes;
            }
            None => {
                return Err(CalcError::Budget(format!(
                    "more than {cap} sites in the target cone R*_{}(x) for {} hops and N = {n} (the budget of sites times hops times N is {SITE_WORK_BUDGET})",
                    n / 2,
                    offsets.len()
                )))
            }
        }
    }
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
        // the limb work: step k of the cone recurrence multiplies at most
        // ρ_{min(k-1, N-k+1)} · |S| numbers of at most (k-1)(c + hops) bits
        // by numbers of c bits
        let c_limbs = c_bits / 64 + 1;
        let estimate = (1..=u64::from(n)).fold(0u64, |acc, k| {
            let w_limbs = (k - 1) * (c_bits + hop_bits) / 64 + 1;
            let sites = rho[(k - 1).min(u64::from(n) - k + 1) as usize] as u64;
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
        cone,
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
