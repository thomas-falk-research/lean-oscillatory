// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! Benchmark of the half-depth backend (`hop::taylor_numerator_split`)
//! against the direct recurrence (`hop::taylor_numerator`): ignored tests,
//! not part of the test suite. Run with
//!
//! `cargo test --release --locked --lib hop_split_bench -- --ignored --nocapture --test-threads=1`
//!
//! `timing` times both paths on every workload (median of `RUNS` runs,
//! alternating) and checks that they return the same `A_N(x)`; the counts
//! of map entries, products and bits come from an instrumented replica of
//! each path (the same algorithm and maps), checked to return the same
//! `A_N(x)`, and run outside the timings. `memory` runs one path on one
//! workload, named by the variable `HOP_SPLIT_BENCH=<workload>:<path>`
//! (`path` one of `none`, `direct`, `split`), and prints the peak resident
//! set size of the process (`VmHWM` of `/proc/self/status`), for one
//! process per measurement.

use crate::hop::{self, Hop, G};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;
use std::collections::HashMap;
use std::time::{Duration, Instant};

type Q = BigRational;
type Site = Vec<i64>;

/// Timed runs of each path per workload.
const RUNS: usize = 5;

fn q(p: i64, d: i64) -> Q {
    Q::new(BigInt::from(p), BigInt::from(d))
}

/// `z` with `re + i im` and `−z` with the conjugate (one entry at z = 0).
fn pair(z: &[i64], re: Q, im: Q) -> Vec<Hop> {
    let minus: Site = z.iter().map(|c| -c).collect();
    if minus == z {
        assert!(im.is_zero());
        return vec![Hop {
            z: z.to_vec(),
            re,
            im,
        }];
    }
    vec![
        Hop {
            z: z.to_vec(),
            re: re.clone(),
            im: im.clone(),
        },
        Hop {
            z: minus,
            re,
            im: -im,
        },
    ]
}

fn unit(d: usize, j: usize, s: i64) -> Site {
    let mut z = vec![0; d];
    z[j] = s;
    z
}

struct Workload {
    name: &'static str,
    hops: Vec<Hop>,
    t: Q,
    n: u32,
    y: Site,
    x: Site,
}

/// The nearest neighbours of ℤ^d with complex coefficients of small
/// denominators.
fn nearest(d: usize) -> Vec<Hop> {
    (0..d)
        .flat_map(|j| pair(&unit(d, j, 1), q(1 + j as i64, 3), q(2 - j as i64, 5)))
        .collect()
}

fn workloads() -> Vec<Workload> {
    let mut w = Vec::new();
    // d = 0: one site, nothing to split
    w.push(Workload {
        name: "d0-onsite-N256",
        hops: pair(&[], q(3, 7), Q::zero()),
        t: q(5, 3),
        n: 256,
        y: vec![],
        x: vec![],
    });
    // d = 1, small
    w.push(Workload {
        name: "d1-nn-N8",
        hops: nearest(1),
        t: q(-3, 2),
        n: 8,
        y: vec![7],
        x: vec![8],
    });
    w.push(Workload {
        name: "d1-nn-N32",
        hops: nearest(1),
        t: q(-3, 2),
        n: 32,
        y: vec![7],
        x: vec![10],
    });
    // d = 1, the corner of the envelope of item 4': 16 entries, N = 32,
    // D = 999999, numerators near 10^6
    w.push(Workload {
        name: "d1-corner-N32",
        hops: [1i64, 2, 3, 4, 5, 6, 7, 31]
            .iter()
            .enumerate()
            .flat_map(|(j, &k)| {
                pair(
                    &[k],
                    q(1_000_000 - 7 * j as i64, 999),
                    q(-1_000_000 + 11 * j as i64, 1001),
                )
            })
            .collect(),
        t: q(-1_000_000, 999_999),
        n: 32,
        y: vec![0],
        x: vec![3],
    });
    // d = 1, 62-bit integer coefficients, N = 256 (outside the envelope)
    // d = 1, N = 256 with small and with 62-bit integer coefficients, and
    // N = 64 with 62-bit ones (outside the envelope): the pairings multiply
    // two half-depth values, the walk steps a value by a coefficient
    w.push(Workload {
        name: "d1-nn-N256",
        hops: nearest(1),
        t: q(-3, 2),
        n: 256,
        y: vec![7],
        x: vec![10],
    });
    let big = 4_611_686_018_427_387_903i64; // 2^62 - 1
    w.push(Workload {
        name: "d1-nn-bigcoef-N64",
        hops: pair(&[1], q(big, 1), q(-(big - 2), 1)),
        t: q(-7, 3),
        n: 64,
        y: vec![0],
        x: vec![0],
    });
    w.push(Workload {
        name: "d1-nn-bigcoef-N256",
        hops: pair(&[1], q(big, 1), q(-(big - 2), 1)),
        t: q(-7, 3),
        n: 256,
        y: vec![0],
        x: vec![0],
    });
    // d = 1, 64 entries (offsets ±1 … ±32), small coefficients, N = 64
    w.push(Workload {
        name: "d1-wide64-N64",
        hops: (1..=32i64)
            .flat_map(|k| pair(&[k], q(1, k), q(k % 3 - 1, 2)))
            .collect(),
        t: q(1, 2),
        n: 64,
        y: vec![0],
        x: vec![5],
    });
    // d = 2
    w.push(Workload {
        name: "d2-nn-N32",
        hops: nearest(2),
        t: q(2, 3),
        n: 32,
        y: vec![1, -4],
        x: vec![1, -4],
    });
    let eight: Vec<Hop> = [
        pair(&[1, 0], q(1, 2), q(1, 3)),
        pair(&[0, 1], q(-1, 4), q(1, 1)),
        pair(&[1, 1], q(1, 6), q(-1, 5)),
        pair(&[1, -1], q(2, 7), Q::zero()),
        pair(&[0, 0], q(-1, 3), Q::zero()),
    ]
    .concat();
    w.push(Workload {
        name: "d2-8nb-N32",
        hops: eight.clone(),
        t: q(-5, 4),
        n: 32,
        y: vec![0, 0],
        x: vec![3, -2],
    });
    w.push(Workload {
        name: "d2-8nb-N64-far",
        hops: eight.clone(),
        t: q(-5, 4),
        n: 64,
        y: vec![0, 0],
        x: vec![40, 10],
    });
    w.push(Workload {
        name: "d2-8nb-N32-outside",
        hops: eight,
        t: q(-5, 4),
        n: 32,
        y: vec![0, 0],
        x: vec![100, 0],
    });
    // d = 3
    w.push(Workload {
        name: "d3-nn-N32",
        hops: nearest(3),
        t: q(1, 3),
        n: 32,
        y: vec![0, 0, 0],
        x: vec![0, 0, 0],
    });
    let eighteen: Vec<Hop> = (0..3)
        .flat_map(|j| pair(&unit(3, j, 1), q(1, 2), q(j as i64 - 1, 3)))
        .chain((0..3).flat_map(|j| {
            let mut z = vec![1i64; 3];
            z[j] = 0;
            let mut w = z.clone();
            w[(j + 1) % 3] = -1;
            [pair(&z, q(1, 4), q(1, 6)), pair(&w, q(-1, 5), q(1, 2))].concat()
        }))
        .collect();
    w.push(Workload {
        name: "d3-18nb-N24",
        hops: eighteen,
        t: q(3, 4),
        n: 24,
        y: vec![2, -1, 5],
        x: vec![3, 1, 5],
    });
    // d = 4
    w.push(Workload {
        name: "d4-nn-N24",
        hops: nearest(4),
        t: q(-1, 2),
        n: 24,
        y: vec![0, 0, 0, 0],
        x: vec![0, 0, 0, 0],
    });
    w
}

/// The numbers both paths start from.
struct Prepared {
    c: Vec<(Site, G)>,
    dd: BigInt,
    a: BigInt,
    b: BigInt,
}

fn prepare(w: &Workload) -> Prepared {
    let (dd, c) = hop::gaussian_numerators(&w.hops);
    Prepared {
        c,
        dd,
        a: w.t.numer().clone(),
        b: w.t.denom().clone(),
    }
}

fn run_direct(w: &Workload, p: &Prepared) -> G {
    hop::taylor_numerator(&p.c, &p.dd, &p.a, &p.b, &w.y, &w.x, w.n, None).expect("direct")
}

fn run_split(w: &Workload, p: &Prepared) -> G {
    hop::taylor_numerator_split(&p.c, &p.dd, &p.a, &p.b, &w.y, &w.x, w.n).expect("split")
}

/// What the instrumented replicas count.
#[derive(Debug, Default)]
struct Stats {
    /// the most map entries held at once
    peak_entries: usize,
    /// the largest bit length of a walk value
    walk_bits: u64,
    /// the largest bit length of any integer of the computation (walk
    /// values, `W_k(x)`, `A_k`)
    max_bits: u64,
    /// Gaussian products of walk steps
    step_products: u64,
    /// Gaussian products of the pairings
    pair_products: u64,
}

fn bits(g: &G) -> u64 {
    g.re.bits().max(g.im.bits())
}

fn gmul(p: &G, o: &G) -> G {
    G {
        re: &p.re * &o.re - &p.im * &o.im,
        im: &p.re * &o.im + &p.im * &o.re,
    }
}

fn add(s: &[i64], z: &[i64]) -> Site {
    s.iter().zip(z).map(|(a, b)| a + b).collect()
}

/// One walk step with its counts; `held` is the number of entries in the
/// other maps held meanwhile.
fn step(stencil: &[(Site, G)], w: &HashMap<Site, G>, held: usize, st: &mut Stats) -> HashMap<Site, G> {
    let mut next: HashMap<Site, G> = HashMap::new();
    for (s, ws) in w {
        for (z, cz) in stencil {
            let e = next.entry(add(s, z)).or_insert_with(G::zero);
            let p = gmul(cz, ws);
            e.re += p.re;
            e.im += p.im;
            st.step_products += 1;
        }
    }
    st.peak_entries = st.peak_entries.max(held + w.len() + next.len());
    next.retain(|_, g| !g.is_zero());
    for g in next.values() {
        st.walk_bits = st.walk_bits.max(bits(g));
    }
    next
}

/// `A_k = (b D k) A_{k−1} + (i a)^k W_k(x)` with its counts.
fn taylor(p: &Prepared, x_is_y: bool, values: &[G], st: &mut Stats) -> G {
    let ia = G {
        re: BigInt::zero(),
        im: p.a.clone(),
    };
    let mut power = G::one();
    let mut big_a = G {
        re: BigInt::from(i64::from(x_is_y)),
        im: BigInt::zero(),
    };
    for (k, wk) in values.iter().enumerate().skip(1) {
        power = gmul(&power, &ia);
        let s = &p.b * &p.dd * BigInt::from(k);
        let t = gmul(&power, wk);
        big_a = G {
            re: &big_a.re * &s + t.re,
            im: &big_a.im * &s + t.im,
        };
        st.max_bits = st.max_bits.max(bits(&big_a)).max(bits(wk));
    }
    big_a
}

fn direct_stats(w: &Workload, p: &Prepared) -> (G, Stats) {
    let mut st = Stats::default();
    let stencil: Vec<(Site, G)> = p.c.iter().filter(|(_, g)| !g.is_zero()).cloned().collect();
    let mut walk: HashMap<Site, G> = HashMap::from([(w.y.clone(), G::one())]);
    let mut values = vec![walk.get(&w.x).cloned().unwrap_or_else(G::zero)];
    for _ in 1..=w.n {
        walk = step(&stencil, &walk, 0, &mut st);
        values.push(walk.get(&w.x).cloned().unwrap_or_else(G::zero));
    }
    st.max_bits = st.walk_bits;
    let a = taylor(p, w.x == w.y, &values, &mut st);
    (a, st)
}

fn split_stats(w: &Workload, p: &Prepared) -> (G, Stats) {
    let mut st = Stats::default();
    let stencil: Vec<(Site, G)> = p.c.iter().filter(|(_, g)| !g.is_zero()).cloned().collect();
    let mut v: HashMap<Site, G> = HashMap::from([(w.x.clone(), G::one())]);
    let mut u: HashMap<Site, G> = HashMap::from([(w.y.clone(), G::one())]);
    let (mut v_depth, mut u_depth) = (0, 0);
    let pairing = |v: &HashMap<Site, G>, u: &HashMap<Site, G>, st: &mut Stats| {
        let mut acc = G::zero();
        for (s, vs) in v {
            if let Some(us) = u.get(s) {
                acc.re += &vs.re * &us.re + &vs.im * &us.im;
                acc.im += &vs.re * &us.im - &vs.im * &us.re;
                st.pair_products += 1;
            }
        }
        acc
    };
    let mut values = vec![pairing(&v, &u, &mut st)];
    for k in 1..=w.n {
        let (pp, qq) = (k / 2, k - k / 2);
        while u_depth < qq {
            u = step(&stencil, &u, v.len(), &mut st);
            u_depth += 1;
        }
        while v_depth < pp {
            v = step(&stencil, &v, u.len(), &mut st);
            v_depth += 1;
        }
        values.push(pairing(&v, &u, &mut st));
    }
    st.max_bits = st.walk_bits;
    let a = taylor(p, w.x == w.y, &values, &mut st);
    (a, st)
}

fn median(mut v: Vec<Duration>) -> Duration {
    v.sort();
    v[v.len() / 2]
}

fn ms(d: Duration) -> String {
    format!("{:.3}", d.as_secs_f64() * 1000.0)
}

#[test]
#[ignore = "benchmark: run with --release --ignored --nocapture --test-threads=1"]
fn timing() {
    println!(
        "| workload | d | entries (nonzero) | N | max coefficient bits | t | x − y | direct ms: median (min–max) | split ms: median (min–max) | direct / split | peak map entries: direct / split | walk-value bits: direct / split | largest integer bits: direct / split | Gaussian products, direct: steps / split: steps + pairings | A_N(x) equal |"
    );
    println!("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|");
    for w in workloads() {
        let p = prepare(&w);
        let mut td = Vec::new();
        let mut ts = Vec::new();
        let mut last = (G::zero(), G::zero());
        for _ in 0..RUNS {
            let start = Instant::now();
            let a = run_direct(&w, &p);
            td.push(start.elapsed());
            let start = Instant::now();
            let s = run_split(&w, &p);
            ts.push(start.elapsed());
            assert_eq!(a, s, "{}", w.name);
            last = (a, s);
        }
        let (da, dst) = direct_stats(&w, &p);
        let (sa, sst) = split_stats(&w, &p);
        assert_eq!(da, last.0, "{}: the direct replica", w.name);
        assert_eq!(sa, last.1, "{}: the split replica", w.name);
        let nonzero = p.c.iter().filter(|(_, g)| !g.is_zero()).count();
        let coeff_bits = p.c.iter().map(|(_, g)| bits(g)).max().unwrap_or(0);
        let shift: Site = w.x.iter().zip(&w.y).map(|(a, b)| a - b).collect();
        let (md, msp) = (median(td.clone()), median(ts.clone()));
        println!(
            "| {} | {} | {} ({}) | {} | {} | {} | {:?} | {} ({}–{}) | {} ({}–{}) | {:.2} | {} / {} | {} / {} | {} / {} | {} / {} + {} | {} |",
            w.name,
            w.y.len(),
            w.hops.len(),
            nonzero,
            w.n,
            coeff_bits,
            w.t,
            shift,
            ms(md),
            ms(*td.iter().min().expect("runs")),
            ms(*td.iter().max().expect("runs")),
            ms(msp),
            ms(*ts.iter().min().expect("runs")),
            ms(*ts.iter().max().expect("runs")),
            md.as_secs_f64() / msp.as_secs_f64(),
            dst.peak_entries,
            sst.peak_entries,
            dst.walk_bits,
            sst.walk_bits,
            dst.max_bits,
            sst.max_bits,
            dst.step_products,
            sst.step_products,
            sst.pair_products,
            if last.0 == last.1 { "yes" } else { "NO" },
        );
    }
}

/// The peak resident set size of this process (`VmHWM`, kB).
fn peak_rss_kb() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").expect("/proc/self/status");
    status
        .lines()
        .find_map(|l| l.strip_prefix("VmHWM:"))
        .and_then(|v| v.trim().trim_end_matches("kB").trim().parse().ok())
        .expect("VmHWM")
}

#[test]
#[ignore = "benchmark: one path on one workload per process, HOP_SPLIT_BENCH=<workload>:<path>"]
fn memory() {
    let Ok(spec) = std::env::var("HOP_SPLIT_BENCH") else {
        println!("HOP_SPLIT_BENCH not set: nothing measured");
        return;
    };
    let (name, path) = spec.split_once(':').expect("<workload>:<path>");
    let w = workloads()
        .into_iter()
        .find(|w| w.name == name)
        .expect("a workload");
    let p = prepare(&w);
    let start = Instant::now();
    let a = match path {
        "none" => G::zero(),
        "direct" => run_direct(&w, &p),
        "split" => run_split(&w, &p),
        other => panic!("unknown path {other}"),
    };
    let elapsed = start.elapsed();
    println!(
        "memory {name} {path}: VmHWM {} kB, {} ms, A_N bits {}",
        peak_rss_kb(),
        ms(elapsed),
        bits(&a)
    );
}
