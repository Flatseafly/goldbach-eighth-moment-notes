use std::collections::{HashMap, HashSet};
use std::time::Instant;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn gen_range(&mut self, n: usize) -> usize {
        (self.next() % (n as u64)) as usize
    }
    fn gen_f64(&mut self) -> f64 {
        ((self.next() >> 11) as f64) / ((1u64 << 53) as f64)
    }
}

fn cube(x: u32) -> u64 {
    let v = x as u64;
    v * v * v
}

// Fast incremental tracker for distinct-4 unordered collision sum_s C(c_4(s), 2)
struct IncrD4 {
    arr: Vec<u32>,
    cubes: Vec<u64>,
    counts: HashMap<u64, u32>,
    excess: u64, // sum_s c*(c-1)/2
}

impl IncrD4 {
    fn new(init: Vec<u32>) -> Self {
        let n = init.len();
        let cubes: Vec<u64> = init.iter().map(|&x| cube(x)).collect();
        let mut counts = HashMap::with_capacity(n * n * n * n / 12);
        let mut excess: u64 = 0;
        for i in 0..n {
            let ci = cubes[i];
            for j in (i + 1)..n {
                let cij = ci + cubes[j];
                for k in (j + 1)..n {
                    let cijk = cij + cubes[k];
                    for l in (k + 1)..n {
                        let s = cijk + cubes[l];
                        let e = counts.entry(s).or_insert(0);
                        excess += *e as u64;
                        *e += 1;
                    }
                }
            }
        }
        Self { arr: init, cubes, counts, excess }
    }

    fn replace(&mut self, pos: usize, new_v: u32) -> u64 {
        let n = self.arr.len();
        let old_c = self.cubes[pos];
        let new_c = cube(new_v);
        // remove all 3-subsets not containing pos with old_c
        for i in 0..n {
            if i == pos { continue; }
            let ci = self.cubes[i];
            for j in (i + 1)..n {
                if j == pos { continue; }
                let cij = ci + self.cubes[j];
                for k in (j + 1)..n {
                    if k == pos { continue; }
                    let base = cij + self.cubes[k];
                    let s_old = base + old_c;
                    if let Some(e) = self.counts.get_mut(&s_old) {
                        *e -= 1;
                        self.excess -= *e as u64;
                        if *e == 0 {
                            self.counts.remove(&s_old);
                        }
                    }
                    let s_new = base + new_c;
                    let e = self.counts.entry(s_new).or_insert(0);
                    self.excess += *e as u64;
                    *e += 1;
                }
            }
        }
        self.arr[pos] = new_v;
        self.cubes[pos] = new_c;
        self.excess
    }
}

fn eval_exact_all_and_irred(arr: &[u32]) -> (u64, u64, usize, usize) {
    let n = arr.len();
    let cubes: Vec<u64> = arr.iter().map(|&x| cube(x)).collect();

    // Exact E4_all
    let mut all_sums: Vec<(u64, u64)> = Vec::with_capacity(n * n * n * n / 24 + n * n * n / 6 + 64);
    for i in 0..n {
        let ci = cubes[i];
        for j in i..n {
            let cij = ci + cubes[j];
            for k in j..n {
                let cijk = cij + cubes[k];
                for l in k..n {
                    let s = cijk + cubes[l];
                    let w: u64 = if i == j && j == k && k == l { 1 }
                        else if (i == j && j == k) || (j == k && k == l) { 4 }
                        else if i == j && k == l { 6 }
                        else if i == j || j == k || k == l { 12 }
                        else { 24 };
                    all_sums.push((s, w));
                }
            }
        }
    }
    all_sums.sort_unstable_by_key(|x| x.0);
    let mut e4_all: u64 = 0;
    let mut idx = 0;
    while idx < all_sums.len() {
        let s = all_sums[idx].0;
        let mut wsum: u64 = 0;
        while idx < all_sums.len() && all_sums[idx].0 == s {
            wsum += all_sums[idx].1;
            idx += 1;
        }
        e4_all += wsum * wsum;
    }

    // Irreducible 8-distinct without pair sum / pair sq sum match
    let mut quads: Vec<(u64, [u32; 4])> = Vec::with_capacity(n * n * n * n / 24 + 16);
    for i in 0..n {
        for j in (i + 1)..n {
            for k in (j + 1)..n {
                for l in (k + 1)..n {
                    quads.push((cubes[i] + cubes[j] + cubes[k] + cubes[l], [arr[i], arr[j], arr[k], arr[l]]));
                }
            }
        }
    }
    quads.sort_unstable_by_key(|q| q.0);
    let mut e4_irred: u64 = 0;
    let mut pos = 0;
    while pos < quads.len() {
        let s = quads[pos].0;
        let start = pos;
        while pos < quads.len() && quads[pos].0 == s { pos += 1; }
        if pos - start < 2 { continue; }
        for p in start..pos {
            let x = quads[p].1;
            let xs = [x[0]+x[1], x[0]+x[2], x[0]+x[3], x[1]+x[2], x[1]+x[3], x[2]+x[3]];
            let xq = [
                (x[0] as u64).pow(2)+(x[1] as u64).pow(2), (x[0] as u64).pow(2)+(x[2] as u64).pow(2),
                (x[0] as u64).pow(2)+(x[3] as u64).pow(2), (x[1] as u64).pow(2)+(x[2] as u64).pow(2),
                (x[1] as u64).pow(2)+(x[3] as u64).pow(2), (x[2] as u64).pow(2)+(x[3] as u64).pow(2),
            ];
            for q in (p + 1)..pos {
                let y = quads[q].1;
                if x.iter().any(|&xi| y.contains(&xi)) { continue; }
                let ys = [y[0]+y[1], y[0]+y[2], y[0]+y[3], y[1]+y[2], y[1]+y[3], y[2]+y[3]];
                if xs.iter().any(|sx| ys.contains(sx)) { continue; }
                let yq = [
                    (y[0] as u64).pow(2)+(y[1] as u64).pow(2), (y[0] as u64).pow(2)+(y[2] as u64).pow(2),
                    (y[0] as u64).pow(2)+(y[3] as u64).pow(2), (y[1] as u64).pow(2)+(y[2] as u64).pow(2),
                    (y[1] as u64).pow(2)+(y[3] as u64).pow(2), (y[2] as u64).pow(2)+(y[3] as u64).pow(2),
                ];
                if xq.iter().any(|sx| yq.contains(sx)) { continue; }
                e4_irred += 1152;
            }
        }
    }

    let mut diffs = Vec::with_capacity(n * n);
    let mut cdiffs = Vec::with_capacity(n * n);
    for &x in arr {
        let x3 = cube(x) as i64;
        for &y in arr {
            diffs.push((x as i64) - (y as i64));
            cdiffs.push(x3 - (cube(y) as i64));
        }
    }
    diffs.sort_unstable(); diffs.dedup();
    cdiffs.sort_unstable(); cdiffs.dedup();
    (e4_all, e4_irred, diffs.len(), cdiffs.len())
}

// Evaluate E_2(A) and E_3(A) and |V - V| proxy for larger N (up to 150)
fn eval_e3_and_v_doubling(arr: &[u32]) -> (u64, usize, usize, f64) {
    let n = arr.len();
    let cubes: Vec<u64> = arr.iter().map(|&x| cube(x)).collect();
    let mut s3 = Vec::with_capacity(n * n * n / 6 + n * n);
    for i in 0..n {
        for j in i..n {
            for k in j..n {
                let w: u64 = if i == j && j == k { 1 } else if i == j || j == k { 3 } else { 6 };
                s3.push((cubes[i] + cubes[j] + cubes[k], w));
            }
        }
    }
    s3.sort_unstable_by_key(|x| x.0);
    let mut e3 = 0u64;
    let mut idx = 0;
    while idx < s3.len() {
        let s = s3[idx].0;
        let mut ws = 0u64;
        while idx < s3.len() && s3[idx].0 == s { ws += s3[idx].1; idx += 1; }
        e3 += ws * ws;
    }

    let mut vset: Vec<i64> = Vec::with_capacity(n * n / 2);
    for i in 0..n {
        for j in (i + 1)..n {
            vset.push((cubes[j] as i64) - (cubes[i] as i64));
        }
    }
    vset.sort_unstable();
    vset.dedup();
    // sample/check V-V if |V| <= 5000
    let vv_len = if vset.len() <= 3500 {
        let mut vv = Vec::with_capacity(vset.len() * vset.len() / 2);
        for i in 0..vset.len() {
            for j in i..vset.len() {
                vv.push(vset[j] - vset[i]);
            }
        }
        vv.sort_unstable();
        vv.dedup();
        vv.len() * 2 - 1
    } else {
        0
    };
    let n3 = (n as f64).powi(3);
    (e3, vset.len(), vv_len, (e3 as f64) / n3)
}

fn make_multi_cubic_union(m: u32, n: usize, k_fams: usize) -> Vec<u32> {
    // Section 12.4 test: union of K ~ N^(1/3) cubic families c_j * t^3 + d_j * t + r_j
    let mut set = HashSet::new();
    let per = (n / k_fams).max(2);
    for j in 1..=k_fams {
        let a = (j as u32) * 2 - 1;
        let shift = ((j as u32) * 7) % 13;
        for t in 1..=(per as u32 * 3) {
            let val = a * t * t * t + shift * t;
            if val >= 1 && val <= m {
                set.insert(val);
            }
            if set.len() >= n { break; }
        }
        if set.len() >= n { break; }
    }
    // Fill with another cubic family if short
    let mut t = 1u32;
    while set.len() < n && t <= m {
        set.insert((t * t + 3 * t) % m + 1);
        t += 1;
    }
    let mut v: Vec<u32> = set.into_iter().collect();
    v.sort_unstable();
    v.truncate(n);
    v
}

fn make_taylor_g2_family(m: u32, n: usize, g: u32) -> Vec<u32> {
    // Section 4.4 test: A subset 1 + gZ, or A subset 0 + gZ (where P'(0)=0 so Taylor g^2 kills linear term!)
    let mut v = Vec::new();
    let mut k = 1u32;
    while v.len() < n {
        let val = 1 + k * g;
        if val <= m { v.push(val); } else { break; }
        k += 1;
    }
    let mut x = 1u32;
    while v.len() < n {
        if !v.contains(&x) { v.push(x); }
        x += 1;
    }
    v.sort_unstable();
    v
}

fn make_multi_scale_resonant(m: u32, n: usize) -> Vec<u32> {
    // Powers of 2, 3, 5 smooth numbers <= M (maximum multiplicative resonance, gcd=1, full span [1..M])
    let mut smooth = Vec::new();
    let mut p2 = 1u64;
    while p2 <= m as u64 {
        let mut p23 = p2;
        while p23 <= m as u64 {
            let mut p235 = p23;
            while p235 <= m as u64 {
                smooth.push(p235 as u32);
                p235 *= 5;
            }
            p23 *= 3;
        }
        p2 *= 2;
    }
    smooth.sort_unstable();
    smooth.dedup();
    if smooth.len() >= n {
        smooth.truncate(n);
    } else {
        let mut k = 1u32;
        while smooth.len() < n {
            if !smooth.contains(&k) { smooth.push(k); }
            k += 1;
        }
        smooth.sort_unstable();
    }
    smooth
}

fn run_fast_sa_constrained(m: u32, n: usize, steps: usize, seed: u64, min_bucket_cap: usize) -> Vec<u32> {
    // Enforce anti-short-interval constraint: divide [1, M] into 8 equal buckets,
    // no bucket can have > min_bucket_cap elements! Forces genuinely dispersed sparse set!
    let mut rng = Rng(seed);
    let bsize = (m as usize) / 8 + 1;
    let mut bucket_cnt = vec![0usize; 8];
    let mut used = vec![false; (m as usize) + 1];
    let mut arr = Vec::with_capacity(n);
    while arr.len() < n {
        let v = (rng.gen_range(m as usize) + 1) as u32;
        let b = ((v as usize) - 1) / bsize;
        if !used[v as usize] && bucket_cnt[b] < min_bucket_cap {
            used[v as usize] = true;
            bucket_cnt[b] += 1;
            arr.push(v);
        }
    }
    arr.sort_unstable();
    let mut tracker = IncrD4::new(arr.clone());
    let mut cur_score = tracker.excess as f64;
    let mut best_arr = arr.clone();
    let mut best_score = cur_score;

    let t0 = (cur_score.max(10.0)) * 0.25;
    let t1 = 0.5_f64;

    for step in 0..steps {
        let frac = (step as f64) / (steps as f64);
        let temp = t0 * (t1 / t0).powf(frac);

        let pos = rng.gen_range(n);
        let old_v = tracker.arr[pos];
        let old_b = ((old_v as usize) - 1) / bsize;

        let new_v = loop {
            let v = if rng.gen_range(3) == 0 {
                // try multiplicative scaling or modulo shift from existing element
                let base = tracker.arr[rng.gen_range(n)];
                let cand = match rng.gen_range(4) {
                    0 => base.saturating_mul(2),
                    1 => base.saturating_mul(3),
                    2 => (base / 2).max(1),
                    _ => base + (rng.gen_range(21) as u32).saturating_sub(10),
                };
                if cand >= 1 && cand <= m { cand } else { (rng.gen_range(m as usize) + 1) as u32 }
            } else {
                (rng.gen_range(m as usize) + 1) as u32
            };
            let b = ((v as usize) - 1) / bsize;
            if !used[v as usize] && (b == old_b || bucket_cnt[b] < min_bucket_cap) {
                break v;
            }
        };
        let new_b = ((new_v as usize) - 1) / bsize;

        used[old_v as usize] = false;
        bucket_cnt[old_b] -= 1;
        used[new_v as usize] = true;
        bucket_cnt[new_b] += 1;

        let new_ex = tracker.replace(pos, new_v);
        let new_score = new_ex as f64;

        let diff = new_score - cur_score;
        if diff >= 0.0 || rng.gen_f64() < (diff / temp).exp() {
            cur_score = new_score;
            if new_score > best_score {
                best_score = new_score;
                best_arr = tracker.arr.clone();
            }
        } else {
            tracker.replace(pos, old_v);
            used[new_v as usize] = false;
            bucket_cnt[new_b] -= 1;
            used[old_v as usize] = true;
            bucket_cnt[old_b] += 1;
        }
    }
    best_arr.sort_unstable();
    best_arr
}

fn main() {
    let t0 = Instant::now();
    println!("=== 1. Anti-Short-Interval Dispersed SA (Incremental 25,000 steps) ===");
    for &(m, n, cap, steps) in &[(900u32, 30usize, 6usize, 30000usize), (1600, 40, 8, 20000), (2500, 50, 10, 12000)] {
        let best = run_fast_sa_constrained(m, n, steps, 4242 + m as u64, cap);
        let (e4_all, e4_irred, da, dv) = eval_exact_all_and_irred(&best);
        let nf = n as f64;
        println!(
            "Dispersed_SA | M={:<5} N={:<3} cap={:<2} | E4_all={:<11} ({:.3} N^5) | E4_irred={:<10} ({:.5} N^5) | |A-A|={:<4} |A^3-A^3|={}",
            m, n, cap, e4_all, (e4_all as f64)/nf.powi(5), e4_irred, (e4_irred as f64)/nf.powi(5), da, dv
        );
        println!("  A = {:?}", best);
    }

    println!("\n=== 2. Smooth 2^a*3^b*5^c vs Multi-Cubic Family (12.4) vs Taylor g^2 across M=1600, 2500, 10000 ===");
    for &(m, n) in &[(1600u32, 40usize), (2500, 50)] {
        let smooth = make_multi_scale_resonant(m, n);
        let (e4a, e4i, da, dv) = eval_exact_all_and_irred(&smooth);
        let nf = n as f64;
        println!("5-Smooth     | M={:<5} N={:<3} | E4_all={:<11} ({:.3} N^5) | E4_irred={:<10} ({:.5} N^5) | |A-A|={:<4} |A^3-A^3|={}",
            m, n, e4a, (e4a as f64)/nf.powi(5), e4i, (e4i as f64)/nf.powi(5), da, dv);

        let k_fams = ((nf.cbrt()).round() as usize).max(3);
        let mc = make_multi_cubic_union(m, n, k_fams);
        let (e4a2, e4i2, da2, dv2) = eval_exact_all_and_irred(&mc);
        println!("MultiCubic   | M={:<5} N={:<3} | E4_all={:<11} ({:.3} N^5) | E4_irred={:<10} ({:.5} N^5) | |A-A|={:<4} |A^3-A^3|={}",
            m, n, e4a2, (e4a2 as f64)/nf.powi(5), e4i2, (e4i2 as f64)/nf.powi(5), da2, dv2);

        let g = ((m as f64).cbrt().round() as u32).max(2);
        let tg = make_taylor_g2_family(m, n, g);
        let (e4a3, e4i3, da3, dv3) = eval_exact_all_and_irred(&tg);
        println!("Taylor_1+gZ  | M={:<5} N={:<3} | E4_all={:<11} ({:.3} N^5) | E4_irred={:<10} ({:.5} N^5) | |A-A|={:<4} |A^3-A^3|={}",
            m, n, e4a3, (e4a3 as f64)/nf.powi(5), e4i3, (e4i3 as f64)/nf.powi(5), da3, dv3);
    }

    println!("\n=== 3. Large-Scale E3 & Cubic-Difference Growth Check (M=10000, N=100; M=40000, N=200) ===");
    for &(m, n) in &[(10000u32, 100usize), (40000, 200)] {
        let smooth = make_multi_scale_resonant(m, n);
        let (e3, vlen, vvlen, ratio) = eval_e3_and_v_doubling(&smooth);
        println!("5-Smooth     | M={:<5} N={:<3} | E3={:<12} ({:.3} N^3) | |V|={:<6} |V-V|={}", m, n, e3, ratio, vlen, vvlen);

        let mc = make_multi_cubic_union(m, n, ((n as f64).cbrt().round() as usize).max(4));
        let (e3_2, vlen_2, vvlen_2, ratio_2) = eval_e3_and_v_doubling(&mc);
        println!("MultiCubic   | M={:<5} N={:<3} | E3={:<12} ({:.3} N^3) | |V|={:<6} |V-V|={}", m, n, e3_2, ratio_2, vlen_2, vvlen_2);

        let short_low: Vec<u32> = (1..=(n as u32)).collect();
        let (e3_s, vlen_s, vvlen_s, ratio_s) = eval_e3_and_v_doubling(&short_low);
        println!("Short [1..N] | M={:<5} N={:<3} | E3={:<12} ({:.3} N^3) | |V|={:<6} |V-V|={}", m, n, e3_s, ratio_s, vlen_s, vvlen_s);
    }

    println!("\nElapsed: {:.2}s", t0.elapsed().as_secs_f64());
}
