use std::collections::{HashMap, HashSet};
use std::f64::consts::TAU;
use std::time::Instant;

#[derive(Clone, Copy)]
struct C64 {
    re: f64,
    im: f64,
}

impl C64 {
    #[inline]
    fn new(re: f64, im: f64) -> Self { Self { re, im } }
    #[inline]
    fn cis(theta: f64) -> Self { Self { re: theta.cos(), im: theta.sin() } }
    #[inline]
    fn norm_sqr(self) -> f64 { self.re * self.re + self.im * self.im }
    #[inline]
    fn add(self, o: Self) -> Self { Self::new(self.re + o.re, self.im + o.im) }
    #[inline]
    fn sub(self, o: Self) -> Self { Self::new(self.re - o.re, self.im - o.im) }
    #[inline]
    fn mul(self, o: Self) -> Self {
        Self::new(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    }
}

struct Rng(u64);
impl Rng {
    #[inline]
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    #[inline]
    fn f01(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
    #[inline]
    fn range(&mut self, n: usize) -> usize {
        (self.next_u64() as usize) % n
    }
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 { 1 } else { a }
}

fn shape_fingerprint(u: [i64; 4]) -> [i64; 3] {
    let b = [u[0].pow(3), u[1].pow(3), u[2].pow(3), u[3].pow(3)];
    let dp = [b[1] - b[0], b[2] - b[0], b[3] - b[0]];
    let gp = gcd_i64(dp[0], gcd_i64(dp[1], dp[2]));
    let tp = [dp[0] / gp, dp[1] / gp, dp[2] / gp];

    let dm = [b[3] - b[2], b[3] - b[1], b[3] - b[0]];
    let gm = gcd_i64(dm[0], gcd_i64(dm[1], dm[2]));
    let tm = [dm[0] / gm, dm[1] / gm, dm[2] / gm];

    if tp <= tm { tp } else { tm }
}

// 计算 J_mix (跨形状、无公共下标 8-互异碰撞数) 与总 E4 / N^5
fn eval_j_mix(a: &[i64]) -> (f64, f64) {
    let n = a.len();
    let nf = n as f64;
    let mut sorted = a.to_vec();
    sorted.sort_unstable();
    let b: Vec<i64> = sorted.iter().map(|&x| x * x * x).collect();

    // 总 E4_all
    let mut psum: HashMap<i64, u64> = HashMap::new();
    for i in 0..n {
        for j in 0..n {
            *psum.entry(b[i] + b[j]).or_insert(0) += 1;
        }
    }
    let keys: Vec<(i64, u64)> = psum.into_iter().collect();
    let mut qsum: HashMap<i64, u64> = HashMap::new();
    for &(s1, c1) in &keys {
        for &(s2, c2) in &keys {
            *qsum.entry(s1 + s2).or_insert(0) += c1 * c2;
        }
    }
    let e4_all: u64 = qsum.values().map(|&c| c * c).sum();

    // 4-subsets 分组统计无共享且跨形状
    let mut groups: HashMap<i64, Vec<[usize; 4]>> = HashMap::new();
    for i in 0..n {
        for j in (i + 1)..n {
            let s2 = b[i] + b[j];
            for k in (j + 1)..n {
                let s3 = s2 + b[k];
                for l in (k + 1)..n {
                    groups.entry(s3 + b[l]).or_default().push([i, j, k, l]);
                }
            }
        }
    }
    let mut mix_pairs = 0u64;
    for (_, list) in groups {
        if list.len() < 2 { continue; }
        let shapes: Vec<[i64; 3]> = list.iter().map(|&idx| {
            shape_fingerprint([sorted[idx[0]], sorted[idx[1]], sorted[idx[2]], sorted[idx[3]]])
        }).collect();
        for p in 0..list.len() {
            let u = list[p];
            for q in (p + 1)..list.len() {
                let w = list[q];
                if shapes[p] == shapes[q] { continue; }
                let mut disj = true;
                for &xi in &u {
                    for &yj in &w {
                        if xi == yj { disj = false; break; }
                    }
                    if !disj { break; }
                }
                if disj {
                    mix_pairs += 1;
                }
            }
        }
    }
    // unordered distinct pairs -> 2 * (4!)^2 = 1152 ordered 8-tuples
    let j_mix = (mix_pairs as f64) * 1152.0 / nf.powi(5);
    let e4_norm = (e4_all as f64) / nf.powi(5);
    (e4_norm, j_mix)
}

#[inline]
fn eval_f(a: &[i64], alpha: f64) -> C64 {
    let mut re = 0.0;
    let mut im = 0.0;
    for &x in a {
        let cube = (x as i128) * (x as i128) * (x as i128);
        // 精确取小数部分减小大整数浮相误差
        let frac = (alpha * (cube as f64)).fract();
        let ang = TAU * frac;
        re += ang.cos();
        im += ang.sin();
    }
    C64::new(re, im)
}

// Weyl 完整立方核 S_M(gamma) = sum_{n=1}^M e(gamma * n^3)
#[inline]
fn eval_sm(m: i64, gamma: f64) -> C64 {
    let mut re = 0.0;
    let mut im = 0.0;
    for n in 1..=m {
        let cube = (n as i128) * (n as i128) * (n as i128);
        let frac = (gamma * (cube as f64)).fract();
        let ang = TAU * frac;
        re += ang.cos();
        im += ang.sin();
    }
    C64::new(re, im)
}

// 检查是否落入小分母主弧 ||alpha - a/q|| <= 1/(q * L)
fn in_major_arc(alpha: f64, q_max: i64, l_val: f64) -> bool {
    let a0 = alpha.rem_euclid(1.0);
    for q in 1..=q_max {
        let qf = q as f64;
        let a = (a0 * qf).round();
        let dist = (a0 - a / qf).abs();
        if dist <= 1.0 / (qf * l_val) {
            return true;
        }
    }
    false
}

// 在大量独立随机频率上测量全部 10.3 节谱统计量
fn measure_spectrum(name: &str, a: &[i64], m: i64, tau_thr: f64, n_samples: usize, seed: u64) {
    let n = a.len();
    let nf = n as f64;
    let mut rng = Rng(seed);

    let q_max = ((m as f64).powf(1.25)).floor() as i64;
    let l_val = (m as f64).powf(1.5);

    let mut r_all: Vec<f64> = Vec::new();
    let mut r_minor: Vec<f64> = Vec::new();

    for _ in 0..n_samples {
        let alpha = rng.f01();
        let val = eval_f(a, alpha).norm_sqr().sqrt();
        if val >= tau_thr * nf {
            r_all.push(alpha);
            if !in_major_arc(alpha, q_max, l_val) {
                r_minor.push(alpha);
            }
        }
    }

    let mu_all = (r_all.len() as f64) / (n_samples as f64);
    let mu_minor = (r_minor.len() as f64) / (n_samples as f64);

    // 选择主要观测池（优先用全 R_tau，也记录劣弧占比）
    let pool = if r_all.len() >= 20 { &r_all } else {
        println!("{:<16} N={:<2} M={:<4} tau={:.2} | hits={}/{} (too few hits to estimate pair/Theta)", name, n, m, tau_thr, r_all.len(), n_samples);
        return;
    };

    let mut sum_f2_diff = 0.0;
    let n_pairs = 2500usize;
    for _ in 0..n_pairs {
        let a1 = pool[rng.range(pool.len())];
        let b1 = pool[rng.range(pool.len())];
        sum_f2_diff += eval_f(a, a1 - b1).norm_sqr();
    }
    let e_diff2_norm = (sum_f2_diff / (n_pairs as f64)) / (nf * nf);

    let mut sum_f4_diff = 0.0;
    for _ in 0..n_pairs {
        let a1 = pool[rng.range(pool.len())];
        let a2 = pool[rng.range(pool.len())];
        let b1 = pool[rng.range(pool.len())];
        let b2 = pool[rng.range(pool.len())];
        sum_f4_diff += eval_f(a, a1 + a2 - b1 - b2).norm_sqr();
    }
    let e_diff4_norm = (sum_f4_diff / (n_pairs as f64)) / (nf * nf);

    // 抽样三阶闭合相位迹比 Theta(nu) — 独立抽取互异索引避免自对角 S_M(0) 偏差
    let n_triples = 800usize;
    let mut sum_re_s3 = 0.0;
    let mut sum_s2_ab = 0.0;
    let mut used_triples = 0usize;
    for _ in 0..n_triples {
        let i1 = rng.range(pool.len());
        let i2 = rng.range(pool.len());
        let i3 = rng.range(pool.len());
        if i1 == i2 || i2 == i3 || i1 == i3 { continue; }
        let al = pool[i1];
        let be = pool[i2];
        let ga = pool[i3];
        let s1 = eval_sm(m, al - be);
        let s2 = eval_sm(m, be - ga);
        let s3 = eval_sm(m, ga - al);
        let prod = s1.mul(s2).mul(s3);
        sum_re_s3 += prod.re;
        sum_s2_ab += (s1.norm_sqr() + s2.norm_sqr() + s3.norm_sqr()) / 3.0;
        used_triples += 1;
    }
    let theta = if used_triples > 0 && sum_s2_ab > 0.0 {
        let num = sum_re_s3 / (used_triples as f64);
        let den = (sum_s2_ab / (used_triples as f64)).powf(1.5);
        num / den
    } else {
        0.0
    };

    let (e4_norm, j_mix) = eval_j_mix(a);
    println!(
        "{:<16} N={:<2} M={:<4} | E4={:.4}N^5 Jmix={:.5} | R_hits={:>4}/{} (minor={:>4}) N^2*mu={:.3} | diff2={:.4} diff4={:.4} | Theta={:.5} (bench M^-0.5={:.5})",
        name, n, m, e4_norm, j_mix,
        r_all.len(), n_samples, r_minor.len(), nf * nf * mu_all,
        e_diff2_norm, e_diff4_norm, theta, (m as f64).powf(-0.5)
    );
    let _ = mu_minor;
}

// 10.2 节：退火最大化外主弧大值频率目标 J_tau(A)
fn sa_spectral_search(n: usize, m: i64, tau_thr: f64, seed: u64) -> Vec<i64> {
    let mut rng = Rng(seed);
    let q_max = ((m as f64).powf(1.25)).floor() as i64;
    let l_val = (m as f64).powf(1.5);

    // 生成 4000 个随机外主弧探测频率
    let mut freqs = Vec::new();
    while freqs.len() < 4000 {
        let al = rng.f01();
        if !in_major_arc(al, q_max, l_val) {
            freqs.push(al);
        }
    }
    let nf = freqs.len();

    // 初始随机稀疏集 + 反短区间桶限制 (任意宽度 M^{3/4} 桶不超 0.4N)
    let bucket_w = ((m as f64).powf(0.75)).ceil() as i64;
    let bucket_cap = ((0.4 * (n as f64)).floor() as usize).max(2);

    let mut chosen = HashSet::new();
    let mut a: Vec<i64> = Vec::with_capacity(n);
    while a.len() < n {
        let x = (rng.range(m as usize) + 1) as i64;
        if chosen.contains(&x) { continue; }
        let cnt_near = a.iter().filter(|&&y| (y - x).abs() <= bucket_w).count();
        if cnt_near < bucket_cap {
            chosen.insert(x);
            a.push(x);
        }
    }

    // 预计算初始 F_j
    let mut f_vec: Vec<C64> = freqs.iter().map(|&al| eval_f(&a, al)).collect();
    let thr = 0.5 * tau_thr * tau_thr;
    let n2 = (n * n) as f64;
    let score_of = |fv: &[C64]| -> f64 {
        let mut s = 0.0;
        for &c in fv {
            let u = c.norm_sqr() / n2;
            let ex = (u - thr).max(0.0);
            s += ex.powi(4);
        }
        s * (n2 / (nf as f64))
    };

    let mut cur_score = score_of(&f_vec);
    let mut best_a = a.clone();
    let mut best_score = cur_score;

    let steps = 15000usize;
    for step in 0..steps {
        let temp = 0.05 * (1.0 - (step as f64) / (steps as f64)).max(0.001);
        let idx = rng.range(n);
        let old_x = a[idx];
        let new_x = (rng.range(m as usize) + 1) as i64;
        if chosen.contains(&new_x) { continue; }
        let cnt_near = a.iter().enumerate().filter(|&(k, &y)| k != idx && (y - new_x).abs() <= bucket_w).count();
        if cnt_near >= bucket_cap { continue; }

        let old_cube = (old_x as i128).pow(3) as f64;
        let new_cube = (new_x as i128).pow(3) as f64;

        let mut new_score = 0.0;
        for j in 0..nf {
            let al = freqs[j];
            let op = C64::cis(TAU * (al * old_cube).fract());
            let np = C64::cis(TAU * (al * new_cube).fract());
            let trial = f_vec[j].sub(op).add(np);
            let u = trial.norm_sqr() / n2;
            let ex = (u - thr).max(0.0);
            new_score += ex.powi(4);
        }
        new_score *= n2 / (nf as f64);

        let delta = new_score - cur_score;
        if delta >= 0.0 || rng.f01() < (delta / temp).exp() {
            for j in 0..nf {
                let al = freqs[j];
                let op = C64::cis(TAU * (al * old_cube).fract());
                let np = C64::cis(TAU * (al * new_cube).fract());
                f_vec[j] = f_vec[j].sub(op).add(np);
            }
            chosen.remove(&old_x);
            chosen.insert(new_x);
            a[idx] = new_x;
            cur_score = new_score;
            if cur_score > best_score {
                best_score = cur_score;
                best_a = a.clone();
            }
        }
    }
    best_a.sort_unstable();
    best_a
}

fn build_5smooth(n: usize) -> Vec<i64> {
    let mut v = Vec::new();
    let mut p2 = 1i64;
    while p2 <= 10_000_000 {
        let mut p3 = p2;
        while p3 <= 10_000_000 {
            let mut p5 = p3;
            while p5 <= 10_000_000 {
                v.push(p5);
                if p5 > 2_000_000 { break; }
                p5 *= 5;
            }
            if p3 > 3_333_333 { break; }
            p3 *= 3;
        }
        p2 *= 2;
    }
    v.sort_unstable();
    v.truncate(n);
    v
}

fn main() {
    let t0 = Instant::now();
    for &(n, m) in &[(24usize, 576i64), (32usize, 1024i64)] {
        println!("=== N={} M={} (tau=0.50, 80000 independent uniform frequencies) ===", n, m);
        let si: Vec<i64> = (1..=(n as i64)).collect();
        let mut rng = Rng(42 + n as u64);
        let mut rnd_set = HashSet::new();
        while rnd_set.len() < n {
            rnd_set.insert((rng.range(m as usize) + 1) as i64);
        }
        let mut rnd: Vec<i64> = rnd_set.into_iter().collect();
        rnd.sort_unstable();

        let sm = build_5smooth(n);
        let sa = sa_spectral_search(n, m, 0.50, 1001 + n as u64);

        measure_spectrum("ShortInt[1..N]", &si, m, 0.50, 80000, 111);
        measure_spectrum("5Smooth", &sm, m, 0.50, 80000, 222);
        measure_spectrum("RandomSparse", &rnd, m, 0.50, 80000, 333);
        measure_spectrum("SA_Spectral", &sa, m, 0.50, 80000, 444);
        println!("SA_Spectral sample: {:?}", &sa);
    }
    println!("elapsed {:.2}s", t0.elapsed().as_secs_f64());
}
