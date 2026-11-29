use std::collections::{HashMap, HashSet};
use std::time::Instant;

fn measure_q(name: &str, a: &[i64]) {
    let n = a.len();
    let nf = n as f64;
    let b: Vec<i64> = a.iter().map(|&x| x * x * x).collect();

    // V = {x^3 - y^3 : x, y in A} \ {0}
    let mut r_map: HashMap<i64, u64> = HashMap::new();
    for &u in &b {
        for &v in &b {
            let d = u - v;
            if d != 0 {
                *r_map.entry(d).or_insert(0) += 1;
            }
        }
    }
    let v_set: HashSet<i64> = r_map.keys().copied().collect();
    let mut v_vec: Vec<i64> = v_set.iter().copied().collect();
    v_vec.sort_unstable();
    let nv = v_vec.len();

    // U(h) = |{z in V : z - h in V}|, 注意对对称 V (V = -V): z - h in V 等价于存在 v in V 使 z = v + h, 所以 sum_{h in V} U(h)^2 是矩形上界；
    // 精确计算 Q(V) = #{(z, h, k) in V^3 : z-h in V, z+k in V, z-h+k in V}:
    // 固定 (z, z_minus_h) 即所有满足 z in V, z' = z-h in V 且 h = z - z' in V 的对 (z, z'):
    // 更简单: 按差值 d = z_1 - z_2 分组? 注意 (z, z-h) 和 (z+k, z-h+k) 相差相同的 k in V!
    // 令 p1 = z, p2 = z - h (均在 V 且 p1 - p2 = h in V). 令 q1 = z + k, q2 = z - h + k (均在 V).
    // 则 q1 - p1 = k in V, 且 q1 - q2 = p1 - p2 = h!
    // 枚举所有 (p1, p2) in V^2 满足 h = p1 - p2 in V, 按 h 分桶存储 p1;
    // 然后对同一个 h 桶内的每对 (p1, q1), 检查 k = q1 - p1 是否 in V!
    let mut by_h: HashMap<i64, Vec<i64>> = HashMap::new();
    for &p1 in &v_vec {
        for &p2 in &v_vec {
            let h = p1 - p2;
            if v_set.contains(&h) {
                by_h.entry(h).or_default().push(p1);
            }
        }
    }

    let sum_u_sq: u64 = by_h.values().map(|vec| (vec.len() as u64).pow(2)).sum();
    let mut q_exact: u64 = 0;
    for vec in by_h.values() {
        for &p1 in vec {
            for &q1 in vec {
                if v_set.contains(&(q1 - p1)) {
                    q_exact += 1;
                }
            }
        }
    }

    println!(
        "{:<16} N={:<2} |V|={:<4} | sum U(h)^2 = {:>10} ({:.4} N^5) | Q(V) = {:>10} ({:.4} N^4, {:.5} N^5, log_N(Q)={:.3})",
        name, n, nv,
        sum_u_sq, sum_u_sq as f64 / nf.powi(5),
        q_exact, q_exact as f64 / nf.powi(4), q_exact as f64 / nf.powi(5),
        (q_exact as f64).log(nf)
    );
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

fn build_rand(n: usize, m: i64) -> Vec<i64> {
    let mut s = HashSet::new();
    let mut x = 123456789u64;
    while s.len() < n {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let val = ((x >> 16) % (m as u64)) as i64 + 1;
        s.insert(val);
    }
    let mut v: Vec<i64> = s.into_iter().collect();
    v.sort_unstable();
    v
}

fn main() {
    let t0 = Instant::now();
    for &n in &[16usize, 24, 32, 48] {
        let m = (n * n) as i64;
        let si: Vec<i64> = (1..=(n as i64)).collect();
        let ap: Vec<i64> = (0..n).map(|i| 1 + (i as i64) * (m / (n as i64))).collect();
        let sm = build_5smooth(n);
        let rnd = build_rand(n, m);
        println!("--- N = {} (M = {}) ---", n, m);
        measure_q("ShortInt[1..N]", &si);
        measure_q("FullSpanAP", &ap);
        measure_q("5Smooth", &sm);
        measure_q("RandomSparse", &rnd);
    }
    println!("elapsed {:.2}s", t0.elapsed().as_secs_f64());
}
