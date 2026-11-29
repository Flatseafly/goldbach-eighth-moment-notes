use std::collections::{HashMap, HashSet};
use std::time::Instant;

fn eval_e4(a: &[i64]) -> (u64, u64, usize) {
    let mut vals: Vec<i64> = a.iter().map(|&x| x * x * x).collect();
    vals.sort_unstable();
    let n = vals.len();
    let mut pair_sums: HashMap<i64, Vec<(usize, usize)>> = HashMap::new();
    for i in 0..n {
        for j in 0..n {
            let s = vals[i] + vals[j];
            pair_sums.entry(s).or_default().push((i, j));
        }
    }
    let mut r2: HashMap<i64, u64> = HashMap::new();
    for (&s, ps) in &pair_sums {
        for &(i, j) in ps {
            let _ = (i, j);
        }
        *r2.entry(s).or_insert(0) = ps.len() as u64;
    }
    let mut quad_sums: HashMap<i64, u64> = HashMap::new();
    let keys: Vec<(i64, u64)> = r2.iter().map(|(&k, &v)| (k, v)).collect();
    for &(s1, c1) in &keys {
        for &(s2, c2) in &keys {
            *quad_sums.entry(s1 + s2).or_insert(0) += c1 * c2;
        }
    }
    let e4_all: u64 = quad_sums.values().map(|&c| c * c).sum();

    // 计算无公共坐标近似/去重非退化与差集比 |V-V|/|V|
    let mut uniq_v: Vec<i64> = vals.clone();
    uniq_v.dedup();
    let mut diffs: HashSet<i64> = HashSet::new();
    for &u in &uniq_v {
        for &v in &uniq_v {
            diffs.insert(u - v);
        }
    }

    // 计算真 8-distinct（8个坐标两两不同）的解数在 E4 中占比（采样/小N精确）
    let mut e4_8dist = 0u64;
    if n <= 70 {
        let mut p_distinct: HashMap<i64, Vec<(usize, usize)>> = HashMap::new();
        for i in 0..n {
            for j in (i + 1)..n {
                p_distinct.entry(vals[i] + vals[j]).or_default().push((i, j));
            }
        }
        let mut q_distinct: HashMap<i64, Vec<[usize; 4]>> = HashMap::new();
        let pkeys: Vec<i64> = p_distinct.keys().copied().collect();
        for &s1 in &pkeys {
            let v1 = &p_distinct[&s1];
            for &s2 in &pkeys {
                if s1 > s2 { continue; }
                let v2 = &p_distinct[&s2];
                for &(a1, a2) in v1 {
                    for &(b1, b2) in v2 {
                        if a2 < b1 || (s1 < s2 && a1 != b1 && a1 != b2 && a2 != b1 && a2 != b2) {
                            let mut arr = [a1, a2, b1, b2];
                            arr.sort_unstable();
                            if arr[0] < arr[1] && arr[1] < arr[2] && arr[2] < arr[3] {
                                // 仅统计 strictly ordered (24 排列因子后乘回) 或去重
                                q_distinct.entry(s1 + s2).or_default().push(arr);
                            }
                        }
                    }
                }
            }
        }
        for (_, mut list) in q_distinct {
            list.sort_unstable();
            list.dedup();
            let k = list.len();
            if k < 2 { continue; }
            for i in 0..k {
                for j in (i + 1)..k {
                    let x = list[i];
                    let y = list[j];
                    let mut disjoint = true;
                    for &xi in &x {
                        for &yj in &y {
                            if xi == yj { disjoint = false; break; }
                        }
                        if !disjoint { break; }
                    }
                    if disjoint {
                        // unordered pair of 4-sets -> 2 * (4!)^2 = 1152 ordered 8-tuples
                        e4_8dist += 1152;
                    }
                }
            }
        }
    }
    (e4_all, e4_8dist, diffs.len())
}

fn build_sec15(m: i64) -> Vec<i64> {
    let t0 = (m + 1) / 2;
    let l = (m as f64).sqrt().floor() as i64;
    let mut s = HashSet::new();
    for t in t0..=m {
        for j in 1..=l {
            s.insert(t * t * t + j);
        }
    }
    let mut v: Vec<i64> = s.into_iter().collect();
    v.sort_unstable();
    v
}

fn build_short_ap(n: usize) -> Vec<i64> {
    (1..=(n as i64)).collect()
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
    let t_start = Instant::now();
    for &m in &[10i64, 16, 20, 25] {
        let a_sec15 = build_sec15(m);
        let n = a_sec15.len();
        let max_a = *a_sec15.last().unwrap();
        let (e4_all, e4_d8, diff_sz) = eval_e4(&a_sec15);
        let nf = n as f64;

        let a_si = build_short_ap(n);
        let (si_all, si_d8, si_diff) = eval_e4(&a_si);

        let a_sm = build_5smooth(n);
        let (sm_all, sm_d8, sm_diff) = eval_e4(&a_sm);

        println!(
            "m={} N={} M_sec15={}: Sec15 E4_all={:.4}N^5 (8dist={:.5}N^5, |V-V|/N={:.2}) | ShortInt E4={:.4}N^5 (8dist={:.5}N^5) | 5Smooth E4={:.4}N^5 (8dist={:.5}N^5, |V-V|/N={:.2})",
            m, n, max_a,
            e4_all as f64 / nf.powi(5), e4_d8 as f64 / nf.powi(5), diff_sz as f64 / nf,
            si_all as f64 / nf.powi(5), si_d8 as f64 / nf.powi(5),
            sm_all as f64 / nf.powi(5), sm_d8 as f64 / nf.powi(5), sm_diff as f64 / nf,
        );
        let _ = (si_diff, sm_diff);
    }
    println!("elapsed {:.2}s", t_start.elapsed().as_secs_f64());
}
