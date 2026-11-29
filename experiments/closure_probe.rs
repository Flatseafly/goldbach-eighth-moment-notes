use std::collections::{HashMap, HashSet};
use std::time::Instant;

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

#[inline]
fn exact_cuberoot(v: i128) -> Option<i64> {
    if v <= 0 {
        return None;
    }
    let approx = (v as f64).cbrt().round() as i128;
    for cand in (approx - 2)..=(approx + 2) {
        if cand > 0 && cand * cand * cand == v {
            return Some(cand as i64);
        }
    }
    None
}

fn eval_closure(b: &[i64], m_height: i64) -> (usize, usize) {
    let m = b.len();
    let b_set: HashSet<i64> = b.iter().copied().collect();
    let cubes: Vec<i128> = b.iter().map(|&x| (x as i128).pow(3)).collect();

    let mut four_sums: Vec<(i128, u32)> = Vec::new();
    for i in 0..m {
        for j in (i + 1)..m {
            for k in (j + 1)..m {
                for l in (k + 1)..m {
                    let s = cubes[i] + cubes[j] + cubes[k] + cubes[l];
                    let mask = (1u32 << i) | (1u32 << j) | (1u32 << k) | (1u32 << l);
                    four_sums.push((s, mask));
                }
            }
        }
    }

    let mut three_sums: Vec<(i128, u32)> = Vec::new();
    for i in 0..m {
        for j in (i + 1)..m {
            for k in (j + 1)..m {
                let s = cubes[i] + cubes[j] + cubes[k];
                let mask = (1u32 << i) | (1u32 << j) | (1u32 << k);
                three_sums.push((s, mask));
            }
        }
    }

    let mut closure: HashSet<i64> = HashSet::new();
    let mut hits = 0usize;
    for &(s4, m4) in &four_sums {
        for &(s3, m3) in &three_sums {
            if (m4 & m3) != 0 {
                continue;
            }
            let v = s4 - s3;
            if v <= 0 {
                continue;
            }
            if let Some(x) = exact_cuberoot(v) {
                if x <= m_height && !b_set.contains(&x) {
                    hits += 1;
                    closure.insert(x);
                }
            }
        }
    }
    (closure.len(), hits)
}

fn report(label: &str, b: &[i64], m_height: i64) {
    let (cl, hits) = eval_closure(b, m_height);
    let m = b.len() as f64;
    let j_score = (cl as f64) / m.powf(3.5);
    let gamma = ((1 + cl) as f64).ln() / m.ln();
    println!(
        "{:<18} m={:<2} M={:<10} | |C_M(B)|={:<5} (total_hits={:<6}) | J_closure={:.5} | gamma={:.4}",
        label, b.len(), m_height, cl, hits, j_score, gamma
    );
}

fn sa_closure(m: usize, m_height: i64, steps: usize, seed: u64, init_kind: &str) -> Vec<i64> {
    let mut rng = Rng(seed);
    let mut set = HashSet::new();
    let mut b: Vec<i64> = Vec::with_capacity(m);
    if init_kind == "short" {
        for i in 1..=(m as i64) {
            set.insert(i);
            b.push(i);
        }
    } else if init_kind == "smooth" {
        let mut v = Vec::new();
        let mut p2 = 1i64;
        while p2 <= m_height {
            let mut p3 = p2;
            while p3 <= m_height {
                let mut p5 = p3;
                while p5 <= m_height {
                    v.push(p5);
                    if p5 > m_height / 5 { break; }
                    p5 *= 5;
                }
                if p3 > m_height / 3 { break; }
                p3 *= 3;
            }
            if p2 > m_height / 2 { break; }
            p2 *= 2;
        }
        v.sort_unstable();
        for x in v.into_iter().take(m) {
            set.insert(x);
            b.push(x);
        }
    } else {
        // 先取较小范围随机集避免初始完全 0 命中，再允许往全 [1, M] 跳
        let span = (m * m * 2).min(m_height as usize);
        while b.len() < m {
            let x = (rng.range(span) + 1) as i64;
            if set.insert(x) { b.push(x); }
        }
    }

    let (mut cur_cl, _) = eval_closure(&b, m_height);
    let mut best_cl = cur_cl;
    let mut best_b = b.clone();

    for step in 0..steps {
        let temp = (2.0 * (1.0 - (step as f64) / (steps as f64))).max(0.05);
        let idx = rng.range(m);
        let old_x = b[idx];
        // 混合局部微调、倍数缩放和全区间跳跃，避免掉死在大跨度 0 梯度平原
        let mode = rng.range(10);
        let new_x = if mode < 4 {
            // 小范围微调或附近元素
            let base = b[rng.range(m)];
            let delta = (rng.range(25) as i64) - 12;
            (base + delta).clamp(1, m_height)
        } else if mode < 7 {
            // 在 [1, min(M, m^3 * 2)] 中选，容易碰撞生成立方
            let cap = (m_height as usize).min(m * m * m * 2);
            (rng.range(cap) + 1) as i64
        } else {
            // 全域 [1, M]
            (rng.range(m_height as usize) + 1) as i64
        };
        if set.contains(&new_x) { continue; }

        b[idx] = new_x;
        set.remove(&old_x);
        set.insert(new_x);
        let (new_cl, _) = eval_closure(&b, m_height);

        let diff = (new_cl as f64) - (cur_cl as f64);
        if diff >= 0.0 || rng.f01() < (diff / temp).exp() {
            cur_cl = new_cl;
            if cur_cl > best_cl {
                best_cl = cur_cl;
                best_b = b.clone();
            }
        } else {
            set.remove(&new_x);
            set.insert(old_x);
            b[idx] = old_x;
        }
    }
    best_b.sort_unstable();
    best_b
}

fn main() {
    let t0 = Instant::now();

    for &(m, steps) in &[(12usize, 8000usize), (16usize, 1000usize)] {
        let m_height = (m as i64).pow(7);
        println!("=== Critical Window: m={} M=m^7={} (m^3.5={:.1}) ===", m, m_height, (m as f64).powf(3.5));

        let si: Vec<i64> = (1..=(m as i64)).collect();
        report("ShortInt[1..m]", &si, m_height);

        let sm = {
            let mut v = Vec::new();
            let mut p2 = 1i64;
            while p2 <= m_height {
                let mut p3 = p2;
                while p3 <= m_height {
                    let mut p5 = p3;
                    while p5 <= m_height {
                        v.push(p5);
                        if p5 > m_height / 5 { break; }
                        p5 *= 5;
                    }
                    if p3 > m_height / 3 { break; }
                    p3 *= 3;
                }
                if p2 > m_height / 2 { break; }
                p2 *= 2;
            }
            v.sort_unstable();
            v.truncate(m);
            v
        };
        report("5Smooth", &sm, m_height);

        let sa_short = sa_closure(m, m_height, steps, 101 + m as u64, "short");
        report("SA_from_Short", &sa_short, m_height);
        println!("  best(from_Short): {:?}", &sa_short);

        let sa_rand = sa_closure(m, m_height, steps, 202 + m as u64, "rand");
        report("SA_from_Rand", &sa_rand, m_height);
        println!("  best(from_Rand): {:?}", &sa_rand);
    }

    // m=20 做静态基线检查
    let m20 = 20usize;
    let mh20 = 20i64.pow(7);
    println!("=== Critical Window: m=20 M=m^7={} (m^3.5={:.1}) ===", mh20, (20f64).powf(3.5));
    let si20: Vec<i64> = (1..=20).collect();
    report("ShortInt[1..20]", &si20, mh20);

    // 另外测试：如果按比例放大或取 Euler/Mahler 型混合小种子如 2,3,5 幂次混合
    let mut sm20 = Vec::new();
    let mut p2 = 1i64;
    while p2 <= mh20 {
        let mut p3 = p2;
        while p3 <= mh20 {
            let mut p5 = p3;
            while p5 <= mh20 {
                sm20.push(p5);
                if p5 > mh20 / 5 { break; }
                p5 *= 5;
            }
            if p3 > mh20 / 3 { break; }
            p3 *= 3;
        }
        if p2 > mh20 / 2 { break; }
        p2 *= 2;
    }
    sm20.sort_unstable();
    sm20.truncate(20);
    report("5Smooth", &sm20, mh20);

    let _ = HashMap::<i64, i64>::new();
    println!("elapsed {:.2}s", t0.elapsed().as_secs_f64());
}
