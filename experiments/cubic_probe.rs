use std::collections::HashSet;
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

#[derive(Clone, Copy)]
struct Quad {
    sum: u64,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
}

// Compute exact ordered E4 (all solutions, including repetitions/diagonals)
// and E4_distinct4 (both sides have 4 distinct elements, unweighted unordered sets,
// plus irreducible count: 8 distinct elements, no pair sum match, no pair square-sum match).
fn evaluate(arr: &[u32], count_irred: bool) -> (u64, u64) {
    let n = arr.len();
    let cubes: Vec<u64> = arr.iter().map(|&x| (x as u64) * (x as u64) * (x as u64)).collect();

    // 1. Exact ordered E4 via unordered multiset 4-tuples
    let mut all_sums: Vec<(u64, u64)> = Vec::with_capacity(n * n * n * n / 24 + n * n * n / 6 + 64);
    for i in 0..n {
        let ci = cubes[i];
        for j in i..n {
            let cij = ci + cubes[j];
            for k in j..n {
                let cijk = cij + cubes[k];
                for l in k..n {
                    let s = cijk + cubes[l];
                    let w: u64 = if i == j && j == k && k == l {
                        1
                    } else if (i == j && j == k) || (j == k && k == l) {
                        4
                    } else if i == j && k == l {
                        6
                    } else if i == j || j == k || k == l {
                        12
                    } else {
                        24
                    };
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

    if !count_irred {
        return (e4_all, 0);
    }

    // 2. Irreducible 8-distinct collisions without matching pair sums or pair square sums
    let mut quads: Vec<Quad> = Vec::with_capacity(n * n * n * n / 24 + 16);
    for i in 0..n {
        let ci = cubes[i];
        let ai = arr[i];
        for j in (i + 1)..n {
            let cij = ci + cubes[j];
            let aj = arr[j];
            for k in (j + 1)..n {
                let cijk = cij + cubes[k];
                let ak = arr[k];
                for l in (k + 1)..n {
                    quads.push(Quad {
                        sum: cijk + cubes[l],
                        a: ai,
                        b: aj,
                        c: ak,
                        d: arr[l],
                    });
                }
            }
        }
    }
    quads.sort_unstable_by_key(|q| q.sum);

    let mut e4_irred_unordered: u64 = 0;
    let mut pos = 0;
    while pos < quads.len() {
        let s = quads[pos].sum;
        let start = pos;
        while pos < quads.len() && quads[pos].sum == s {
            pos += 1;
        }
        let end = pos;
        if end - start < 2 {
            continue;
        }
        for p in start..end {
            let q1 = &quads[p];
            let x = [q1.a, q1.b, q1.c, q1.d];
            let x_pair_sums = [
                x[0] + x[1], x[0] + x[2], x[0] + x[3],
                x[1] + x[2], x[1] + x[3], x[2] + x[3],
            ];
            let x_pair_sqs = [
                (x[0] as u64)*(x[0] as u64) + (x[1] as u64)*(x[1] as u64),
                (x[0] as u64)*(x[0] as u64) + (x[2] as u64)*(x[2] as u64),
                (x[0] as u64)*(x[0] as u64) + (x[3] as u64)*(x[3] as u64),
                (x[1] as u64)*(x[1] as u64) + (x[2] as u64)*(x[2] as u64),
                (x[1] as u64)*(x[1] as u64) + (x[3] as u64)*(x[3] as u64),
                (x[2] as u64)*(x[2] as u64) + (x[3] as u64)*(x[3] as u64),
            ];
            for q in (p + 1)..end {
                let q2 = &quads[q];
                let y = [q2.a, q2.b, q2.c, q2.d];
                // check 8 distinct
                let mut disjoint = true;
                for &xi in &x {
                    if xi == y[0] || xi == y[1] || xi == y[2] || xi == y[3] {
                        disjoint = false;
                        break;
                    }
                }
                if !disjoint {
                    continue;
                }
                let y_pair_sums = [
                    y[0] + y[1], y[0] + y[2], y[0] + y[3],
                    y[1] + y[2], y[1] + y[3], y[2] + y[3],
                ];
                let mut bad = false;
                'outer_sum: for &sx in &x_pair_sums {
                    for &sy in &y_pair_sums {
                        if sx == sy {
                            bad = true;
                            break 'outer_sum;
                        }
                    }
                }
                if bad {
                    continue;
                }
                let y_pair_sqs = [
                    (y[0] as u64)*(y[0] as u64) + (y[1] as u64)*(y[1] as u64),
                    (y[0] as u64)*(y[0] as u64) + (y[2] as u64)*(y[2] as u64),
                    (y[0] as u64)*(y[0] as u64) + (y[3] as u64)*(y[3] as u64),
                    (y[1] as u64)*(y[1] as u64) + (y[2] as u64)*(y[2] as u64),
                    (y[1] as u64)*(y[1] as u64) + (y[3] as u64)*(y[3] as u64),
                    (y[2] as u64)*(y[2] as u64) + (y[3] as u64)*(y[3] as u64),
                ];
                'outer_sq: for &sx in &x_pair_sqs {
                    for &sy in &y_pair_sqs {
                        if sx == sy {
                            bad = true;
                            break 'outer_sq;
                        }
                    }
                }
                if !bad {
                    e4_irred_unordered += 1;
                }
            }
        }
    }
    // Each unordered pair {X, Y} gives 2 * 24 * 24 = 1152 ordered 8-tuples
    (e4_all, e4_irred_unordered * 1152)
}

// Fast proxy for SA: only distinct 4-tuples, sum_s c_4(s)^2 minus 24 * C(N,4),
// or directly exact E4_irred for small N (N<=32)
fn eval_irred_fast(arr: &[u32]) -> u64 {
    evaluate(arr, true).1
}

fn eval_distinct4_excess(arr: &[u32]) -> u64 {
    let n = arr.len();
    let cubes: Vec<u64> = arr.iter().map(|&x| (x as u64) * (x as u64) * (x as u64)).collect();
    let mut sums: Vec<u64> = Vec::with_capacity(n * n * n * n / 24 + 16);
    for i in 0..n {
        let ci = cubes[i];
        for j in (i + 1)..n {
            let cij = ci + cubes[j];
            for k in (j + 1)..n {
                let cijk = cij + cubes[k];
                for l in (k + 1)..n {
                    sums.push(cijk + cubes[l]);
                }
            }
        }
    }
    sums.sort_unstable();
    let mut excess: u64 = 0;
    let mut pos = 0;
    while pos < sums.len() {
        let s = sums[pos];
        let start = pos;
        while pos < sums.len() && sums[pos] == s {
            pos += 1;
        }
        let cnt = (pos - start) as u64;
        if cnt > 1 {
            excess += cnt * (cnt - 1) / 2;
        }
    }
    excess
}

fn analyze_set(name: &str, m: u32, arr: &[u32]) {
    let (e4_all, e4_irred) = evaluate(arr, true);
    let n = arr.len() as f64;
    let n5 = n.powi(5);
    // diff set size
    let mut diffs: Vec<i64> = Vec::with_capacity(arr.len() * arr.len());
    for &x in arr {
        for &y in arr {
            diffs.push((x as i64) - (y as i64));
        }
    }
    diffs.sort_unstable();
    diffs.dedup();
    let mut cdiffs: Vec<i64> = Vec::with_capacity(arr.len() * arr.len());
    for &x in arr {
        let x3 = (x as i64) * (x as i64) * (x as i64);
        for &y in arr {
            let y3 = (y as i64) * (y as i64) * (y as i64);
            cdiffs.push(x3 - y3);
        }
    }
    cdiffs.sort_unstable();
    cdiffs.dedup();

    println!(
        "{:<24} | M={:<5} N={:<3} | E4_all={:<11} (/{:.2} N^5) | E4_irred={:<10} (/{:.4} N^5) | |A-A|={:<4} |A^3-A^3|={:<5}",
        name, m, arr.len(), e4_all, (e4_all as f64) / n5, e4_irred, (e4_irred as f64) / n5, diffs.len(), cdiffs.len()
    );
}

fn run_sa(m: u32, n: usize, steps: usize, seed: u64, optimize_irred: bool) -> Vec<u32> {
    let mut rng = Rng(seed);
    let mut used = vec![false; (m as usize) + 1];
    let mut arr = Vec::with_capacity(n);
    while arr.len() < n {
        let v = (rng.gen_range(m as usize) + 1) as u32;
        if !used[v as usize] {
            used[v as usize] = true;
            arr.push(v);
        }
    }
    arr.sort_unstable();
    let mut cur_score = if optimize_irred {
        eval_irred_fast(&arr) as f64
    } else {
        eval_distinct4_excess(&arr) as f64
    };
    let mut best_arr = arr.clone();
    let mut best_score = cur_score;

    let t0 = (cur_score.max(100.0)) * 0.15;
    let t1 = 1.0_f64;

    for step in 0..steps {
        let frac = (step as f64) / (steps as f64);
        let temp = t0 * (t1 / t0).powf(frac);

        let pos = rng.gen_range(n);
        let old_v = arr[pos];
        // Mix global move and local/structured jump
        let new_v = if rng.gen_range(4) == 0 {
            let delta = (rng.gen_range(41) as i32) - 20;
            let cand = (old_v as i32) + delta;
            if cand >= 1 && cand <= (m as i32) && !used[cand as usize] {
                cand as u32
            } else {
                loop {
                    let v = (rng.gen_range(m as usize) + 1) as u32;
                    if !used[v as usize] { break v; }
                }
            }
        } else {
            loop {
                let v = (rng.gen_range(m as usize) + 1) as u32;
                if !used[v as usize] { break v; }
            }
        };

        used[old_v as usize] = false;
        used[new_v as usize] = true;
        arr[pos] = new_v;

        let new_score = if optimize_irred {
            eval_irred_fast(&arr) as f64
        } else {
            eval_distinct4_excess(&arr) as f64
        };

        let diff = new_score - cur_score;
        if diff >= 0.0 || rng.gen_f64() < (diff / temp).exp() {
            cur_score = new_score;
            if new_score > best_score {
                best_score = new_score;
                best_arr = arr.clone();
            }
        } else {
            used[new_v as usize] = false;
            used[old_v as usize] = true;
            arr[pos] = old_v;
        }
    }
    best_arr.sort_unstable();
    best_arr
}

fn main() {
    let t_start = Instant::now();
    println!("=== PART 1: Baseline Known Constructions Across Scales ===");
    for &(m, n) in &[(400u32, 20usize), (900, 30), (1600, 40), (2500, 50)] {
        // 1. Short interval [1, N]
        let short_low: Vec<u32> = (1..=(n as u32)).collect();
        analyze_set("ShortInterval [1..N]", m, &short_low);

        // 2. High interval [M-N+1..M]
        let short_high: Vec<u32> = ((m - (n as u32) + 1)..=m).collect();
        analyze_set("ShortInterval [M-N+1..M]", m, &short_high);

        // 3. Arithmetic progression step = floor(M/N)
        let step = (m / (n as u32)).max(1);
        let ap: Vec<u32> = (0..(n as u32)).map(|i| 1 + i * step).collect();
        analyze_set("FullSpan AP", m, &ap);

        // 4. Random sparse set
        let mut rng = Rng(12345 + m as u64);
        let mut set = HashSet::new();
        while set.len() < n {
            set.insert((rng.gen_range(m as usize) + 1) as u32);
        }
        let mut rnd_v: Vec<u32> = set.into_iter().collect();
        rnd_v.sort_unstable();
        analyze_set("Random Sparse", m, &rnd_v);

        // 5. Quadratic image family Q(i) = i^2 + i + 1 (wrapped/capped)
        let mut qset = HashSet::new();
        let mut i = 1u32;
        while qset.len() < n && i * i <= m {
            let v = i * i;
            if v <= m { qset.insert(v); }
            i += 1;
        }
        let mut j = 1u32;
        while qset.len() < n && j <= m {
            if j * j + 1 <= m { qset.insert(j * j + 1); }
            j += 1;
        }
        let mut qv: Vec<u32> = qset.into_iter().collect();
        qv.sort_unstable();
        analyze_set("Quad-Image Mix", m, &qv);

        // 6. Multiplicative geometric union (powers of 2 & 3 times small bases)
        let mut mset = HashSet::new();
        'outer: for &base in &[1u32, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30] {
            let mut v = base;
            while v <= m {
                mset.insert(v);
                if mset.len() >= n { break 'outer; }
                v *= 2;
            }
        }
        let mut k = 1u32;
        while mset.len() < n {
            mset.insert(k);
            k += 1;
        }
        let mut mv: Vec<u32> = mset.into_iter().collect();
        mv.sort_unstable();
        analyze_set("Geom Pow2-Chains", m, &mv);
    }

    println!("\n=== PART 2: Simulated Annealing Maximizing E4_irred ===");
    for &(m, n, steps) in &[(400u32, 20usize, 8000usize), (900, 30, 3000), (1600, 40, 1000)] {
        let best = run_sa(m, n, steps, 9999 + m as u64, true);
        analyze_set("SA_Max_E4_irred", m, &best);
        println!("  SA A = {:?}", best);
        let diffs_adj: Vec<u32> = best.windows(2).map(|w| w[1] - w[0]).collect();
        println!("  SA gaps = {:?}", diffs_adj);
    }

    println!("\n=== PART 3: Simulated Annealing Maximizing Distinct-4 Collisions (M=1600, N=40 & M=2500, N=50) ===");
    for &(m, n, steps) in &[(1600u32, 40usize, 15000usize), (2500, 50, 8000)] {
        let best = run_sa(m, n, steps, 7777 + m as u64, false);
        analyze_set("SA_Max_D4_excess", m, &best);
        println!("  SA A = {:?}", best);
    }

    println!("\nElapsed: {:.2}s", t_start.elapsed().as_secs_f64());
}
