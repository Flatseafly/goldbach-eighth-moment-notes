import Mathlib

namespace GoldbachEighthMoment.Rounds33to34

/-- **Round 34 Theorem 38 (Algebraic Core, Eq. 291)**:
If `x₁ - y₁ + x₂ - y₂ = ℓ` and `x₁^3 - y₁^3 + x₂^3 - y₂^3 = c`, then
`3 * (x₂ - y₁) * (x₂ - y₂) * (-y₁ - y₂) = (ℓ - x₁)^3 - c + x₁^3`. -/
theorem chord_sum_cubic_factor {x₁ y₁ x₂ y₂ ℓ c : ℤ}
    (h1 : x₁ - y₁ + x₂ - y₂ = ℓ)
    (h3 : x₁ ^ 3 - y₁ ^ 3 + x₂ ^ 3 - y₂ ^ 3 = c) :
    3 * (x₂ - y₁) * (x₂ - y₂) * (-y₁ - y₂) = (ℓ - x₁) ^ 3 - c + x₁ ^ 3 := by
  have ha : -y₁ + x₂ - y₂ = ℓ - x₁ := by linarith
  have hc : (-y₁) ^ 3 + x₂ ^ 3 + (-y₂) ^ 3 = c - x₁ ^ 3 := by
    calc (-y₁) ^ 3 + x₂ ^ 3 + (-y₂) ^ 3
      _ = (x₁ ^ 3 - y₁ ^ 3 + x₂ ^ 3 - y₂ ^ 3) - x₁ ^ 3 := by ring
      _ = c - x₁ ^ 3 := by rw [h3]
  have hid : (-y₁ + x₂ + (-y₂)) ^ 3 - ((-y₁) ^ 3 + x₂ ^ 3 + (-y₂) ^ 3) =
      3 * (-y₁ + x₂) * (x₂ + (-y₂)) * ((-y₂) + (-y₁)) := by ring
  have hsub : ℓ - x₁ = -y₁ + x₂ + (-y₂) := by linarith
  calc 3 * (x₂ - y₁) * (x₂ - y₂) * (-y₁ - y₂)
    _ = 3 * (-y₁ + x₂) * (x₂ + (-y₂)) * ((-y₂) + (-y₁)) := by ring
    _ = (-y₁ + x₂ + (-y₂)) ^ 3 - ((-y₁) ^ 3 + x₂ ^ 3 + (-y₂) ^ 3) := hid.symm
    _ = (ℓ - x₁) ^ 3 - (c - x₁ ^ 3) := by rw [← hsub, hc]
    _ = (ℓ - x₁) ^ 3 - c + x₁ ^ 3 := by ring

/-- **Round 34 Theorem 38 (Pairwise-Sum Recovery)**:
Three integers `a, b, d` are uniquely determined by their pairwise sums `a + b`, `b + d`, `d + a`. -/
theorem eq_of_pairwise_sums_eq {a b d a' b' d' : ℤ}
    (h1 : a + b = a' + b') (h2 : b + d = b' + d') (h3 : d + a = d' + a') :
    a = a' ∧ b = b' ∧ d = d' := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Round 34 Theorem 46 (Complement Divisor Containment, Eq. 331)**:
For any integers `t, a, b`, `gcd (t + a) (t + b)` divides `a - b`. -/
theorem gcd_add_dvd_sub (t a b : ℤ) :
    (Int.gcd (t + a) (t + b) : ℤ) ∣ (a - b) := by
  have hd1 : (Int.gcd (t + a) (t + b) : ℤ) ∣ (t + a) := Int.gcd_dvd_left (t + a) (t + b)
  have hd2 : (Int.gcd (t + a) (t + b) : ℤ) ∣ (t + b) := Int.gcd_dvd_right (t + a) (t + b)
  have hsub : a - b = (t + a) - (t + b) := by ring
  rw [hsub]
  exact dvd_sub hd1 hd2

/-- **Round 33 Lemma 35 (Weighted Hyperplane Separation ≥ 7/10)**:
For any nonnegative weights `w : (Fin 4 → Bool) → ℝ` on the 15 nonzero Boolean vertices,
at least one of the 8 hyperplanes `∑ i, n i * (if v i then 1 else 0) = 0`
(4 permutations of `(1,1,1,-1)` and 4 permutations of `(1,1,1,-2)`)
captures at least `7 / 10` of the total nonzero weight outside the hyperplane. -/
private def hpNormals : Fin 8 → (Fin 4 → ℤ)
  | 0 => ![ -1,  1,  1,  1]
  | 1 => ![  1, -1,  1,  1]
  | 2 => ![  1,  1, -1,  1]
  | 3 => ![  1,  1,  1, -1]
  | 4 => ![ -2,  1,  1,  1]
  | 5 => ![  1, -2,  1,  1]
  | 6 => ![  1,  1, -2,  1]
  | 7 => ![  1,  1,  1, -2]

private noncomputable def hpWeight : Fin 8 → ℝ
  | 0 => 3 / 20
  | 1 => 3 / 20
  | 2 => 3 / 20
  | 3 => 3 / 20
  | 4 => 1 / 10
  | 5 => 1 / 10
  | 6 => 1 / 10
  | 7 => 1 / 10

private def bDot (n : Fin 4 → ℤ) (v : Fin 4 → Bool) : ℤ :=
  ∑ i : Fin 4, n i * (if v i then 1 else 0)

private theorem hpWeight_sum : (∑ k : Fin 8, hpWeight k) = 1 := by
  simp [Fin.sum_univ_eight, hpWeight]
  norm_num

private theorem hpWeight_nonneg (k : Fin 8) : 0 ≤ hpWeight k := by
  fin_cases k <;> norm_num [hpWeight]

private theorem vertex_sep_ge_7_10 (v : Fin 4 → Bool) (hv : v ≠ fun _ => false) :
    (7 : ℝ) / 10 ≤ ∑ k : Fin 8, if bDot (hpNormals k) v ≠ 0 then hpWeight k else 0 := by
  have hbool : ∃ i : Fin 4, v i = true := by
    by_contra h
    push Not at h
    apply hv
    funext i
    cases hvi : v i
    · rfl
    · exact absurd hvi (h i)
  rcases hbool with ⟨i, hi⟩
  have hv0 : ∀ x : Bool, x = false ∨ x = true := by decide
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3
  all_goals
    try (
      have hfalse : v = (fun _ => false) := by
        funext j; fin_cases j <;> simp [h0, h1, h2, h3]
      exact absurd hfalse hv
    )
  all_goals
    simp only [Fin.sum_univ_eight, bDot, Fin.sum_univ_four, hpNormals, hpWeight,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      h0, h1, h2, h3]
    norm_num

theorem weighted_hyperplane_separation (w : (Fin 4 → Bool) → ℝ)
    (hw : ∀ v, 0 ≤ w v) :
    ∃ k : Fin 8,
      (7 : ℝ) / 10 * (∑ v ∈ Finset.univ.filter (fun v : Fin 4 → Bool => v ≠ fun _ => false), w v) ≤
        ∑ v ∈ Finset.univ.filter (fun v : Fin 4 → Bool => v ≠ fun _ => false),
          if bDot (hpNormals k) v ≠ 0 then w v else 0 := by
  let V := Finset.univ.filter (fun v : Fin 4 → Bool => v ≠ fun _ => false)
  let f : Fin 8 → ℝ := fun k => ∑ v ∈ V, if bDot (hpNormals k) v ≠ 0 then w v else 0
  have havg : (7 : ℝ) / 10 * (∑ v ∈ V, w v) ≤ ∑ k : Fin 8, hpWeight k * f k := by
    calc (7 : ℝ) / 10 * (∑ v ∈ V, w v)
      _ = ∑ v ∈ V, (7 : ℝ) / 10 * w v := by rw [Finset.mul_sum]
      _ ≤ ∑ v ∈ V, (∑ k : Fin 8, (if bDot (hpNormals k) v ≠ 0 then hpWeight k else 0)) * w v := by
          apply Finset.sum_le_sum
          intro v hv
          have hvnz : v ≠ fun _ => false := (Finset.mem_filter.mp hv).2
          exact mul_le_mul_of_nonneg_right (vertex_sep_ge_7_10 v hvnz) (hw v)
      _ = ∑ v ∈ V, ∑ k : Fin 8, hpWeight k * (if bDot (hpNormals k) v ≠ 0 then w v else 0) := by
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          split_ifs <;> ring
      _ = ∑ k : Fin 8, hpWeight k * f k := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          dsimp [f]
          rw [Finset.mul_sum]
  by_contra hnone
  push Not at hnone
  have hlt : ∑ k : Fin 8, hpWeight k * f k < ∑ k : Fin 8, hpWeight k * ((7 : ℝ) / 10 * ∑ v ∈ V, w v) := by
    apply Finset.sum_lt_sum
    · intro k _
      exact mul_le_mul_of_nonneg_left (le_of_lt (hnone k)) (hpWeight_nonneg k)
    · refine ⟨0, Finset.mem_univ _, ?_⟩
      exact mul_lt_mul_of_pos_left (hnone 0) (by norm_num [hpWeight])
  have hrhs : ∑ k : Fin 8, hpWeight k * ((7 : ℝ) / 10 * ∑ v ∈ V, w v) =
      (7 : ℝ) / 10 * ∑ v ∈ V, w v := by
    rw [← Finset.sum_mul, hpWeight_sum, one_mul]
  linarith

end GoldbachEighthMoment.Rounds33to34
