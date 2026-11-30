import Mathlib

namespace CubicChordFiniteDiff

/-- If `p` divides `a - b`, then `p` divides `a^3 - b^3`. -/
theorem dvd_cube_sub_of_dvd_sub {a b p : ℤ} (hp : p ∣ a - b) : p ∣ a ^ 3 - b ^ 3 := by
  have h : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  rw [h]
  exact dvd_mul_of_dvd_left hp _

/-- Normalized vertical coordinate of a cubic chord `(a - b) / p = h`. -/
theorem chord_vertical_identity {a b p h : ℤ} (hp : p ≠ 0) (ha : a = b + p * h) :
    (a ^ 3 - b ^ 3) / p = 3 * h * b ^ 2 + 3 * p * h ^ 2 * b + p ^ 2 * h ^ 3 := by
  subst ha
  have h_eq : (b + p * h) ^ 3 - b ^ 3 = p * (3 * h * b ^ 2 + 3 * p * h ^ 2 * b + p ^ 2 * h ^ 3) := by
    ring
  rw [h_eq, Int.mul_ediv_cancel_left _ hp]

/-- Strict monotonicity / endpoint uniqueness for normalized cubic chords with `p > 0, h > 0, b > 0`. -/
theorem chord_endpoint_unique {p h b₁ b₂ : ℤ} (hp : 0 < p) (hh : 0 < h)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (heq : 3 * h * b₁ ^ 2 + 3 * p * h ^ 2 * b₁ + p ^ 2 * h ^ 3 =
           3 * h * b₂ ^ 2 + 3 * p * h ^ 2 * b₂ + p ^ 2 * h ^ 3) :
    b₁ = b₂ := by
  have h_diff : 3 * h * (b₁ - b₂) * (b₁ + b₂ + p * h) = 0 := by linarith
  have h_pos1 : 0 < 3 * h := by omega
  have h_pos2 : 0 < b₁ + b₂ + p * h := by nlinarith
  rcases mul_eq_zero.mp h_diff with h_left | h_right
  · rcases mul_eq_zero.mp h_left with h3h | hsub
    · omega
    · omega
  · omega

/-- Exact factorization of the vertical difference between two parallel cubic chords
    shifted by `w` at step `p * h`. -/
theorem vertical_diff_factor (b w p h : ℤ) :
    ((b + w + p * h) ^ 3 - (b + w) ^ 3) - ((b + p * h) ^ 3 - b ^ 3) =
      3 * p * h * w * (2 * b + w + p * h) := by
  ring

/-- Normalized vertical difference `(k₂ - k₁)` after dividing by `p ≠ 0`. -/
theorem normalized_vertical_diff_factor {b w p h : ℤ} (hp : p ≠ 0) :
    ((b + w + p * h) ^ 3 - (b + w) ^ 3) / p - ((b + p * h) ^ 3 - b ^ 3) / p =
      3 * h * w * (2 * b + w + p * h) := by
  have h1 : (b + w + p * h) ^ 3 - (b + w) ^ 3 =
      p * (3 * h * (b + w) ^ 2 + 3 * p * h ^ 2 * (b + w) + p ^ 2 * h ^ 3) := by ring
  have h2 : (b + p * h) ^ 3 - b ^ 3 =
      p * (3 * h * b ^ 2 + 3 * p * h ^ 2 * b + p ^ 2 * h ^ 3) := by ring
  rw [h1, h2, Int.mul_ediv_cancel_left _ hp, Int.mul_ediv_cancel_left _ hp]
  ring

/-- Nonvanishing of the vertical difference when `p > 0, h > 0, b > 0, b + w > 0, w ≠ 0`. -/
theorem vertical_diff_ne_zero {b w p h : ℤ} (hp : 0 < p) (hh : 0 < h)
    (hb : 0 < b) (hbw : 0 < b + w) (hw : w ≠ 0) :
    3 * h * w * (2 * b + w + p * h) ≠ 0 := by
  have h_sum : 0 < 2 * b + w + p * h := by nlinarith
  intro hzero
  rcases mul_eq_zero.mp hzero with h_left | h_right
  · rcases mul_eq_zero.mp h_left with h3h | hw0
    · omega
    · exact hw hw0
  · omega

/-- Divisibility and uniqueness of the base point `b` from `3 * h * w * (2 * b + w + p * h) = t`. -/
theorem vertical_diff_dvd_and_unique {b₁ b₂ w p h t : ℤ} (hh : h ≠ 0) (hw : w ≠ 0)
    (h1 : 3 * h * w * (2 * b₁ + w + p * h) = t)
    (h2 : 3 * h * w * (2 * b₂ + w + p * h) = t) :
    h ∣ t ∧ w ∣ t ∧ b₁ = b₂ := by
  have hdvd_h : h ∣ t := ⟨3 * w * (2 * b₁ + w + p * h), by rw [← h1]; ring⟩
  have hdvd_w : w ∣ t := ⟨3 * h * (2 * b₁ + w + p * h), by rw [← h1]; ring⟩
  have h_eq : 3 * h * w * (2 * (b₁ - b₂)) = 0 := by linarith
  have hb : b₁ = b₂ := by
    rcases mul_eq_zero.mp h_eq with h_left | h_right
    · rcases mul_eq_zero.mp h_left with h3h | hw0
      · omega
      · exact absurd hw0 hw
    · omega
  exact ⟨hdvd_h, hdvd_w, hb⟩

end CubicChordFiniteDiff
