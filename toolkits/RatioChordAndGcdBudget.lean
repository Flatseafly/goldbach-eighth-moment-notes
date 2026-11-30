import Mathlib

namespace RatioChordAndGcdBudget

/-- Linear-projection cubic chord identity (T40):
    if `x - x' = b * t` and `y - y' = -a * t`, then
    `4 * (x^3 - y^3 - x'^3 + y'^3)` factors through `t` as a quadratic norm in `(x + x', y + y')`. -/
theorem linear_proj_cubic_diff_identity (x y x' y' a b t : ℤ)
    (hx : x - x' = b * t) (hy : y - y' = -(a * t)) :
    4 * ((x ^ 3 - y ^ 3) - (x' ^ 3 - y' ^ 3)) =
      t * (3 * b * (x + x') ^ 2 + 3 * a * (y + y') ^ 2 + (a ^ 3 + b ^ 3) * t ^ 2) := by
  have hx' : x = x' + b * t := by linarith
  have hy' : y = y' - a * t := by linarith
  rw [hx', hy']
  ring

/-- Proportional cubic chord identity (T43):
    if `x₁ - y₁ = b * g` and `x₂ - y₂ = a * g`, then
    `4 * (a * (x₁^3 - y₁^3) - b * (x₂^3 - y₂^3))` factors through `a * b * g`. -/
theorem proportional_cubic_diff_identity (x₁ y₁ x₂ y₂ a b g : ℤ)
    (h₁ : x₁ - y₁ = b * g) (h₂ : x₂ - y₂ = a * g) :
    4 * (a * (x₁ ^ 3 - y₁ ^ 3) - b * (x₂ ^ 3 - y₂ ^ 3)) =
      a * b * g * (3 * (x₁ + y₁ - (x₂ + y₂)) * (x₁ + y₁ + (x₂ + y₂)) + (b ^ 2 - a ^ 2) * g ^ 2) := by
  have hx₁ : x₁ = y₁ + b * g := by linarith
  have hx₂ : x₂ = y₂ + a * g := by linarith
  rw [hx₁, hx₂]
  ring

/-- Divisibility of `4 * v` by `g` for proportional cubic chords. -/
theorem proportional_step_dvd_four_v {x₁ y₁ x₂ y₂ a b g v : ℤ}
    (h₁ : x₁ - y₁ = b * g) (h₂ : x₂ - y₂ = a * g)
    (hv : v = a * (x₁ ^ 3 - y₁ ^ 3) - b * (x₂ ^ 3 - y₂ ^ 3)) :
    g ∣ 4 * v := by
  have hid := proportional_cubic_diff_identity x₁ y₁ x₂ y₂ a b g h₁ h₂
  rw [hv]
  refine ⟨a * b * (3 * (x₁ + y₁ - (x₂ + y₂)) * (x₁ + y₁ + (x₂ + y₂)) + (b ^ 2 - a ^ 2) * g ^ 2), ?_⟩
  linarith

/-- Exact divisor-factorization formula for the quadratic difference factor of proportional chords
    when `a > 0, b > 0, g ≠ 0`. -/
theorem proportional_quadratic_factor_eq_div {x₁ y₁ x₂ y₂ a b g v : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hg : g ≠ 0)
    (h₁ : x₁ - y₁ = b * g) (h₂ : x₂ - y₂ = a * g)
    (hv : v = a * (x₁ ^ 3 - y₁ ^ 3) - b * (x₂ ^ 3 - y₂ ^ 3)) :
    3 * (x₁ + y₁ - (x₂ + y₂)) * (x₁ + y₁ + (x₂ + y₂)) =
      (4 * v - a * b * (b ^ 2 - a ^ 2) * g ^ 3) / (a * b * g) := by
  have hid := proportional_cubic_diff_identity x₁ y₁ x₂ y₂ a b g h₁ h₂
  have habg : a * b * g ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ne_of_gt ha) (ne_of_gt hb)) hg
  have hmul : 4 * v - a * b * (b ^ 2 - a ^ 2) * g ^ 3 =
      (a * b * g) * (3 * (x₁ + y₁ - (x₂ + y₂)) * (x₁ + y₁ + (x₂ + y₂))) := by
    rw [hv]
    linarith
  rw [hmul, Int.mul_ediv_cancel_left _ habg]

/-- Exact cancellation of the `B^2` term for proportional chords in a common window `[B, B + W]`. -/
theorem proportional_window_linear_cancel (B ξ₁ η₁ ξ₂ η₂ a b : ℤ)
    (hprop : a * (ξ₁ - η₁) = b * (ξ₂ - η₂)) :
    a * ((B + ξ₁) ^ 3 - (B + η₁) ^ 3) - b * ((B + ξ₂) ^ 3 - (B + η₂) ^ 3) =
      3 * B * (a * (ξ₁ ^ 2 - η₁ ^ 2) - b * (ξ₂ ^ 2 - η₂ ^ 2)) +
        (a * (ξ₁ ^ 3 - η₁ ^ 3) - b * (ξ₂ ^ 3 - η₂ ^ 3)) := by
  have hexpand :
      a * ((B + ξ₁) ^ 3 - (B + η₁) ^ 3) - b * ((B + ξ₂) ^ 3 - (B + η₂) ^ 3) =
        3 * B ^ 2 * (a * (ξ₁ - η₁) - b * (ξ₂ - η₂)) +
        3 * B * (a * (ξ₁ ^ 2 - η₁ ^ 2) - b * (ξ₂ ^ 2 - η₂ ^ 2)) +
        (a * (ξ₁ ^ 3 - η₁ ^ 3) - b * (ξ₂ ^ 3 - η₂ ^ 3)) := by ring
  rw [hexpand, hprop, sub_self, mul_zero, zero_add]

/-- Quantitative `O(B * W^2 + W^3)` upper bound when `0 ≤ ξᵢ, ηᵢ ≤ W` and `0 ≤ B`. -/
theorem proportional_window_abs_bound {B W ξ₁ η₁ ξ₂ η₂ a b : ℤ}
    (hB : 0 ≤ B) (_hW : 0 ≤ W) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hξ₁ : 0 ≤ ξ₁) (hξ₁W : ξ₁ ≤ W) (hη₁ : 0 ≤ η₁) (hη₁W : η₁ ≤ W)
    (hξ₂ : 0 ≤ ξ₂) (hξ₂W : ξ₂ ≤ W) (hη₂ : 0 ≤ η₂) (hη₂W : η₂ ≤ W)
    (hprop : a * (ξ₁ - η₁) = b * (ξ₂ - η₂)) :
    |a * ((B + ξ₁) ^ 3 - (B + η₁) ^ 3) - b * ((B + ξ₂) ^ 3 - (B + η₂) ^ 3)| ≤
      3 * (a + b) * B * W ^ 2 + (a + b) * W ^ 3 := by
  rw [proportional_window_linear_cancel B ξ₁ η₁ ξ₂ η₂ a b hprop]
  have hsq1 : |ξ₁ ^ 2 - η₁ ^ 2| ≤ W ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hsq2 : |ξ₂ ^ 2 - η₂ ^ 2| ≤ W ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hcu1 : |ξ₁ ^ 3 - η₁ ^ 3| ≤ W ^ 3 := by
    have h1n : 0 ≤ ξ₁ ^ 3 := pow_nonneg hξ₁ 3
    have h1p : ξ₁ ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ hξ₁ hξ₁W 3
    have h2n : 0 ≤ η₁ ^ 3 := pow_nonneg hη₁ 3
    have h2p : η₁ ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ hη₁ hη₁W 3
    rw [abs_le]
    constructor <;> linarith
  have hcu2 : |ξ₂ ^ 3 - η₂ ^ 3| ≤ W ^ 3 := by
    have h1n : 0 ≤ ξ₂ ^ 3 := pow_nonneg hξ₂ 3
    have h1p : ξ₂ ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ hξ₂ hξ₂W 3
    have h2n : 0 ≤ η₂ ^ 3 := pow_nonneg hη₂ 3
    have h2p : η₂ ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ hη₂ hη₂W 3
    rw [abs_le]
    constructor <;> linarith
  have h1 : |3 * B * (a * (ξ₁ ^ 2 - η₁ ^ 2) - b * (ξ₂ ^ 2 - η₂ ^ 2))| ≤
      3 * (a + b) * B * W ^ 2 := by
    have hmid : |a * (ξ₁ ^ 2 - η₁ ^ 2) - b * (ξ₂ ^ 2 - η₂ ^ 2)| ≤ (a + b) * W ^ 2 := by
      calc |a * (ξ₁ ^ 2 - η₁ ^ 2) - b * (ξ₂ ^ 2 - η₂ ^ 2)|
          ≤ |a * (ξ₁ ^ 2 - η₁ ^ 2)| + |b * (ξ₂ ^ 2 - η₂ ^ 2)| := abs_sub _ _
        _ = a * |ξ₁ ^ 2 - η₁ ^ 2| + b * |ξ₂ ^ 2 - η₂ ^ 2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * W ^ 2 + b * W ^ 2 := by nlinarith
        _ = (a + b) * W ^ 2 := by ring
    calc |3 * B * (a * (ξ₁ ^ 2 - η₁ ^ 2) - b * (ξ₂ ^ 2 - η₂ ^ 2))|
        = (3 * B) * |a * (ξ₁ ^ 2 - η₁ ^ 2) - b * (ξ₂ ^ 2 - η₂ ^ 2)| := by
          rw [abs_mul, abs_of_nonneg (by linarith)]
      _ ≤ (3 * B) * ((a + b) * W ^ 2) := by nlinarith
      _ = 3 * (a + b) * B * W ^ 2 := by ring
  have h2 : |a * (ξ₁ ^ 3 - η₁ ^ 3) - b * (ξ₂ ^ 3 - η₂ ^ 3)| ≤ (a + b) * W ^ 3 := by
    calc |a * (ξ₁ ^ 3 - η₁ ^ 3) - b * (ξ₂ ^ 3 - η₂ ^ 3)|
        ≤ |a * (ξ₁ ^ 3 - η₁ ^ 3)| + |b * (ξ₂ ^ 3 - η₂ ^ 3)| := abs_sub _ _
      _ = a * |ξ₁ ^ 3 - η₁ ^ 3| + b * |ξ₂ ^ 3 - η₂ ^ 3| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * W ^ 3 + b * W ^ 3 := by nlinarith
      _ = (a + b) * W ^ 3 := by ring
  calc |3 * B * (a * (ξ₁ ^ 2 - η₁ ^ 2) - b * (ξ₂ ^ 2 - η₂ ^ 2)) +
        (a * (ξ₁ ^ 3 - η₁ ^ 3) - b * (ξ₂ ^ 3 - η₂ ^ 3))|
      ≤ |3 * B * (a * (ξ₁ ^ 2 - η₁ ^ 2) - b * (ξ₂ ^ 2 - η₂ ^ 2))| +
        |a * (ξ₁ ^ 3 - η₁ ^ 3) - b * (ξ₂ ^ 3 - η₂ ^ 3)| := abs_add_le _ _
    _ ≤ 3 * (a + b) * B * W ^ 2 + (a + b) * W ^ 3 := add_le_add h1 h2

/-- Witness extraction for large-GCD pairs: if `G ≤ Nat.gcd h.natAbs d.natAbs`,
    then `q = Nat.gcd h.natAbs d.natAbs` satisfies `G ≤ q`, `(q : ℤ) ∣ h`, and `(q : ℤ) ∣ d`. -/
theorem exists_common_divisor_ge_of_gcd_ge {h d : ℤ} {G : ℕ}
    (hG : G ≤ Nat.gcd h.natAbs d.natAbs) :
    ∃ q : ℕ, G ≤ q ∧ (q : ℤ) ∣ h ∧ (q : ℤ) ∣ d := by
  refine ⟨Nat.gcd h.natAbs d.natAbs, hG, ?_, ?_⟩
  · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left h.natAbs d.natAbs)
  · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right h.natAbs d.natAbs)

/-- Finite sum swap / divisor-counting identity used in the global GCD convolution budget (T46):
    summing `w x` over `q ∈ Q` dividing `f x` equals `∑ x ∈ S, (Q.filter (fun q => q ∣ f x)).card * w x`. -/
theorem sum_filter_dvd_swap {α : Type*} (Q : Finset ℕ) (S : Finset α)
    (f : α → ℕ) (w : α → ℝ) :
    (∑ q ∈ Q, ∑ x ∈ S.filter (fun x => q ∣ f x), w x) =
      ∑ x ∈ S, ((Q.filter (fun q => q ∣ f x)).card : ℝ) * w x := by
  simp_rw [Finset.sum_filter, Finset.sum_comm (s := Q) (t := S)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

end RatioChordAndGcdBudget
