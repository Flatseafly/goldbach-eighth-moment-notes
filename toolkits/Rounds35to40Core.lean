import Mathlib

namespace GoldbachEighthMoment.Rounds35to40

/-- **Round 35 Theorem 49 (Hu Surface Identity)**:
For any integers `x, y`, writing `h = x - y`, `s = x^2 - y^2`, `z = x^3 - y^3`,
we have `4 * h * z = 3 * s^2 + h^4`. -/
theorem hu_surface_identity (x y : ℤ) :
    4 * (x - y) * (x ^ 3 - y ^ 3) = 3 * (x ^ 2 - y ^ 2) ^ 2 + (x - y) ^ 4 := by
  ring

/-- **Round 35 Theorem 50 (Four-Cross-Difference Identity)**:
For any two chords `(x₁, y₁)` and `(x₂, y₂)` with
`ℓ = (x₁ - y₁) - (x₂ - y₂)`, `μ = (x₁^2 - y₁^2) - (x₂^2 - y₂^2)`,
`ν = (x₁^3 - y₁^3) - (x₂^3 - y₂^3)`,
we have `4 * ℓ * ν - 3 * μ^2 - ℓ^4 = -12 * (x₁ - y₁) * (x₁ - x₂) * (y₂ - y₁) * (y₂ - x₂)`. -/
theorem four_cross_diff_identity (x₁ y₁ x₂ y₂ : ℤ) :
    4 * ((x₁ - y₁) - (x₂ - y₂)) * ((x₁ ^ 3 - y₁ ^ 3) - (x₂ ^ 3 - y₂ ^ 3))
      - 3 * ((x₁ ^ 2 - y₁ ^ 2) - (x₂ ^ 2 - y₂ ^ 2)) ^ 2
      - ((x₁ - y₁) - (x₂ - y₂)) ^ 4
    = -12 * (x₁ - y₁) * (x₁ - x₂) * (y₂ - y₁) * (y₂ - x₂) := by
  ring

/-- **Round 36 Theorem 52 (Block-Slope Second-Moment Elimination, Eq. 378)**:
Writing `xᵢ = Bᵢ + uᵢ`, `yᵢ = Bᵢ + vᵢ`, `hᵢ = uᵢ - vᵢ`, `dᵢ = uᵢ^2 - vᵢ^2`, `eᵢ = uᵢ^3 - vᵢ^3`,
`ℓ = h₂ - h₁`, `μ = s₂ - s₁`, `ν = z₂ - z₁` (where `sᵢ = xᵢ^2 - yᵢ^2`, `zᵢ = xᵢ^3 - yᵢ^3`),
both `h₁` and `h₂` cancel from `2 * ν - 3 * (B₁ + B₂) * μ + 6 * B₁ * B₂ * ℓ`. -/
theorem block_slope_elimination (B₁ B₂ u₁ v₁ u₂ v₂ : ℤ) :
    let h₁ := u₁ - v₁
    let h₂ := u₂ - v₂
    let d₁ := u₁ ^ 2 - v₁ ^ 2
    let d₂ := u₂ ^ 2 - v₂ ^ 2
    let e₁ := u₁ ^ 3 - v₁ ^ 3
    let e₂ := u₂ ^ 3 - v₂ ^ 3
    let s₁ := (B₁ + u₁) ^ 2 - (B₁ + v₁) ^ 2
    let s₂ := (B₂ + u₂) ^ 2 - (B₂ + v₂) ^ 2
    let z₁ := (B₁ + u₁) ^ 3 - (B₁ + v₁) ^ 3
    let z₂ := (B₂ + u₂) ^ 3 - (B₂ + v₂) ^ 3
    2 * (z₂ - z₁) - 3 * (B₁ + B₂) * (s₂ - s₁) + 6 * B₁ * B₂ * (h₂ - h₁) =
      3 * (B₂ - B₁) * (d₁ + d₂) + 2 * (e₂ - e₁) := by
  ring

/-- **Round 36 Theorem 53 (Two-Edge Quadratic Norm Identity)**:
For `h₁ = x₁ - y₁`, `s₁ = x₁ + y₁`, `h₂ = x₂ - y₂`, `s₂ = x₂ + y₂`,
`3 * h₁ * s₁^2 - 3 * h₂ * s₂^2 = 4 * ((x₁^3 - y₁^3) - (x₂^3 - y₂^3)) - h₁^3 + h₂^3`. -/
theorem two_edge_quadratic_norm_eq (x₁ y₁ x₂ y₂ : ℤ) :
    3 * (x₁ - y₁) * (x₁ + y₁) ^ 2 - 3 * (x₂ - y₂) * (x₂ + y₂) ^ 2 =
      4 * ((x₁ ^ 3 - y₁ ^ 3) - (x₂ ^ 3 - y₂ ^ 3)) - (x₁ - y₁) ^ 3 + (x₂ - y₂) ^ 3 := by
  ring

/-- **Round 37 Theorem 56 (Single-Horizontal-Coordinate Sifting Identity)**:
If two chords `(x, y)` and `(x', y')` share the same horizontal span `x - y = h` and `x' - y' = h`,
then `(x^3 - y^3) - (x'^3 - y'^3) = 3 * h * (y - y') * (y + y' + h)`. -/
theorem same_h_cubic_diff_factor {x y x' y' h : ℤ}
    (hx : x - y = h) (hx' : x' - y' = h) :
    (x ^ 3 - y ^ 3) - (x' ^ 3 - y' ^ 3) = 3 * h * (y - y') * (y + y' + h) := by
  have h1 : x = y + h := by linarith
  have h2 : x' = y' + h := by linarith
  rw [h1, h2]
  ring

/-- **Round 37 Theorem 56 (Divisibility & Coordinate Recovery)**:
Under `x - y = h` and `x' - y' = h` with `(x^3 - y^3) - (x'^3 - y'^3) = Δz`,
both `y - y'` and `y + y' + h` divide `Δz`, and `(y - y', y + y' + h, h)` uniquely
determines `(x, y, x', y')`. -/
theorem same_h_sifting_dvd_and_inj {x y x' y' h Δz : ℤ}
    (hx : x - y = h) (hx' : x' - y' = h)
    (hz : (x ^ 3 - y ^ 3) - (x' ^ 3 - y' ^ 3) = Δz) :
    (y - y') ∣ Δz ∧ (y + y' + h) ∣ Δz := by
  have hid := same_h_cubic_diff_factor hx hx'
  rw [hz] at hid
  refine ⟨⟨3 * h * (y + y' + h), by linarith⟩, ⟨3 * h * (y - y'), by linarith⟩⟩

theorem same_h_unique_of_factors {y y' h d1 d2 : ℤ}
    (hd1 : y - y' = d1) (hd2 : y + y' + h = d2) :
    2 * y = d1 + d2 - h ∧ 2 * y' = d2 - d1 - h := by
  refine ⟨by linarith, by linarith⟩

/-- **Round 39 Theorem 72 (Three-Factor Collision Identity)**:
For fixed `(v, s, Z)` and `(w', v', w)` satisfying `w' - v' - w = s - v` and
`w'^3 - v'^3 - w^3 = Z - v^3`, we have
`3 * (w' - v') * (w' - w) * (-v' - w) = (s - v)^3 - (Z - v^3)`. -/
theorem three_factor_collision_identity {v s Z w' v' w : ℤ}
    (h1 : w' - v' - w = s - v)
    (h3 : w' ^ 3 - v' ^ 3 - w ^ 3 = Z - v ^ 3) :
    3 * (w' - v') * (w' - w) * (-v' - w) = (s - v) ^ 3 - (Z - v ^ 3) := by
  have hid : (w' + (-v') + (-w)) ^ 3 - (w' ^ 3 + (-v') ^ 3 + (-w) ^ 3) =
      3 * (w' - v') * (w' - w) * (-v' - w) := by ring
  have ha : w' + (-v') + (-w) = s - v := by linarith
  have hc : w' ^ 3 + (-v') ^ 3 + (-w) ^ 3 = Z - v ^ 3 := by
    calc w' ^ 3 + (-v') ^ 3 + (-w) ^ 3
      _ = w' ^ 3 - v' ^ 3 - w ^ 3 := by ring
      _ = Z - v ^ 3 := h3
  rw [← hid, ha, hc]

/-- **Round 39 Theorem 72 (Non-degeneracy for Distinct Positive Roots)**:
If `v', w > 0` and `w' ≠ v'`, `w' ≠ w`, then `3 * (w' - v') * (w' - w) * (-v' - w) ≠ 0`,
so the RHS `(s - v)^3 - (Z - v^3)` is nonzero, and `(w' - v', w' - w, -v' - w)`
uniquely determines `(w', v', w)`. -/
theorem three_factor_nonzero_of_pos_distinct {w' v' w : ℤ}
    (hv' : 0 < v') (hw : 0 < w)
    (h12 : w' ≠ v') (h13 : w' ≠ w) :
    3 * (w' - v') * (w' - w) * (-v' - w) ≠ 0 := by
  have ha : w' - v' ≠ 0 := sub_ne_zero.mpr h12
  have hb : w' - w ≠ 0 := sub_ne_zero.mpr h13
  have hc : -v' - w ≠ 0 := by linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb) hc

theorem eq_of_three_factor_diffs {w₁' v₁' w₁ w₂' v₂' w₂ : ℤ}
    (h1 : w₁' - v₁' = w₂' - v₂')
    (h2 : w₁' - w₁ = w₂' - w₂)
    (h3 : -v₁' - w₁ = -v₂' - w₂) :
    w₁' = w₂' ∧ v₁' = v₂' ∧ w₁ = w₂ := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Round 40 Theorem 80 (Cubic-Shift Second-Moment Divisibility & Recovery)**:
If `t + x^3 = p₁` and `t + y^3 = p₂` with `x ≠ y`, then
`(x - y) * (x^2 + x * y + y^2) = p₁ - p₂`.
For `x, y > 0` with `x ≠ y`, `p₁ ≠ p₂`, and fixing `(d, q) = (x - y, x^2 + x * y + y^2)`
uniquely determines `(x, y)`. -/
theorem cubic_shift_diff_factor {t x y p₁ p₂ : ℤ}
    (h1 : t + x ^ 3 = p₁) (h2 : t + y ^ 3 = p₂) :
    (x - y) * (x ^ 2 + x * y + y ^ 2) = p₁ - p₂ := by
  calc (x - y) * (x ^ 2 + x * y + y ^ 2)
    _ = x ^ 3 - y ^ 3 := by ring
    _ = (t + x ^ 3) - (t + y ^ 3) := by ring
    _ = p₁ - p₂ := by rw [h1, h2]

theorem cubic_shift_ne_of_pos_ne {t x y p₁ p₂ : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (h1 : t + x ^ 3 = p₁) (h2 : t + y ^ 3 = p₂) :
    p₁ ≠ p₂ := by
  have hid := cubic_shift_diff_factor h1 h2
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hq : x ^ 2 + x * y + y ^ 2 > 0 := by nlinarith
  have hmul : (x - y) * (x ^ 2 + x * y + y ^ 2) ≠ 0 := mul_ne_zero hd (ne_of_gt hq)
  intro hp
  rw [hp, sub_self] at hid
  exact hmul hid

theorem cubic_shift_pos_unique {x₁ y₁ x₂ y₂ : ℤ}
    (hx1 : 0 < x₁) (hy2 : 0 < y₂)
    (hd : x₁ - y₁ = x₂ - y₂)
    (hq : x₁ ^ 2 + x₁ * y₁ + y₁ ^ 2 = x₂ ^ 2 + x₂ * y₂ + y₂ ^ 2) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hx2 : x₂ = y₂ + (x₁ - y₁) := by linarith
  have hfact : 3 * (y₁ - y₂) * (x₁ + y₂) = 0 := by
    have hqsub : (x₁ ^ 2 + x₁ * y₁ + y₁ ^ 2) - (x₂ ^ 2 + x₂ * y₂ + y₂ ^ 2) = 0 := by linarith
    have hx1sub : x₁ = y₁ + (x₁ - y₁) := by ring
    calc 3 * (y₁ - y₂) * (x₁ + y₂)
      _ = 3 * (y₁ - y₂) * (y₁ + (x₁ - y₁) + y₂) := by rw [← hx1sub]
      _ = (y₁ + (x₁ - y₁)) ^ 2 + (y₁ + (x₁ - y₁)) * y₁ + y₁ ^ 2 -
          ((y₂ + (x₁ - y₁)) ^ 2 + (y₂ + (x₁ - y₁)) * y₂ + y₂ ^ 2) := by ring
      _ = (x₁ ^ 2 + x₁ * y₁ + y₁ ^ 2) - (x₂ ^ 2 + x₂ * y₂ + y₂ ^ 2) := by rw [← hx1sub, ← hx2]
      _ = 0 := hqsub
  have hpos : x₁ + y₂ ≠ 0 := by linarith
  rcases mul_eq_zero.mp hfact with h0 | h0
  · have hy : y₁ = y₂ := by linarith
    exact ⟨by linarith, hy⟩
  · exact absurd h0 hpos

/-- **Round 40 Theorem 83 (Double-Short-Chord, Double-Parent-Chord Identity, Eqs. 593–595)**:
With `a = v - v'`, `b = w - w'`, `g = v - w`, `gp = v' - w'`,
`P = v + v'`, `R = w + w'`, `Δ = R - P`, `s = a - b`,
`Z = (v^3 - v'^3) - (w^3 - w'^3)`, `μ = (v^2 - v'^2) - (w^2 - w'^2)`:
we have `-Δ = g + gp`, `s = g - gp`, `4 * g * gp = Δ^2 - s^2`,
`3 * μ^2 = 4 * s * Z - s^4 + 12 * a * b * g * gp`, and
`3 * (s * P - b * Δ)^2 = 4 * s * Z - s^4 + 3 * a * b * (Δ^2 - s^2)`. -/
theorem double_parent_chord_relations (v v' w w' : ℤ) :
    let a := v - v'
    let b := w - w'
    let g := v - w
    let gp := v' - w'
    let P := v + v'
    let R := w + w'
    let Δ := R - P
    let s := a - b
    (-(Δ) = g + gp) ∧ (s = g - gp) ∧ (4 * g * gp = Δ ^ 2 - s ^ 2) := by
  refine ⟨by ring, by ring, by ring⟩

theorem double_parent_norm_identity (v v' w w' : ℤ) :
    let a := v - v'
    let b := w - w'
    let g := v - w
    let gp := v' - w'
    let s := a - b
    let Z := (v ^ 3 - v' ^ 3) - (w ^ 3 - w' ^ 3)
    let μ := (v ^ 2 - v' ^ 2) - (w ^ 2 - w' ^ 2)
    3 * μ ^ 2 = 4 * s * Z - s ^ 4 + 12 * a * b * g * gp := by
  ring

theorem double_parent_shear_norm_identity (v v' w w' : ℤ) :
    let a := v - v'
    let b := w - w'
    let P := v + v'
    let R := w + w'
    let Δ := R - P
    let s := a - b
    let Z := (v ^ 3 - v' ^ 3) - (w ^ 3 - w' ^ 3)
    3 * (s * P - b * Δ) ^ 2 = 4 * s * Z - s ^ 4 + 3 * a * b * (Δ ^ 2 - s ^ 2) := by
  ring

/-- **Round 40 Eq. 613 (Cubic Curve for Continuation `(u', Y)`)**:
If `v'^3 - w'^3 = t + u'^3`, `gp = v' - w'`, `Y = v' + w'`, then
`3 * gp * Y^2 - 4 * u'^3 = 4 * t - gp^3`. -/
theorem continuation_cubic_curve {v' w' t u' : ℤ}
    (h : v' ^ 3 - w' ^ 3 = t + u' ^ 3) :
    let gp := v' - w'
    let Y := v' + w'
    3 * gp * Y ^ 2 - 4 * u' ^ 3 = 4 * t - gp ^ 3 := by
  have hid : 4 * (v' ^ 3 - w' ^ 3) = (v' - w') * (3 * (v' + w') ^ 2 + (v' - w') ^ 2) := by ring
  linarith

end GoldbachEighthMoment.Rounds35to40
