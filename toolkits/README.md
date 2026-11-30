# Open-Source Lean 4.36.0 Toolkits for Additive Combinatorics & Analytic Number Theory

All modules compile cleanly under **Lean 4.36.0 + Mathlib v4.36.0** with **zero `sorry`s**, **standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`), and **zero forbidden tokens** for `goldbach-proofs`.

## New Toolkits (Created 2026-12-01)
1. **`FourDistinctBlockSpectrum.lean`** (`FourDistinctBlockSpectrum`)
   - `distinct2Sum_eq_newton`, `distinct3Sum_eq_newton`, `distinct4Sum_eq_newton`: Exact Newton elementary symmetric identities for 2-, 3-, and 4-distinct-block product sums (`24 * e_4(f) = p_1^4 - 6 p_1^2 p_2 + 3 p_2^2 + 8 p_1 p_3 - 6 p_4`).
   - `abs_distinct4Sum_le_sum_abs_pow_four`: Triangle inequality upper bound for 4-distinct-block sums.
   - `sum_l4_norm_le`: Elementary Minkowski `ℓ⁴` inequality for nonnegative/real block spectra `∑_ξ (∑_j V(j,ξ))^4 ≤ (∑_j (∑_ξ V(j,ξ)^4)^(1/4))^4`.

2. **`CubicChordFiniteDiff.lean`** (`CubicChordFiniteDiff`)
   - `dvd_cube_sub_of_dvd_sub`, `chord_vertical_identity`: Integer cubic chord divisibility and normalized vertical coordinate `(a^3 - b^3) / p`.
   - `chord_endpoint_unique`: Uniqueness of endpoints from `(p, h, k)` for `p > 0, h > 0, b > 0`.
   - `vertical_diff_factor`, `normalized_vertical_diff_factor`: Exact factorization `3 * h * w * (2 * b + w + p * h)` of vertical differences between shifted parallel chords (cf. arXiv:2611.32210).
   - `vertical_diff_ne_zero`, `vertical_diff_dvd_and_unique`: Nonvanishing and unique recovery of base point `b` from `3 * h * w * (2 * b + w + p * h) = t`.

## Extracted Reusable Toolkits (Zero Overlap with #6991 / #7018 / #7039)
3. **`ParametricBlockChordSplit.lean`** (`ParametricBlockChordSplit`): Weighted `L^4` additive energy, weighted convolution Cauchy–Schwarz, block-diameter / chord-length decompositions, and 8-tuple balance equivalence.
4. **`ThreeMomentDivisorBound.lean`** (`ThreeMomentDivisorBound`) & **`TwoMomentSumDivisorBound.lean`** (`TwoMomentSumDivisorBound`): Generic `divisor_card_le_rpow` (`τ(n) ≪_ε n^ε`), three-moment cross-difference identity, and `M^ε` divisor fiber bounds.
5. **`Rounds30to32Core.lean`**, **`Rounds33to34Core.lean`**, **`Rounds35to40Core.lean`**: Odd-cube `mod 2^k` injectivity, interval residue count bounds, and same-step / shifted cubic chord sifting identities.


### 9. `RatioChordAndGcdBudget.lean` (New in v2)
- `linear_proj_cubic_diff_identity`: T40 quadratic norm factorization `4 * ((x^3 - y^3) - (x'^3 - y'^3)) = t * (3b(x+x')^2 + 3a(y+y')^2 + (a^3+b^3)t^2)` for general coprime linear projections.
- `proportional_cubic_diff_identity`, `proportional_step_dvd_four_v`, `proportional_quadratic_factor_eq_div`: T43 proportional-chord factorization `4 * (a(x1^3-y1^3) - b(x2^3-y2^3))` and divisor bounds.
- `proportional_window_linear_cancel`, `proportional_window_abs_bound`: Exact `B^2` cancellation and `O(BW^2 + W^3)` bound for proportional chords in a short window `[B, B + W]`.
- `exists_common_divisor_ge_of_gcd_ge`, `sum_filter_dvd_swap`: T46 large-GCD witness extraction and `Finset` divisor-sum swap identity.
