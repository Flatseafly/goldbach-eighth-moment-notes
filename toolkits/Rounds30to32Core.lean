import Mathlib

namespace GoldbachEighthMoment.Rounds30to32

/-- Oddness of `u^2 + u*v + v^2` when `u` and `v` are odd integers. -/
theorem odd_sq_add_mul_add_sq {u v : ℤ} (hu : Odd u) (hv : Odd v) :
    Odd (u ^ 2 + u * v + v ^ 2) := by
  rcases hu with ⟨a, rfl⟩
  rcases hv with ⟨b, rfl⟩
  refine ⟨2 * a ^ 2 + 2 * a * b + 2 * b ^ 2 + 3 * a + 3 * b + 1, ?_⟩
  ring

/-- **Round 31 Core Lemma (Cube Bijection on Odd Units Mod `2^k`)**:
If `u, v : ℤ` are odd and `2^k ∣ u^3 - v^3`, then `2^k ∣ u - v`. -/
theorem odd_cube_mod_pow2_inj {u v : ℤ} {k : ℕ}
    (hu : Odd u) (hv : Odd v) (h : ((2 : ℤ) ^ k) ∣ (u ^ 3 - v ^ 3)) :
    ((2 : ℤ) ^ k) ∣ (u - v) := by
  have hfac : u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) := by ring
  rw [hfac] at h
  have hodd : Odd (u ^ 2 + u * v + v ^ 2) := odd_sq_add_mul_add_sq hu hv
  have hcop2 : IsCoprime (u ^ 2 + u * v + v ^ 2) (2 : ℤ) := by
    rcases hodd with ⟨m, hm⟩
    refine ⟨1, -m, ?_⟩
    linarith
  have hcop : IsCoprime ((2 : ℤ) ^ k) (u ^ 2 + u * v + v ^ 2) :=
    (hcop2.symm.pow_left : IsCoprime ((2 : ℤ) ^ k) (u ^ 2 + u * v + v ^ 2))
  exact hcop.dvd_of_dvd_mul_right h

/-- **Round 31 Theorem 24 (Equation 152, Endpoint Congruence)**:
If `w₁ = 2^v * u₁` and `w₂ = 2^v * u₂` with `u₁, u₂` odd, `3 * v ≤ k`,
and `2^k ∣ w₁^3 - w₂^3`, then `2^(k - 2*v) ∣ w₁ - w₂`. -/
theorem endpoint_congruence_of_cube_diff {u₁ u₂ : ℤ} {v k : ℕ}
    (hu₁ : Odd u₁) (hu₂ : Odd u₂) (hvk : 3 * v ≤ k)
    (h : ((2 : ℤ) ^ k) ∣ (((2 : ℤ) ^ v * u₁) ^ 3 - ((2 : ℤ) ^ v * u₂) ^ 3)) :
    ((2 : ℤ) ^ (k - 2 * v)) ∣ ((2 : ℤ) ^ v * u₁ - (2 : ℤ) ^ v * u₂) := by
  have hk : k = 3 * v + (k - 3 * v) := by omega
  have hsplit : (2 : ℤ) ^ k = (2 : ℤ) ^ (3 * v) * (2 : ℤ) ^ (k - 3 * v) := by
    conv_lhs => rw [hk, pow_add]
  have hid : ((2 : ℤ) ^ v * u₁) ^ 3 - ((2 : ℤ) ^ v * u₂) ^ 3 =
      (2 : ℤ) ^ (3 * v) * (u₁ ^ 3 - u₂ ^ 3) := by
    have hp : ((2 : ℤ) ^ v) ^ 3 = (2 : ℤ) ^ (3 * v) := by
      rw [← pow_mul, mul_comm v 3]
    calc ((2 : ℤ) ^ v * u₁) ^ 3 - ((2 : ℤ) ^ v * u₂) ^ 3
      _ = ((2 : ℤ) ^ v) ^ 3 * (u₁ ^ 3 - u₂ ^ 3) := by ring
      _ = (2 : ℤ) ^ (3 * v) * (u₁ ^ 3 - u₂ ^ 3) := by rw [hp]
  rw [hsplit, hid] at h
  have hpos : (2 : ℤ) ^ (3 * v) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hred : ((2 : ℤ) ^ (k - 3 * v)) ∣ (u₁ ^ 3 - u₂ ^ 3) :=
    (mul_dvd_mul_iff_left hpos).mp h
  have hu_dvd : ((2 : ℤ) ^ (k - 3 * v)) ∣ (u₁ - u₂) :=
    odd_cube_mod_pow2_inj hu₁ hu₂ hred
  have hk2 : k - 2 * v = v + (k - 3 * v) := by omega
  have hsplit2 : (2 : ℤ) ^ (k - 2 * v) = (2 : ℤ) ^ v * (2 : ℤ) ^ (k - 3 * v) := by
    rw [hk2, pow_add]
  have hid2 : (2 : ℤ) ^ v * u₁ - (2 : ℤ) ^ v * u₂ = (2 : ℤ) ^ v * (u₁ - u₂) := by ring
  rw [hsplit2, hid2]
  exact mul_dvd_mul_left ((2 : ℤ) ^ v) hu_dvd

/-- **Round 30 Small-Integer Modulus Rigidity**:
If `L^3 ∣ D` and `|D| < L^3` for `L ≥ 1`, then `D = 0`. -/
theorem zero_of_dvd_pow3_of_abs_lt {L D : ℤ} (_hL : 0 < L)
    (hdvd : L ^ 3 ∣ D) (habs : |D| < L ^ 3) : D = 0 := by
  by_contra hne
  have hle : L ^ 3 ≤ |D| := Int.le_abs_of_dvd hne hdvd
  omega

/-- **Round 31 Block-Interval Residue Counting Bound**:
Any `Finset ℕ` `S ⊆ Icc a (a + L)` whose elements are pairwise congruent modulo `M > 0`
has cardinality at most `L / M + 1`. -/
theorem card_filter_mod_interval_le {a L M : ℕ} (hM : 0 < M) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc a (a + L))
    (hmod : ∀ x ∈ S, ∀ y ∈ S, (M : ℤ) ∣ ((x : ℤ) - (y : ℤ))) :
    S.card ≤ L / M + 1 := by
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hmap : ∀ x ∈ S, (x - a) / M ∈ Finset.Icc 0 (L / M) := by
      intro x hx
      have hxI := Finset.mem_Icc.mp (hS hx)
      refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (by omega)⟩
    have hinj : Set.InjOn (fun x => (x - a) / M) (S : Set ℕ) := by
      intro x hx y hy hxy
      have hxI := Finset.mem_Icc.mp (hS hx)
      have hyI := Finset.mem_Icc.mp (hS hy)
      have hdvd := hmod x hx y hy
      rcases hdvd with ⟨q, hq⟩
      dsimp only at hxy
      have hdiff : ((x - a : ℕ) : ℤ) - ((y - a : ℕ) : ℤ) = (M : ℤ) * q := by
        omega
      have hmod1 : M * ((x - a) / M) + Nat.mod (x - a) M = x - a := Nat.div_add_mod (x - a) M
      have hmod2 : M * ((x - a) / M) + Nat.mod (y - a) M = y - a := by
        rw [hxy]
        exact Nat.div_add_mod (y - a) M
      have hlt1 : Nat.mod (x - a) M < M := Nat.mod_lt _ hM
      have hlt2 : Nat.mod (y - a) M < M := Nat.mod_lt _ hM
      have hrem : ((Nat.mod (x - a) M : ℕ) : ℤ) - ((Nat.mod (y - a) M : ℕ) : ℤ) = (M : ℤ) * q := by
        omega
      have hq0 : q = 0 := by
        by_contra hqne
        have hqabs : 1 ≤ |q| := Int.one_le_abs hqne
        have h1 : (M : ℤ) ≤ |(M : ℤ) * q| := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast hM)]
          exact le_mul_of_one_le_right (by positivity) hqabs
        have h2 : |((Nat.mod (x - a) M : ℕ) : ℤ) - ((Nat.mod (y - a) M : ℕ) : ℤ)| < M := by
          rw [abs_lt]
          constructor <;> omega
        rw [hrem] at h2
        omega
      subst hq0
      omega
    have hcard := Finset.card_le_card_of_injOn (fun x => (x - a) / M) hmap hinj
    simpa [Nat.card_Icc] using hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

end GoldbachEighthMoment.Rounds30to32
