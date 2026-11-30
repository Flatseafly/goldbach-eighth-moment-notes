import Mathlib

namespace TwoMomentSumDivisorBound

/-- Cubic sum factorization identity for the two-moment system. -/
theorem cubic_sum_factorization {x1 y1 x2 y2 l c : ℤ}
    (hl : x1 - y1 + x2 - y2 = l)
    (hc : x1 ^ 3 - y1 ^ 3 + x2 ^ 3 - y2 ^ 3 = c) :
    3 * (x2 - y1) * (x2 - y2) * (-y1 - y2) = (l - x1) ^ 3 - c + x1 ^ 3 := by
  subst hl; subst hc
  ring

/-- Recovery of (y1, x2, y2) from the three cross-factors (x2 - y1, x2 - y2, -y1 - y2). -/
theorem recover_from_three_factors {y1 x2 y2 y1' x2' y2' : ℤ}
    (h1 : x2 - y1 = x2' - y1')
    (h2 : x2 - y2 = x2' - y2')
    (h3 : -y1 - y2 = -y1' - y2') :
    y1 = y1' ∧ x2 = x2' ∧ y2 = y2' := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Degenerate branch: when the right-hand side vanishes and x2 > y2, y1 >= 1, y2 >= 1,
    we must have x2 = y1, and (x1 - y2 = l, x1^3 - y2^3 = c). -/
theorem degenerate_branch_eq {x1 y1 x2 y2 l c : ℤ}
    (hx2y2 : y2 < x2) (hy1 : 1 ≤ y1) (hy2 : 1 ≤ y2)
    (hl : x1 - y1 + x2 - y2 = l)
    (hc : x1 ^ 3 - y1 ^ 3 + x2 ^ 3 - y2 ^ 3 = c)
    (hzero : (l - x1) ^ 3 - c + x1 ^ 3 = 0) :
    x2 = y1 ∧ x1 - y2 = l ∧ x1 ^ 3 - y2 ^ 3 = c := by
  have hfac := cubic_sum_factorization hl hc
  rw [hzero] at hfac
  have hx2y2_ne : x2 - y2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx2y2)
  have hy12_ne : -y1 - y2 ≠ 0 := by linarith
  have hx2y1_eq : x2 - y1 = 0 := by
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
      · exact False.elim (hx2y2_ne h2)
    · exact False.elim (hy12_ne h3)
  have hx2y1 : x2 = y1 := sub_eq_zero.mp hx2y1_eq
  refine ⟨hx2y1, ?_, ?_⟩
  · rw [hx2y1] at hl; linarith
  · rw [hx2y1] at hc; linarith

/-- Uniqueness of (x1, y2) from (x1 - y2 = l, x1^3 - y2^3 = c) when l > 0 and x1, y2 >= 1. -/
theorem unique_pair_of_diff_cubic {x1 y2 x1' y2' l c : ℤ}
    (hl_pos : 0 < l) (_hx1 : 1 ≤ x1) (hy2 : 1 ≤ y2) (_hx1' : 1 ≤ x1') (hy2' : 1 ≤ y2')
    (hd1 : x1 - y2 = l) (hc1 : x1 ^ 3 - y2 ^ 3 = c)
    (hd2 : x1' - y2' = l) (hc2 : x1' ^ 3 - y2' ^ 3 = c) :
    x1 = x1' ∧ y2 = y2' := by
  have hid1 : 4 * c - l ^ 3 = 3 * l * (x1 + y2) ^ 2 := by
    rw [← hd1, ← hc1]; ring
  have hid2 : 4 * c - l ^ 3 = 3 * l * (x1' + y2') ^ 2 := by
    rw [← hd2, ← hc2]; ring
  have hsq : (x1 + y2) ^ 2 = (x1' + y2') ^ 2 := by
    have h3l : 3 * l ≠ 0 := by linarith
    exact mul_left_cancel₀ h3l (hid1.symm.trans hid2)
  have hsum_eq : x1 + y2 = x1' + y2' := by
    have hdiff : (x1 + y2 - (x1' + y2')) * (x1 + y2 + (x1' + y2')) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hminus | hplus
    · linarith
    · exfalso; linarith
  refine ⟨by linarith, by linarith⟩

/-- Elementary prime-power bound for the divisor counting lemma. -/
private lemma nat_add_one_le_prime_pow {p k : ℕ} (hp : 2 ≤ p) {eps : ℝ} (heps : 0 < eps) :
    ((k + 1 : ℕ) : ℝ) ≤
      (1 / min 1 (eps * Real.log 2)) * (p : ℝ) ^ (k * eps) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have h2_le_p : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set delta : ℝ := min 1 (eps * Real.log 2)
  have hdelta_pos : 0 < delta := lt_min one_pos (mul_pos heps hlog2_pos)
  have hdelta_le : delta ≤ eps * Real.log 2 := min_le_right _ _
  have h1 : (k : ℝ) * delta + 1 ≤ Real.exp ((k : ℝ) * delta) := by
    linarith [Real.add_one_le_exp ((k : ℝ) * delta)]
  have h2 : delta * ((k : ℝ) + 1) ≤ (k : ℝ) * delta + 1 := by
    have hdelta_le_one : delta ≤ 1 := min_le_left _ _
    nlinarith
  have h3 : ((k + 1 : ℕ) : ℝ) ≤ (1 / delta) * Real.exp ((k : ℝ) * delta) := by
    rw [Nat.cast_add, Nat.cast_one, one_div, inv_mul_eq_div, le_div_iff₀ hdelta_pos]
    linarith
  have h4 : Real.exp ((k : ℝ) * delta) ≤ (p : ℝ) ^ ((k : ℝ) * eps) := by
    rw [Real.rpow_def_of_pos hp_pos]
    apply Real.exp_le_exp.mpr
    have hlog_le : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) h2_le_p
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc (k : ℝ) * delta
        ≤ (k : ℝ) * (eps * Real.log 2) := mul_le_mul_of_nonneg_left hdelta_le hk_nn
      _ ≤ (k : ℝ) * (eps * Real.log p) := by gcongr
      _ = Real.log p * ((k : ℝ) * eps) := by ring
  calc ((k + 1 : ℕ) : ℝ)
      ≤ (1 / delta) * Real.exp ((k : ℝ) * delta) := h3
    _ ≤ (1 / delta) * (p : ℝ) ^ ((k : ℝ) * eps) := by gcongr

/-- Elementary O_eps(n^eps) divisor bound. -/
theorem divisor_card_le_rpow {eps : ℝ} (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ eps := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set delta : ℝ := min 1 (eps * Real.log 2)
  have hdelta_pos : 0 < delta := lt_min one_pos (mul_pos heps hlog2_pos)
  set B : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / eps))
  set C : ℝ := (1 / delta) ^ B
  have hdelta_le1 : delta ≤ 1 := min_le_left _ _
  have h1_div_delta : 1 ≤ 1 / delta := one_le_one_div hdelta_pos hdelta_le1
  have hC_pos : 0 < C := pow_pos (by positivity) B
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  have hn_ne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  rw [Nat.card_divisors hn_ne]
  have hprod_factor :
      ((∏ p ∈ n.primeFactors, (n.factorization p + 1) : ℕ) : ℝ) =
        ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hprod_factor]
  have hn_eq_prod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    have hnat : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hn_ne).symm
    conv_lhs => rw [hnat]
    push_cast
    rfl
  have hprod_rpow : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ s, 0 ≤ f x) →
      (∏ x ∈ s, f x) ^ eps = ∏ x ∈ s, (f x) ^ eps := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s'))
          (Finset.prod_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx))),
        ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]
  have hrpow_prod :
      (n : ℝ) ^ eps =
        ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) * eps) := by
    rw [hn_eq_prod, hprod_rpow _ _ (fun p _ => by positivity)]
    apply Finset.prod_congr rfl
    intro p _
    rw [← Real.rpow_natCast (p : ℝ) (n.factorization p),
        ← Real.rpow_mul (by positivity)]
  rw [hrpow_prod]
  let w : ℕ → ℝ := fun p => if (p : ℝ) ^ eps < 2 then 1 / delta else 1
  have hw_bound : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤
        w p * (p : ℝ) ^ ((n.factorization p : ℝ) * eps) := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hp_pos : (0 : ℝ) < p := by positivity
    by_cases hsmall : (p : ℝ) ^ eps < 2
    · simp only [w, hsmall, ↓reduceIte]
      exact nat_add_one_le_prime_pow hp2 heps
    · simp only [w, hsmall, ↓reduceIte, one_mul]
      have h2_le : (2 : ℝ) ≤ (p : ℝ) ^ eps := le_of_not_gt hsmall
      have hpow : (2 : ℝ) ^ (n.factorization p) ≤
          ((p : ℝ) ^ eps) ^ (n.factorization p) := by
        gcongr
      have hpow2 : ((p : ℝ) ^ eps) ^ (n.factorization p) =
          (p : ℝ) ^ ((n.factorization p : ℝ) * eps) := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ eps) (n.factorization p),
            ← Real.rpow_mul hp_pos.le]
        ring_nf
      have hk_le_two : ((n.factorization p + 1 : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (n.factorization p) := by
        exact_mod_cast (Nat.succ_le_of_lt Nat.lt_two_pow_self)
      linarith [hpow, hpow2, hk_le_two]
  have hprod_le :
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (∏ p ∈ n.primeFactors, w p) *
          ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) * eps) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun p _ => by positivity) hw_bound
  have hw_prod_le_C : ∏ p ∈ n.primeFactors, w p ≤ C := by
    let smallPrimes : Finset ℕ := n.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ eps < 2)
    have hsplit : ∏ p ∈ n.primeFactors, w p =
        ∏ p ∈ smallPrimes, (1 / delta) := by
      rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors
          (fun p : ℕ => (p : ℝ) ^ eps < 2) w]
      have h1 : ∏ p ∈ smallPrimes, w p = ∏ p ∈ smallPrimes, (1 / delta) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hlt : (p : ℝ) ^ eps < 2 := (Finset.mem_filter.mp hp).2
        simp only [w, hlt, ↓reduceIte]
      have h2 : ∏ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ^ eps < 2), w p = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        have hnot : ¬ (p : ℝ) ^ eps < 2 := (Finset.mem_filter.mp hp).2
        simp only [w, hnot, ↓reduceIte]
      rw [h1, h2, mul_one]
    rw [hsplit, Finset.prod_const]
    have hcard_le_B : smallPrimes.card ≤ B := by
      have hsub : smallPrimes ⊆ Finset.Ico 1 (B + 1) := by
        intro p hp
        have hp_mem := Finset.mem_filter.mp hp
        have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem.1
        have hp_pos : 1 ≤ p := hp_prime.one_lt.le
        have hp_lt : (p : ℝ) < (2 : ℝ) ^ (1 / eps) := by
          have hp_rpow : ((p : ℝ) ^ eps) ^ (1 / eps) < (2 : ℝ) ^ (1 / eps) :=
            Real.rpow_lt_rpow (by positivity) hp_mem.2 (by positivity)
          rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel heps.ne',
            Real.rpow_one] at hp_rpow
        have hp_le_B : p ≤ B := by
          exact_mod_cast (hp_lt.le.trans (Nat.le_ceil _))
        exact Finset.mem_Ico.mpr ⟨hp_pos, Nat.lt_succ_of_le hp_le_B⟩
      calc smallPrimes.card
          ≤ (Finset.Ico 1 (B + 1)).card := Finset.card_le_card hsub
        _ = B := by simp
    exact pow_le_pow_right₀ h1_div_delta hcard_le_B
  calc ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ)
      ≤ (∏ p ∈ n.primeFactors, w p) *
          ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) * eps) := hprod_le
    _ ≤ C * ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) * eps) := by
        gcongr

private lemma mem_signedDivisors_of_dvd {z : ℤ} {N : ℕ} (_hz : z ≠ 0) (hdvd : z.natAbs ∣ N)
    (hN : N ≠ 0) :
    z ∈ (N.divisors ×ˢ ({1, -1} : Finset ℤ)).image (fun p => (p.1 : ℤ) * p.2) := by
  rw [Finset.mem_image]
  have hmem_div : z.natAbs ∈ N.divisors := Nat.mem_divisors.mpr ⟨hdvd, hN⟩
  rcases Int.natAbs_eq z with hz_pos | hz_neg
  · refine ⟨(z.natAbs, 1), Finset.mem_product.mpr ⟨hmem_div, by simp⟩, ?_⟩
    simp [← hz_pos]
  · refine ⟨(z.natAbs, -1), Finset.mem_product.mpr ⟨hmem_div, by simp⟩, ?_⟩
    linarith [hz_neg]

/-- Fiber of triples (y1, x2, y2) in A^3 for fixed x1 and (l, c). -/
def fiberTriples (A : Finset ℤ) (x1 l c : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (A ×ˢ A ×ˢ A).filter (fun t =>
    t.2.2 < t.2.1 ∧
    x1 - t.1 + t.2.1 - t.2.2 = l ∧
    x1 ^ 3 - t.1 ^ 3 + t.2.1 ^ 3 - t.2.2 ^ 3 = c)

/-- Nondegenerate branch bound for fixed x1: when (l - x1)^3 - c + x1^3 != 0,
    the fiber size is at most C * M^eps. -/
theorem fixed_x1_nondeg_fiber_card_le {eps : ℝ} (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℤ),
      (∀ z ∈ A, 1 ≤ z ∧ z ≤ M) → ∀ (x1 l c : ℤ),
        (l - x1) ^ 3 - c + x1 ^ 3 ≠ 0 →
        ((fiberTriples A x1 l c).card : ℝ) ≤ C * (M : ℝ) ^ eps := by
  obtain ⟨C0, hC0_pos, hdiv⟩ := divisor_card_le_rpow (eps := eps / 9) (by linarith)
  set C : ℝ := 8 * C0 ^ 3 * (6 : ℝ) ^ (eps / 3)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun M hM A hA x1 l c hK => ?_⟩
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hM)
  set K : ℤ := (l - x1) ^ 3 - c + x1 ^ 3
  set N : ℕ := K.natAbs
  have hN_ne : N ≠ 0 := Int.natAbs_ne_zero.mpr hK
  have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN_ne
  let signedDivs : Finset ℤ :=
    (N.divisors ×ˢ ({1, -1} : Finset ℤ)).image (fun p => (p.1 : ℤ) * p.2)
  let D : Finset (ℤ × ℤ × ℤ) := signedDivs ×ˢ signedDivs ×ˢ signedDivs
  let g : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun t => (t.2.1 - t.1, t.2.1 - t.2.2, -t.1 - t.2.2)
  by_cases hnonempty : (fiberTriples A x1 l c).Nonempty
  · obtain ⟨t0, ht0⟩ := hnonempty
    have ht0_mem := Finset.mem_filter.mp ht0
    have ht0_A := Finset.mem_product.mp ht0_mem.1
    have ht0_A2 := Finset.mem_product.mp ht0_A.2
    have hby1 := hA t0.1 ht0_A.1
    have hbx2 := hA t0.2.1 ht0_A2.1
    have hby2 := hA t0.2.2 ht0_A2.2
    have hK_eq0 : 3 * (t0.2.1 - t0.1) * (t0.2.1 - t0.2.2) * (-t0.1 - t0.2.2) = K :=
      cubic_sum_factorization ht0_mem.2.2.1 ht0_mem.2.2.2
    have hN_le : N ≤ 6 * M ^ 3 := by
      have hN_prod : N = 3 * (t0.2.1 - t0.1).natAbs * (t0.2.1 - t0.2.2).natAbs *
          (-t0.1 - t0.2.2).natAbs := by
        have : N = (3 * (t0.2.1 - t0.1) * (t0.2.1 - t0.2.2) * (-t0.1 - t0.2.2)).natAbs := by
          rw [hK_eq0]
        rw [this]
        simp only [Int.natAbs_mul]
        rfl
      have h1 : (t0.2.1 - t0.1).natAbs ≤ M := by omega
      have h2 : (t0.2.1 - t0.2.2).natAbs ≤ M := by omega
      have h3 : (-t0.1 - t0.2.2).natAbs ≤ 2 * M := by omega
      calc N = 3 * (t0.2.1 - t0.1).natAbs * (t0.2.1 - t0.2.2).natAbs *
            (-t0.1 - t0.2.2).natAbs := hN_prod
        _ ≤ 3 * M * M * (2 * M) := by gcongr
        _ = 6 * M ^ 3 := by ring
    have hcard_le_D : (fiberTriples A x1 l c).card ≤ D.card := by
      apply Finset.card_le_card_of_injOn g
      · intro t ht
        have ht_mem := Finset.mem_filter.mp ht
        have ht_A := Finset.mem_product.mp ht_mem.1
        have ht_A2 := Finset.mem_product.mp ht_A.2
        have hy1 := (hA t.1 ht_A.1).1
        have hy2 := (hA t.2.2 ht_A2.2).1
        have hK_eq : 3 * (t.2.1 - t.1) * (t.2.1 - t.2.2) * (-t.1 - t.2.2) = K :=
          cubic_sum_factorization ht_mem.2.2.1 ht_mem.2.2.2
        have hne1 : t.2.1 - t.1 ≠ 0 := by
          intro h0; rw [h0, mul_zero, zero_mul, zero_mul] at hK_eq; exact hK hK_eq.symm
        have hne2 : t.2.1 - t.2.2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht_mem.2.1)
        have hne3 : -t.1 - t.2.2 ≠ 0 := by linarith
        have hN_eq : N = 3 * (t.2.1 - t.1).natAbs * (t.2.1 - t.2.2).natAbs *
            (-t.1 - t.2.2).natAbs := by
          have : N = (3 * (t.2.1 - t.1) * (t.2.1 - t.2.2) * (-t.1 - t.2.2)).natAbs := by
            rw [hK_eq]
          rw [this]
          simp only [Int.natAbs_mul]
          rfl
        have hd1 : (t.2.1 - t.1).natAbs ∣ N := by
          rw [hN_eq]
          exact ⟨3 * (t.2.1 - t.2.2).natAbs * (-t.1 - t.2.2).natAbs, by ring⟩
        have hd2 : (t.2.1 - t.2.2).natAbs ∣ N := by
          rw [hN_eq]
          exact ⟨3 * (t.2.1 - t.1).natAbs * (-t.1 - t.2.2).natAbs, by ring⟩
        have hd3 : (-t.1 - t.2.2).natAbs ∣ N := by
          rw [hN_eq]
          exact ⟨3 * (t.2.1 - t.1).natAbs * (t.2.1 - t.2.2).natAbs, by ring⟩
        rw [Finset.mem_coe]
        exact Finset.mem_product.mpr
          ⟨mem_signedDivisors_of_dvd hne1 hd1 hN_ne,
           Finset.mem_product.mpr
             ⟨mem_signedDivisors_of_dvd hne2 hd2 hN_ne,
              mem_signedDivisors_of_dvd hne3 hd3 hN_ne⟩⟩
      · intro t1 _ t2 _ hgeq
        simp only [g, Prod.mk.injEq] at hgeq
        have hrec := recover_from_three_factors hgeq.1 hgeq.2.1 hgeq.2.2
        exact Prod.ext hrec.1 (Prod.ext hrec.2.1 hrec.2.2)
    have hD_le : D.card ≤ 8 * N.divisors.card ^ 3 := by
      have hsd : signedDivs.card ≤ 2 * N.divisors.card := by
        calc signedDivs.card
            ≤ (N.divisors ×ˢ ({1, -1} : Finset ℤ)).card := Finset.card_image_le
          _ = N.divisors.card * ({1, -1} : Finset ℤ).card := Finset.card_product _ _
          _ ≤ N.divisors.card * 2 := by
              gcongr
              exact Finset.card_le_two
          _ = 2 * N.divisors.card := Nat.mul_comm _ _
      calc D.card
          = signedDivs.card * (signedDivs.card * signedDivs.card) := by
              simp only [D, Finset.card_product]
        _ = signedDivs.card ^ 3 := by ring
        _ ≤ (2 * N.divisors.card) ^ 3 := Nat.pow_le_pow_left hsd 3
        _ = 8 * N.divisors.card ^ 3 := by ring
    have hdivN := hdiv N hN_pos
    have hN_rpow : (N : ℝ) ^ (eps / 3) ≤ (6 : ℝ) ^ (eps / 3) * (M : ℝ) ^ eps := by
      have hN_le_R : (N : ℝ) ≤ 6 * (M : ℝ) ^ 3 := by exact_mod_cast hN_le
      calc (N : ℝ) ^ (eps / 3)
          ≤ (6 * (M : ℝ) ^ 3) ^ (eps / 3) :=
              Real.rpow_le_rpow (by positivity) hN_le_R (by positivity)
        _ = (6 : ℝ) ^ (eps / 3) * ((M : ℝ) ^ 3) ^ (eps / 3) :=
              Real.mul_rpow (by norm_num) (by positivity)
        _ = (6 : ℝ) ^ (eps / 3) * (M : ℝ) ^ eps := by
              rw [← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_mul hM_pos.le]
              ring_nf
    have hcard_real : ((fiberTriples A x1 l c).card : ℝ) ≤ 8 * (N.divisors.card : ℝ) ^ 3 := by
      exact_mod_cast (hcard_le_D.trans hD_le)
    calc ((fiberTriples A x1 l c).card : ℝ)
        ≤ 8 * (N.divisors.card : ℝ) ^ 3 := hcard_real
      _ ≤ 8 * (C0 * (N : ℝ) ^ (eps / 9)) ^ 3 := by gcongr
      _ = 8 * C0 ^ 3 * ((N : ℝ) ^ (eps / 9)) ^ 3 := by ring
      _ = 8 * C0 ^ 3 * (N : ℝ) ^ (eps / 3) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (eps / 9)) 3,
              ← Real.rpow_mul (by positivity)]
          ring_nf
      _ ≤ 8 * C0 ^ 3 * ((6 : ℝ) ^ (eps / 3) * (M : ℝ) ^ eps) := by gcongr
      _ = C * (M : ℝ) ^ eps := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hnonempty, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Fixed-x1 fiber bound: for A subseteq Icc 1 M, x1 in A, and any (l, c),
    the number of (y1, x2, y2) in A^3 with x2 > y2 and moment sums (l, c)
    is at most C * M^eps * A.card. -/
theorem fixed_x1_fiber_card_le {eps : ℝ} (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℤ),
      (∀ z ∈ A, 1 ≤ z ∧ z ≤ M) → ∀ x1 ∈ A, ∀ (l c : ℤ),
        ((fiberTriples A x1 l c).card : ℝ) ≤ C * (M : ℝ) ^ eps * (A.card : ℝ) := by
  obtain ⟨C1, hC1_pos, hnondeg⟩ := fixed_x1_nondeg_fiber_card_le heps
  set C : ℝ := C1 + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun M hM A hA x1 hx1 l c => ?_⟩
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast (le_trans (by norm_num) hM)
  have hMrpow_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ eps := Real.one_le_rpow hM_ge1 heps.le
  have hA_pos : (1 : ℝ) ≤ A.card := by exact_mod_cast Finset.card_pos.mpr ⟨x1, hx1⟩
  by_cases hK : (l - x1) ^ 3 - c + x1 ^ 3 = 0
  · let f : ℤ × ℤ × ℤ → ℤ := fun t => t.1
    have hcard_le_A : (fiberTriples A x1 l c).card ≤ A.card := by
      apply Finset.card_le_card_of_injOn f
      · intro t ht
        exact (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
      · intro t1 ht1 t2 ht2 hfeq
        have ht1_mem := Finset.mem_filter.mp ht1
        have ht2_mem := Finset.mem_filter.mp ht2
        have ht1_A := Finset.mem_product.mp ht1_mem.1
        have ht2_A := Finset.mem_product.mp ht2_mem.1
        have hy1_1 := (hA t1.1 ht1_A.1).1
        have hy2_1 := (hA t1.2.2 (Finset.mem_product.mp ht1_A.2).2).1
        have hy1_2 := (hA t2.1 ht2_A.1).1
        have hy2_2 := (hA t2.2.2 (Finset.mem_product.mp ht2_A.2).2).1
        have hd1 := degenerate_branch_eq ht1_mem.2.1 hy1_1 hy2_1 ht1_mem.2.2.1 ht1_mem.2.2.2 hK
        have hd2 := degenerate_branch_eq ht2_mem.2.1 hy1_2 hy2_2 ht2_mem.2.2.1 ht2_mem.2.2.2 hK
        have hy1_eq : t1.1 = t2.1 := hfeq
        have hx2_eq : t1.2.1 = t2.2.1 := by linarith [hd1.1, hd2.1, hy1_eq]
        have hy2_eq : t1.2.2 = t2.2.2 := by linarith [hd1.2.1, hd2.2.1]
        exact Prod.ext hy1_eq (Prod.ext hx2_eq hy2_eq)
    have h1 : ((fiberTriples A x1 l c).card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard_le_A
    have hCm1 : 0 ≤ C - 1 := by linarith
    have hle1 : C - 1 ≤ (C - 1) * (M : ℝ) ^ eps := by
      simpa using mul_le_mul_of_nonneg_left hMrpow_ge1 hCm1
    nlinarith
  · have hnd := hnondeg M hM A hA x1 l c hK
    calc ((fiberTriples A x1 l c).card : ℝ)
        ≤ C1 * (M : ℝ) ^ eps := hnd
      _ ≤ C * (M : ℝ) ^ eps * 1 := by
          have h1 : C1 ≤ C := by linarith
          calc C1 * (M : ℝ) ^ eps
              ≤ C * (M : ℝ) ^ eps := by gcongr
            _ = C * (M : ℝ) ^ eps * 1 := by ring
      _ ≤ C * (M : ℝ) ^ eps * (A.card : ℝ) := by gcongr

/-- Full two-chord representation set for target (l, c), storing (x1, y1, x2, y2). -/
def R2Set (A : Finset ℤ) (l c : ℤ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (A ×ˢ A ×ˢ A ×ˢ A).filter (fun q =>
    q.2.1 < q.1 ∧ q.2.2.2 < q.2.2.1 ∧
    q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = l ∧
    q.1 ^ 3 - q.2.1 ^ 3 + q.2.2.1 ^ 3 - q.2.2.2 ^ 3 = c)

/-- Representation count R_2(l, c). -/
def R2 (A : Finset ℤ) (l c : ℤ) : ℕ :=
  (R2Set A l c).card

/-- Total ordered cubic chord count S on A. -/
def chordCount (A : Finset ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.2 < p.1)).card

/-- Total fiber upper bound: R_2(l, c) <= C_eps * M^eps * |A| for all (l, c). -/
theorem R2_le_rpow_mul_card {eps : ℝ} (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℤ),
      (∀ z ∈ A, 1 ≤ z ∧ z ≤ M) → ∀ (l c : ℤ),
        (R2 A l c : ℝ) ≤ C * (M : ℝ) ^ eps * (A.card : ℝ) := by
  obtain ⟨C1, hC1_pos, hnondeg⟩ := fixed_x1_nondeg_fiber_card_le heps
  set C : ℝ := C1 + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun M hM A hA l c => ?_⟩
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast (le_trans (by norm_num) hM)
  have hMrpow_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ eps := Real.one_le_rpow hM_ge1 heps.le
  let nondeg := (R2Set A l c).filter (fun q => (l - q.1) ^ 3 - c + q.1 ^ 3 ≠ 0)
  let deg := (R2Set A l c).filter (fun q => (l - q.1) ^ 3 - c + q.1 ^ 3 = 0)
  have hsplit : (R2Set A l c).card = nondeg.card + deg.card := by
    have h := Finset.card_filter_add_card_filter_not (s := R2Set A l c)
      (fun q : ℤ × ℤ × ℤ × ℤ => (l - q.1) ^ 3 - c + q.1 ^ 3 ≠ 0)
    simpa [nondeg, deg, not_not] using h.symm
  have hnondeg_le : (nondeg.card : ℝ) ≤ C1 * (M : ℝ) ^ eps * (A.card : ℝ) := by
    let g : ℤ → Finset (ℤ × ℤ × ℤ × ℤ) := fun x1 =>
      (fiberTriples A x1 l c).image (fun t => (x1, t.1, t.2.1, t.2.2))
    have hsub : nondeg ⊆ (A.filter (fun x1 => (l - x1) ^ 3 - c + x1 ^ 3 ≠ 0)).biUnion g := by
      intro q hq
      have hq_mem := Finset.mem_filter.mp hq
      have hq_R2 := Finset.mem_filter.mp hq_mem.1
      have hq_prod := Finset.mem_product.mp hq_R2.1
      have hq_p1 := Finset.mem_product.mp hq_prod.2
      have hq_p2 := Finset.mem_product.mp hq_p1.2
      rw [Finset.mem_biUnion]
      refine ⟨q.1, Finset.mem_filter.mpr ⟨hq_prod.1, hq_mem.2⟩, Finset.mem_image.mpr ?_⟩
      refine ⟨(q.2.1, q.2.2.1, q.2.2.2), ?_, rfl⟩
      rw [fiberTriples, Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨hq_p1.1, Finset.mem_product.mpr ⟨hq_p2.1, hq_p2.2⟩⟩,
        hq_R2.2.2.1, hq_R2.2.2.2.1, hq_R2.2.2.2.2⟩
    have hcard_le : nondeg.card ≤
        ∑ x1 ∈ A.filter (fun x1 => (l - x1) ^ 3 - c + x1 ^ 3 ≠ 0),
          (fiberTriples A x1 l c).card := by
      calc nondeg.card
          ≤ ((A.filter (fun x1 => (l - x1) ^ 3 - c + x1 ^ 3 ≠ 0)).biUnion g).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ x1 ∈ A.filter (fun x1 => (l - x1) ^ 3 - c + x1 ^ 3 ≠ 0), (g x1).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ x1 ∈ A.filter (fun x1 => (l - x1) ^ 3 - c + x1 ^ 3 ≠ 0),
              (fiberTriples A x1 l c).card := by
            apply Finset.sum_le_sum
            intro x1 _
            exact Finset.card_image_le
    have hsum_real : (nondeg.card : ℝ) ≤
        ∑ x1 ∈ A.filter (fun x1 => (l - x1) ^ 3 - c + x1 ^ 3 ≠ 0),
          ((fiberTriples A x1 l c).card : ℝ) := by
      exact_mod_cast hcard_le
    have hfilter_card :
        ((A.filter (fun x1 => (l - x1) ^ 3 - c + x1 ^ 3 ≠ 0)).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast (Finset.card_filter_le A _)
    calc (nondeg.card : ℝ)
        ≤ ∑ x1 ∈ A.filter (fun x1 => (l - x1) ^ 3 - c + x1 ^ 3 ≠ 0),
            ((fiberTriples A x1 l c).card : ℝ) := hsum_real
      _ ≤ ∑ _x1 ∈ A.filter (fun x1 => (l - x1) ^ 3 - c + x1 ^ 3 ≠ 0),
            (C1 * (M : ℝ) ^ eps) := by
          apply Finset.sum_le_sum
          intro x1 hx1
          exact hnondeg M hM A hA x1 l c (Finset.mem_filter.mp hx1).2
      _ = ((A.filter (fun x1 => (l - x1) ^ 3 - c + x1 ^ 3 ≠ 0)).card : ℝ) *
            (C1 * (M : ℝ) ^ eps) := by simp [Finset.sum_const]
      _ ≤ (A.card : ℝ) * (C1 * (M : ℝ) ^ eps) := by gcongr
      _ = C1 * (M : ℝ) ^ eps * (A.card : ℝ) := by ring
  have hdeg_le : (deg.card : ℝ) ≤ (A.card : ℝ) := by
    have hdeg_nat : deg.card ≤ A.card := by
      apply Finset.card_le_card_of_injOn (fun q => q.2.1)
      · intro q hq
        have hq_mem := Finset.mem_filter.mp hq
        have hq_R2 := Finset.mem_filter.mp hq_mem.1
        have hq_prod := Finset.mem_product.mp hq_R2.1
        exact (Finset.mem_product.mp hq_prod.2).1
      · intro q1 hq1 q2 hq2 hy1_eq
        have h1 := Finset.mem_filter.mp hq1
        have h2 := Finset.mem_filter.mp hq2
        have hr1 := Finset.mem_filter.mp h1.1
        have hr2 := Finset.mem_filter.mp h2.1
        have hp1 := Finset.mem_product.mp hr1.1
        have hp1' := Finset.mem_product.mp hp1.2
        have hp1'' := Finset.mem_product.mp hp1'.2
        have hp2 := Finset.mem_product.mp hr2.1
        have hp2' := Finset.mem_product.mp hp2.2
        have hp2'' := Finset.mem_product.mp hp2'.2
        have hx1_1 := (hA q1.1 hp1.1).1
        have hy1_1 := (hA q1.2.1 hp1'.1).1
        have hy2_1 := (hA q1.2.2.2 hp1''.2).1
        have hx1_2 := (hA q2.1 hp2.1).1
        have hy1_2 := (hA q2.2.1 hp2'.1).1
        have hy2_2 := (hA q2.2.2.2 hp2''.2).1
        have hd1 := degenerate_branch_eq hr1.2.2.1 hy1_1 hy2_1
          hr1.2.2.2.1 hr1.2.2.2.2 h1.2
        have hd2 := degenerate_branch_eq hr2.2.2.1 hy1_2 hy2_2
          hr2.2.2.2.1 hr2.2.2.2.2 h2.2
        have hl_pos : 0 < l := by
          linarith [hr1.2.1, hd1.1, hr1.2.2.1, hd1.2.1]
        have hu := unique_pair_of_diff_cubic hl_pos hx1_1 hy2_1 hx1_2 hy2_2
          hd1.2.1 hd1.2.2 hd2.2.1 hd2.2.2
        have hx2_eq : q1.2.2.1 = q2.2.2.1 := by linarith [hd1.1, hd2.1, hy1_eq]
        exact Prod.ext hu.1 (Prod.ext hy1_eq (Prod.ext hx2_eq hu.2))
    exact_mod_cast hdeg_nat
  have hR2_eq : (R2 A l c : ℝ) = (nondeg.card : ℝ) + (deg.card : ℝ) := by
    rw [R2, hsplit]
    push_cast
    rfl
  calc (R2 A l c : ℝ)
      = (nondeg.card : ℝ) + (deg.card : ℝ) := hR2_eq
    _ ≤ C1 * (M : ℝ) ^ eps * (A.card : ℝ) + (A.card : ℝ) := by linarith
    _ ≤ C1 * (M : ℝ) ^ eps * (A.card : ℝ) + 1 * (M : ℝ) ^ eps * (A.card : ℝ) := by
        gcongr
        nlinarith
    _ = C * (M : ℝ) ^ eps * (A.card : ℝ) := by ring

/-- Energy corollary: summing R_2(l, c)^2 over any finite target set T is bounded by
    C_eps * M^eps * |A| * S^2, where S = chordCount A. -/
theorem R2_sq_sum_le {eps : ℝ} (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℤ),
      (∀ z ∈ A, 1 ≤ z ∧ z ≤ M) → ∀ (T : Finset (ℤ × ℤ)),
        ∑ p ∈ T, (R2 A p.1 p.2 : ℝ) ^ 2 ≤
          C * (M : ℝ) ^ eps * (A.card : ℝ) * (chordCount A : ℝ) ^ 2 := by
  obtain ⟨C, hC_pos, hR2⟩ := R2_le_rpow_mul_card heps
  refine ⟨C, hC_pos, fun M hM A hA T => ?_⟩
  let chords := (A ×ˢ A).filter (fun p => p.2 < p.1)
  have hsum_le_S2 : ∑ p ∈ T, R2 A p.1 p.2 ≤ (chordCount A) ^ 2 := by
    have hdisj : (T : Set (ℤ × ℤ)).PairwiseDisjoint (fun p => R2Set A p.1 p.2) := by
      intro p1 _ p2 _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro q hq1 hq2
      have h1 := (Finset.mem_filter.mp hq1).2.2.2
      have h2 := (Finset.mem_filter.mp hq2).2.2.2
      apply hne
      ext <;> linarith [h1.1, h1.2, h2.1, h2.2]
    let chords2 : Finset (ℤ × ℤ × ℤ × ℤ) :=
      (chords ×ˢ chords).image (fun x => (x.1.1, x.1.2, x.2.1, x.2.2))
    have hbiUnion_sub : T.biUnion (fun p => R2Set A p.1 p.2) ⊆ chords2 := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨p, _, hqp⟩
      have hq_mem := Finset.mem_filter.mp hqp
      have hq_prod := Finset.mem_product.mp hq_mem.1
      have hq_p1 := Finset.mem_product.mp hq_prod.2
      have hq_p2 := Finset.mem_product.mp hq_p1.2
      rw [Finset.mem_image]
      refine ⟨((q.1, q.2.1), (q.2.2.1, q.2.2.2)), Finset.mem_product.mpr ?_, rfl⟩
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq_prod.1, hq_p1.1⟩, hq_mem.2.1⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq_p2.1, hq_p2.2⟩, hq_mem.2.2.1⟩⟩
    calc ∑ p ∈ T, R2 A p.1 p.2
        = (T.biUnion (fun p => R2Set A p.1 p.2)).card :=
            (Finset.card_biUnion hdisj).symm
      _ ≤ chords2.card := Finset.card_le_card hbiUnion_sub
      _ ≤ (chords ×ˢ chords).card := Finset.card_image_le
      _ = chords.card * chords.card := Finset.card_product _ _
      _ = (chordCount A) ^ 2 := by rw [chordCount, sq]
  have hsum_real : ∑ p ∈ T, (R2 A p.1 p.2 : ℝ) ≤ (chordCount A : ℝ) ^ 2 := by
    exact_mod_cast hsum_le_S2
  calc ∑ p ∈ T, (R2 A p.1 p.2 : ℝ) ^ 2
      = ∑ p ∈ T, (R2 A p.1 p.2 : ℝ) * (R2 A p.1 p.2 : ℝ) := by
          apply Finset.sum_congr rfl; intro p _; ring
    _ ≤ ∑ p ∈ T, (C * (M : ℝ) ^ eps * (A.card : ℝ)) * (R2 A p.1 p.2 : ℝ) := by
          apply Finset.sum_le_sum
          intro p _
          have hb := hR2 M hM A hA p.1 p.2
          exact mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)
    _ = (C * (M : ℝ) ^ eps * (A.card : ℝ)) * ∑ p ∈ T, (R2 A p.1 p.2 : ℝ) := by
          rw [← Finset.mul_sum]
    _ ≤ (C * (M : ℝ) ^ eps * (A.card : ℝ)) * (chordCount A : ℝ) ^ 2 := by
          gcongr

end TwoMomentSumDivisorBound
