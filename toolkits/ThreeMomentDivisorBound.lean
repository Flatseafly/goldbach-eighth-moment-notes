import Mathlib

namespace ThreeMomentDivisorBound

/-- Algebraic identity relating the first three moment differences of four integers
    to the product of their four cross-differences. -/
theorem threeMoment_crossDiff_identity (a b c d : ℤ) :
    4 * (a + b - c - d) * (a ^ 3 + b ^ 3 - c ^ 3 - d ^ 3) -
      3 * (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) ^ 2 - (a + b - c - d) ^ 4 =
    -12 * (a - c) * (a - d) * (b - c) * (b - d) := by
  ring

/-- Hypothesis-packaged form of the three-moment cross-difference identity. -/
theorem threeMoment_crossDiff_identity_of_eq {a b c d l mu nu : ℤ}
    (hl : a + b - c - d = l)
    (hmu : a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 = mu)
    (hnu : a ^ 3 + b ^ 3 - c ^ 3 - d ^ 3 = nu) :
    4 * l * nu - 3 * mu ^ 2 - l ^ 4 =
      -12 * (a - c) * (a - d) * (b - c) * (b - d) := by
  subst hl; subst hmu; subst hnu
  exact threeMoment_crossDiff_identity a b c d

/-- When the first moment difference vanishes, the second moment difference equals
    2 * (a - c) * (a - d). -/
theorem twoMoment_eq_of_oneMoment_zero {a b c d : ℤ}
    (hl : a + b - c - d = 0) :
    a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 = 2 * (a - c) * (a - d) := by
  have hd : d = a + b - c := by linarith
  rw [hd]
  ring

/-- Translation uniqueness: two quadruples of pairwise distinct integers with identical
    three-moment differences and identical four cross-differences must be equal. -/
theorem translation_uniqueness {a b c d a' b' c' d' : ℤ}
    (hac : a ≠ c) (had : a ≠ d)
    (_hl : a + b - c - d = a' + b' - c' - d')
    (hmu : a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 = a' ^ 2 + b' ^ 2 - c' ^ 2 - d' ^ 2)
    (hnu : a ^ 3 + b ^ 3 - c ^ 3 - d ^ 3 = a' ^ 3 + b' ^ 3 - c' ^ 3 - d' ^ 3)
    (h1 : a - c = a' - c') (h2 : a - d = a' - d')
    (_h3 : b - c = b' - c') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  set t : ℤ := a' - a
  have ha' : a' = a + t := by simp [t]
  have hc' : c' = c + t := by linarith [h1]
  have hd' : d' = d + t := by linarith [h2]
  have hb' : b' = b + t := by linarith
  have hmu_diff : 2 * t * (a + b - c - d) = 0 := by
    have : a' ^ 2 + b' ^ 2 - c' ^ 2 - d' ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) =
        2 * t * (a + b - c - d) := by
      rw [ha', hb', hc', hd']
      ring
    linarith
  have ht_zero : t = 0 := by
    by_cases hl0 : a + b - c - d = 0
    · have hmu_ne : a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 ≠ 0 := by
        rw [twoMoment_eq_of_oneMoment_zero hl0]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hac))
          (sub_ne_zero.mpr had)
      have hnu_diff : 3 * t * (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) = 0 := by
        have : a' ^ 3 + b' ^ 3 - c' ^ 3 - d' ^ 3 - (a ^ 3 + b ^ 3 - c ^ 3 - d ^ 3) =
            3 * t * (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) + 3 * t ^ 2 * (a + b - c - d) := by
          rw [ha', hb', hc', hd']
          ring
        rw [hl0, mul_zero, add_zero] at this
        linarith
      rcases mul_eq_zero.mp hnu_diff with h3t | hmu0
      · exact (mul_eq_zero.mp h3t).resolve_left (by norm_num)
      · exact False.elim (hmu_ne hmu0)
    · rcases mul_eq_zero.mp hmu_diff with h2t | hhl
      · exact (mul_eq_zero.mp h2t).resolve_left (by norm_num)
      · exact False.elim (hl0 hhl)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Elementary prime-power bound: for any prime p >= 2 and eps > 0,
    (k + 1) <= (1 / min 1 (eps * log 2)) * p ^ (k * eps). -/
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

/-- Elementary O_eps(n^eps) upper bound on the number of divisors of any positive integer n. -/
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

/-- Helper: any nonzero integer factor dividing K in Z belongs to signed divisors of K.natAbs. -/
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

/-- Predicate for a quadruple of integers in Icc 1 M being pairwise distinct
    and having fixed three-moment differences (l, mu, nu). -/
def validQuad (M : ℕ) (l mu nu : ℤ) (q : ℤ × ℤ × ℤ × ℤ) : Bool :=
  let a := q.1
  let b := q.2.1
  let c := q.2.2.1
  let d := q.2.2.2
  decide (1 ≤ a ∧ a ≤ M ∧ 1 ≤ b ∧ b ≤ M ∧ 1 ≤ c ∧ c ≤ M ∧ 1 ≤ d ∧ d ≤ M ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    a + b - c - d = l ∧
    a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 = mu ∧
    a ^ 3 + b ^ 3 - c ^ 3 - d ^ 3 = nu)

/-- Finite set of all valid quadruples in [1, M]^4 with three-moment differences (l, mu, nu). -/
def validQuadFinset (M : ℕ) (l mu nu : ℤ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let box : Finset ℤ := Finset.Icc 1 (M : ℤ)
  (((box ×ˢ box) ×ˢ (box ×ˢ box)).image (fun x => (x.1.1, x.1.2, x.2.1, x.2.2))).filter
    (fun q => validQuad M l mu nu q)

/-- Main divisor-bound counting theorem for the three-moment system:
    for every eps > 0, there exists C > 0 such that for every M >= 2 and every (l, mu, nu),
    the number of pairwise distinct quadruples in [1, M]^4 with moment differences (l, mu, nu)
    is at most C * M ^ eps. -/
theorem threeMoment_quad_card_le {eps : ℝ} (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (l mu nu : ℤ),
      ((validQuadFinset M l mu nu).card : ℝ) ≤ C * (M : ℝ) ^ eps := by
  obtain ⟨C0, hC0_pos, hdiv⟩ := divisor_card_le_rpow (eps := eps / 16) (by linarith)
  set C : ℝ := 16 * C0 ^ 4 * (12 : ℝ) ^ (eps / 4)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun M hM l mu nu => ?_⟩
  let S := validQuadFinset M l mu nu
  by_cases hS : S.Nonempty
  · obtain ⟨q0, hq0⟩ := hS
    have hq0_spec : validQuad M l mu nu q0 = true := (Finset.mem_filter.mp hq0).2
    simp only [validQuad, decide_eq_true_eq] at hq0_spec
    rcases hq0_spec with ⟨ha1, haM, hb1, hbM, hc1, hcM, hd1, hdM,
      _, hac0, had0, hbc0, hbd0, _, hl0, hmu0, hnu0⟩
    set K : ℤ := -(4 * l * nu - 3 * mu ^ 2 - l ^ 4)
    have hK_eq0 : 12 * (q0.1 - q0.2.2.1) * (q0.1 - q0.2.2.2) *
        (q0.2.1 - q0.2.2.1) * (q0.2.1 - q0.2.2.2) = K := by
      have hid := threeMoment_crossDiff_identity_of_eq hl0 hmu0 hnu0
      linarith
    have hK_ne : K ≠ 0 := by
      rw [← hK_eq0]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (sub_ne_zero.mpr hac0)) (sub_ne_zero.mpr had0))
        (sub_ne_zero.mpr hbc0)) (sub_ne_zero.mpr hbd0)
    set N : ℕ := K.natAbs
    have hN_ne : N ≠ 0 := Int.natAbs_ne_zero.mpr hK_ne
    have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN_ne
    have hN_le : N ≤ 12 * M ^ 4 := by
      have habs : ∀ x y : ℤ, 1 ≤ x → x ≤ M → 1 ≤ y → y ≤ M → (x - y).natAbs ≤ M := by
        intro x y hx1 hxM hy1 hyM
        omega
      have ha1' := habs _ _ ha1 haM hc1 hcM
      have ha2' := habs _ _ ha1 haM hd1 hdM
      have hb1' := habs _ _ hb1 hbM hc1 hcM
      have hb2' := habs _ _ hb1 hbM hd1 hdM
      have hN_prod : N = 12 * (q0.1 - q0.2.2.1).natAbs * (q0.1 - q0.2.2.2).natAbs *
          (q0.2.1 - q0.2.2.1).natAbs * (q0.2.1 - q0.2.2.2).natAbs := by
        have : N = (12 * (q0.1 - q0.2.2.1) * (q0.1 - q0.2.2.2) *
            (q0.2.1 - q0.2.2.1) * (q0.2.1 - q0.2.2.2)).natAbs := by rw [hK_eq0]
        rw [this]
        simp only [Int.natAbs_mul]
        rfl
      calc N = 12 * (q0.1 - q0.2.2.1).natAbs * (q0.1 - q0.2.2.2).natAbs *
            (q0.2.1 - q0.2.2.1).natAbs * (q0.2.1 - q0.2.2.2).natAbs := hN_prod
        _ ≤ 12 * M * M * M * M := by gcongr
        _ = 12 * M ^ 4 := by ring
    let signedDivs : Finset ℤ :=
      (N.divisors ×ˢ ({1, -1} : Finset ℤ)).image (fun p => (p.1 : ℤ) * p.2)
    let D : Finset (ℤ × ℤ × ℤ × ℤ) :=
      ((signedDivs ×ˢ signedDivs) ×ˢ (signedDivs ×ˢ signedDivs)).image
        (fun x => (x.1.1, x.1.2, x.2.1, x.2.2))
    let f : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ :=
      fun q => (q.1 - q.2.2.1, q.1 - q.2.2.2, q.2.1 - q.2.2.1, q.2.1 - q.2.2.2)
    have hS_card_le_D : S.card ≤ D.card := by
      apply Finset.card_le_card_of_injOn f
      · intro q hq
        have hq_spec : validQuad M l mu nu q = true := (Finset.mem_filter.mp hq).2
        simp only [validQuad, decide_eq_true_eq] at hq_spec
        rcases hq_spec with ⟨_, _, _, _, _, _, _, _, _, hac, had, hbc, hbd, _, hl, hmu, hnu⟩
        have hK_eq : 12 * (q.1 - q.2.2.1) * (q.1 - q.2.2.2) *
            (q.2.1 - q.2.2.1) * (q.2.1 - q.2.2.2) = K := by
          have hid := threeMoment_crossDiff_identity_of_eq hl hmu hnu
          linarith
        have hN_eq : N = 12 * (q.1 - q.2.2.1).natAbs * (q.1 - q.2.2.2).natAbs *
            (q.2.1 - q.2.2.1).natAbs * (q.2.1 - q.2.2.2).natAbs := by
          have : N = (12 * (q.1 - q.2.2.1) * (q.1 - q.2.2.2) *
              (q.2.1 - q.2.2.1) * (q.2.1 - q.2.2.2)).natAbs := by rw [hK_eq]
          rw [this]
          simp only [Int.natAbs_mul]
          rfl
        have hd1 : (q.1 - q.2.2.1).natAbs ∣ N := by
          rw [hN_eq]
          exact ⟨12 * (q.1 - q.2.2.2).natAbs * (q.2.1 - q.2.2.1).natAbs *
            (q.2.1 - q.2.2.2).natAbs, by ring⟩
        have hd2 : (q.1 - q.2.2.2).natAbs ∣ N := by
          rw [hN_eq]
          exact ⟨12 * (q.1 - q.2.2.1).natAbs * (q.2.1 - q.2.2.1).natAbs *
            (q.2.1 - q.2.2.2).natAbs, by ring⟩
        have hd3 : (q.2.1 - q.2.2.1).natAbs ∣ N := by
          rw [hN_eq]
          exact ⟨12 * (q.1 - q.2.2.1).natAbs * (q.1 - q.2.2.2).natAbs *
            (q.2.1 - q.2.2.2).natAbs, by ring⟩
        have hd4 : (q.2.1 - q.2.2.2).natAbs ∣ N := by
          rw [hN_eq]
          exact ⟨12 * (q.1 - q.2.2.1).natAbs * (q.1 - q.2.2.2).natAbs *
            (q.2.1 - q.2.2.1).natAbs, by ring⟩
        have hm1 := mem_signedDivisors_of_dvd (sub_ne_zero.mpr hac) hd1 hN_ne
        have hm2 := mem_signedDivisors_of_dvd (sub_ne_zero.mpr had) hd2 hN_ne
        have hm3 := mem_signedDivisors_of_dvd (sub_ne_zero.mpr hbc) hd3 hN_ne
        have hm4 := mem_signedDivisors_of_dvd (sub_ne_zero.mpr hbd) hd4 hN_ne
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨((q.1 - q.2.2.1, q.1 - q.2.2.2), (q.2.1 - q.2.2.1, q.2.1 - q.2.2.2)),
          Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hm1, hm2⟩,
            Finset.mem_product.mpr ⟨hm3, hm4⟩⟩, rfl⟩
      · intro q1 hq1 q2 hq2 hfeq
        have hq1_spec : validQuad M l mu nu q1 = true := (Finset.mem_filter.mp hq1).2
        have hq2_spec : validQuad M l mu nu q2 = true := (Finset.mem_filter.mp hq2).2
        simp only [validQuad, decide_eq_true_eq] at hq1_spec hq2_spec
        rcases hq1_spec with ⟨_, _, _, _, _, _, _, _, _, hac1, had1, _, _, _, hl1, hmu1, hnu1⟩
        rcases hq2_spec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hl2, hmu2, hnu2⟩
        simp only [f, Prod.mk.injEq] at hfeq
        rcases hfeq with ⟨he1, he2, he3, _⟩
        have hu := translation_uniqueness hac1 had1
          (by linarith) (by linarith) (by linarith) he1 he2 he3
        rcases hu with ⟨ha, hb, hc, hd⟩
        exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))
    have hD_card_le : D.card ≤ 16 * N.divisors.card ^ 4 := by
      have hsd : signedDivs.card ≤ 2 * N.divisors.card := by
        calc signedDivs.card
            ≤ (N.divisors ×ˢ ({1, -1} : Finset ℤ)).card := Finset.card_image_le
          _ = N.divisors.card * ({1, -1} : Finset ℤ).card := Finset.card_product _ _
          _ ≤ N.divisors.card * 2 := by
              gcongr
              exact Finset.card_le_two
          _ = 2 * N.divisors.card := Nat.mul_comm _ _
      calc D.card
          ≤ ((signedDivs ×ˢ signedDivs) ×ˢ (signedDivs ×ˢ signedDivs)).card :=
              Finset.card_image_le
        _ = (signedDivs.card * signedDivs.card) * (signedDivs.card * signedDivs.card) := by
            simp only [Finset.card_product]
        _ = signedDivs.card ^ 4 := by ring
        _ ≤ (2 * N.divisors.card) ^ 4 := Nat.pow_le_pow_left hsd 4
        _ = 16 * N.divisors.card ^ 4 := by ring
    have hdivN := hdiv N hN_pos
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hM)
    have hN_rpow : (N : ℝ) ^ (eps / 4) ≤ (12 : ℝ) ^ (eps / 4) * (M : ℝ) ^ eps := by
      have hN_le_R : (N : ℝ) ≤ 12 * (M : ℝ) ^ 4 := by exact_mod_cast hN_le
      calc (N : ℝ) ^ (eps / 4)
          ≤ (12 * (M : ℝ) ^ 4) ^ (eps / 4) := by
              exact Real.rpow_le_rpow (by positivity) hN_le_R (by positivity)
        _ = (12 : ℝ) ^ (eps / 4) * ((M : ℝ) ^ 4) ^ (eps / 4) := by
              rw [Real.mul_rpow (by norm_num) (by positivity)]
        _ = (12 : ℝ) ^ (eps / 4) * (M : ℝ) ^ eps := by
              rw [← Real.rpow_natCast (M : ℝ) 4, ← Real.rpow_mul hM_pos.le]
              ring_nf
    have hS_real : (S.card : ℝ) ≤ 16 * (N.divisors.card : ℝ) ^ 4 := by
      exact_mod_cast (hS_card_le_D.trans hD_card_le)
    calc (S.card : ℝ)
        ≤ 16 * (N.divisors.card : ℝ) ^ 4 := hS_real
      _ ≤ 16 * (C0 * (N : ℝ) ^ (eps / 16)) ^ 4 := by gcongr
      _ = 16 * C0 ^ 4 * ((N : ℝ) ^ (eps / 16)) ^ 4 := by ring
      _ = 16 * C0 ^ 4 * (N : ℝ) ^ (eps / 4) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (eps / 16)) 4,
              ← Real.rpow_mul (by positivity)]
          ring_nf
      _ ≤ 16 * C0 ^ 4 * ((12 : ℝ) ^ (eps / 4) * (M : ℝ) ^ eps) := by gcongr
      _ = C * (M : ℝ) ^ eps := by ring
  · have hS_empty : validQuadFinset M l mu nu = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hS
    rw [hS_empty, Finset.card_empty, Nat.cast_zero]
    positivity

end ThreeMomentDivisorBound
