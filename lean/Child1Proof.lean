import Mathlib

namespace Conjectures.Cuts.Cut5b31165dChild1

open Finset Polynomial
open scoped BigOperators

private noncomputable def differencePolynomial (P : Polynomial ℤ) (h u : ℤ) : Polynomial ℤ :=
  P.taylor h - P - Polynomial.C u

private theorem differencePolynomial_ne_zero (P : Polynomial ℤ) (h u : ℤ)
    (hdegree : 2 ≤ P.natDegree) (hh : h ≠ 0) :
    differencePolynomial P h u ≠ 0 := by
  let k := P.natDegree - 1
  let H := P.hasseDeriv k
  have hk0 : k ≠ 0 := by dsimp [k]; omega
  have h1k : 1 + k = P.natDegree := by dsimp [k]; omega
  have hHdeg : H.natDegree ≤ 1 := by
    apply (Polynomial.natDegree_hasseDeriv_le P k).trans
    dsimp [k]
    omega
  have hH_eval : H.eval h = H.coeff 1 * h + H.coeff 0 := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hHdeg]
    simp
  have hP0 : P ≠ 0 := by
    intro he
    simp [he] at hdegree
  have hH1 : H.coeff 1 ≠ 0 := by
    change (P.hasseDeriv k).coeff 1 ≠ 0
    rw [Polynomial.hasseDeriv_coeff, h1k, Polynomial.coeff_natDegree]
    apply mul_ne_zero
    · exact_mod_cast (Nat.choose_pos (show k ≤ P.natDegree by dsimp [k]; omega)).ne'
    · exact Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hH0 : H.coeff 0 = P.coeff k := by
    change (P.hasseDeriv k).coeff 0 = P.coeff k
    rw [Polynomial.hasseDeriv_coeff]
    simp
  have hC : ((Polynomial.C u).coeff k) = 0 :=
    Polynomial.coeff_C_of_ne_zero hk0
  have hq : (differencePolynomial P h u).coeff k = H.coeff 1 * h := by
    simp only [differencePolynomial, Polynomial.coeff_sub, Polynomial.taylor_coeff, hC]
    change H.eval h - P.coeff k - 0 = H.coeff 1 * h
    rw [hH_eval, hH0]
    ring
  intro he
  rw [he, Polynomial.coeff_zero] at hq
  exact (mul_ne_zero hH1 hh) hq.symm

private theorem differencePolynomial_natDegree_le (P : Polynomial ℤ) (h u : ℤ) :
    (differencePolynomial P h u).natDegree ≤ P.natDegree := by
  unfold differencePolynomial
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · simp

private theorem differencePolynomial_eval (P : Polynomial ℤ) (h u x : ℤ) :
    (differencePolynomial P h u).eval x = P.eval (x + h) - P.eval x - u := by
  simp [differencePolynomial, Polynomial.taylor_apply, Polynomial.eval_comp]

private def signedDivisors (u : ℤ) : Finset ℤ :=
  (u.natAbs.divisors.image fun d : ℕ => (d : ℤ)) ∪
    (u.natAbs.divisors.image fun d : ℕ => -(d : ℤ))

private theorem signedDivisors_card (u : ℤ) :
    (signedDivisors u).card ≤ 2 * u.natAbs.divisors.card := by
  unfold signedDivisors
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

private theorem signedDivisors_mem {u h : ℤ} (hu : u ≠ 0) (hd : h ∣ u) :
    h ∈ signedDivisors u := by
  have habs : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hu
  have hh : h.natAbs ∈ u.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd, habs⟩
  unfold signedDivisors
  by_cases hn : 0 ≤ h
  · exact mem_union_left _ (mem_image.mpr ⟨h.natAbs, hh, Int.natAbs_of_nonneg hn⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨h.natAbs, hh,
      (Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hn)).symm⟩)

private theorem signedDivisors_ne_zero {u h : ℤ} (hh : h ∈ signedDivisors u) : h ≠ 0 := by
  have hpos {n : ℕ} (hn : n ∈ u.natAbs.divisors) : 0 < n := Nat.pos_of_mem_divisors hn
  unfold signedDivisors at hh
  rcases mem_union.mp hh with hh | hh
  · obtain ⟨n, hn, rfl⟩ := mem_image.mp hh
    exact Int.ofNat_ne_zero.mpr (hpos hn).ne'
  · obtain ⟨n, hn, rfl⟩ := mem_image.mp hh
    exact neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr (hpos hn).ne')

private theorem divisorPower (K : ℕ) (_hK : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ^ K ≤ C * n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) K
    (by norm_num : (1 : ℝ) < 2)).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨E, hE⟩ := Filter.eventually_atTop.mp hl
  let c : ℝ := (2 : ℝ) ^ K * ((E : ℝ) + 1) ^ K
  have hc : 1 ≤ c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) E]))
  have small (e : ℕ) : ((e : ℝ) + 1) ^ K ≤ c * (2 : ℝ) ^ e := by
    by_cases h : e ≤ E
    · calc
        ((e : ℝ) + 1) ^ K ≤ ((E : ℝ) + 1) ^ K := pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast Nat.add_le_add_right h 1) K
        _ ≤ c := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        _ ≤ c * (2 : ℝ) ^ e := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    · have he := hE e (by omega)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at he
      have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (by omega : 1 ≤ e)
      have h2e : (e : ℝ) + 1 ≤ 2 * (e : ℝ) := by linarith
      have hE1 : (1 : ℝ) ≤ ((E : ℝ) + 1) ^ K :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) E])
      calc
        ((e : ℝ) + 1) ^ K ≤ (2 * (e : ℝ)) ^ K := pow_le_pow_left₀ (by positivity) h2e K
        _ = (2 : ℝ) ^ K * (e : ℝ) ^ K := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_left he (by positivity)
        _ ≤ c * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) hE1) (by positivity)
  let P : ℕ := 2 ^ K
  refine ⟨c ^ P, one_le_pow₀ hc, ?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p)) = n := by
    exact_mod_cast (by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n)
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p : ℝ) + 1) ^ K ≤ (if p < P then c else 1) * (p : ℝ) ^ (n.factorization p) := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ, (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
        intro e
        induction e with
        | zero => norm_num
        | succ e ih =>
          push_cast
          rw [pow_succ]
          linarith [show (0 : ℝ) ≤ e by positivity]
      calc
        _ ≤ ((2 : ℝ) ^ n.factorization p) ^ K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2 : ℝ) ^ K) ^ n.factorization p := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (show 2 ^ K ≤ p by omega)) _
  have hcount : ((n.primeFactors.filter (· < P)).card) ≤ P := by
    have : n.primeFactors.filter (· < P) ⊆ range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p < P then c else 1) ≤ c ^ P := by
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne', Nat.cast_prod, ← prod_pow]
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < P then c else 1) * (p : ℝ) ^ (n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by
      rw [prod_mul_distrib, hprod]
      exact mul_le_mul_of_nonneg_right hfactor (by positivity)

private theorem divisor_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ δ := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hKpos : 0 < K := by
    by_contra! h0
    have hK0 : K = 0 := by omega
    rw [hK0, Nat.cast_zero] at hK
    have : 0 < 1 / δ := one_div_pos.mpr hδ
    linarith
  have hK_le : (1 : ℝ) / (K : ℝ) ≤ δ := by
    have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
    have h1 : 1 < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
    exact (div_le_iff₀ hKR).mpr (by linarith)
  obtain ⟨C, hC1, hpow⟩ := divisorPower K hKpos
  let p : ℝ := 1 / (K : ℝ)
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hC0 : 0 ≤ C := hCpos.le
  refine ⟨C ^ p, Real.rpow_pos_of_pos hCpos p, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
  have h1 := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) K)
    (hpow m hm) hp0
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
    Real.mul_rpow hC0 (Nat.cast_nonneg m)] at h1
  have hKp : (K : ℝ) * p = 1 := by dsimp [p]; field_simp [hKR]
  rw [hKp, Real.rpow_one] at h1
  have hm_exp : (m : ℝ) ^ p ≤ (m : ℝ) ^ δ :=
    Real.rpow_le_rpow_of_exponent_le hm1 hK_le
  exact h1.trans (mul_le_mul_of_nonneg_left hm_exp (Real.rpow_nonneg hC0 p))

private def evalFiberFin (P : Polynomial ℤ) (A : Finset ℕ) (v : ℤ) : Finset ℕ :=
  A.filter fun a => P.eval (a : ℤ) = v

private theorem evalFiberFin_card_le (P : Polynomial ℤ) (A : Finset ℕ) (v : ℤ)
    (hdeg : 0 < P.natDegree) :
    (evalFiberFin P A v).card ≤ P.natDegree := by
  let f : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  have hcard : (evalFiberFin P A v).card = ((evalFiberFin P A v).map f).card :=
    (Finset.card_map f).symm
  let B := A.map f
  have hsub : (evalFiberFin P A v).map f ⊆ B.filter fun z => P.eval z = v := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨a, ha, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩,
      (Finset.mem_filter.mp ha).2⟩
  let Q : Polynomial ℤ := P - Polynomial.C v
  have hQ0 : Q ≠ 0 := by
    intro he
    have : P = Polynomial.C v := sub_eq_zero.mp he
    rw [this, Polynomial.natDegree_C] at hdeg
    omega
  have hQdeg : Q.natDegree ≤ P.natDegree := (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hroots : (B.filter fun z => P.eval z = v).card ≤ Q.natDegree := by
    have hsub' : B.filter (fun z => P.eval z = v) ⊆ Q.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
      simp [Q, (Finset.mem_filter.mp hz).2]
    calc
      (B.filter fun z => P.eval z = v).card ≤ Q.roots.toFinset.card := Finset.card_le_card hsub'
      _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
  exact (hcard ▸ (Finset.card_le_card hsub).trans hroots).trans hQdeg

private theorem eval_le_of_mem_Icc (P : Polynomial ℤ) (M : ℕ) (hM : 1 ≤ M)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M) {a : ℕ} (ha : a ∈ A) :
    |((P.eval (a : ℤ) : ℤ) : ℝ)| ≤
      (∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|) * (M : ℝ) ^ P.natDegree := by
  have haM : a ≤ M := (Finset.mem_Icc.mp (hA ha)).2
  have hMR : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have haR : (a : ℝ) ≤ M := by exact_mod_cast haM
  rw [Polynomial.eval_eq_sum_range]
  push_cast
  calc
    |∑ i ∈ range (P.natDegree + 1), (P.coeff i : ℝ) * (a : ℝ) ^ i|
      ≤ ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ) * (a : ℝ) ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)| * (M : ℝ) ^ P.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (a : ℝ) ^ i)]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (Nat.cast_nonneg a) haR i).trans
          (pow_le_pow_right₀ hMR (by simpa using mem_range.mp hi))) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]

private theorem diff_pair_fibers_le (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree)
    (A : Finset ℕ) (d : ℤ) (hd : d ≠ 0) :
    ((A ×ˢ A).filter (fun p => P.eval (p.2 : ℤ) - P.eval (p.1 : ℤ) = d)).card ≤
      2 * P.natDegree * d.natAbs.divisors.card := by
  let S := (A ×ˢ A).filter (fun p => P.eval (p.2 : ℤ) - P.eval (p.1 : ℤ) = d)
  let B := (signedDivisors d).sigma fun ℓ =>
    A.filter (fun w : ℕ => (differencePolynomial P ℓ d).eval (w : ℤ) = 0)
  have hmaps : ∀ p ∈ S, (⟨(p.2 : ℤ) - (p.1 : ℤ), p.1⟩ : Σ _ : ℤ, ℕ) ∈ B := by
    intro p hp
    have hpA := (Finset.mem_filter.mp hp).1
    have hpeq := (Finset.mem_filter.mp hp).2
    have h1 := (Finset.mem_product.mp hpA).1
    have hdvd : (p.2 : ℤ) - (p.1 : ℤ) ∣ d := by
      rw [← hpeq]
      exact Polynomial.sub_dvd_eval_sub (p.2 : ℤ) (p.1 : ℤ) P
    refine Finset.mem_sigma.mpr ⟨signedDivisors_mem hd hdvd, Finset.mem_filter.mpr ⟨h1, ?_⟩⟩
    rw [differencePolynomial_eval]
    have hadd : (p.1 : ℤ) + ((p.2 : ℤ) - (p.1 : ℤ)) = (p.2 : ℤ) := by ring
    rw [hadd, hpeq, sub_self]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (⟨(p.2 : ℤ) - (p.1 : ℤ), p.1⟩ : Σ _ : ℤ, ℕ))
      (↑S : Set (ℕ × ℕ)) := by
    intro p₁ _ p₂ _ h
    have hf : (p₁.2 : ℤ) - (p₁.1 : ℤ) = (p₂.2 : ℤ) - (p₂.1 : ℤ) := congrArg Sigma.fst h
    have hs : p₁.1 = p₂.1 := eq_of_heq (Sigma.ext_iff.mp h).2
    have hp2 : p₁.2 = p₂.2 := by omega
    exact Prod.ext hs hp2
  have hle : S.card ≤ B.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hB : B.card ≤ 2 * P.natDegree * d.natAbs.divisors.card := by
    rw [Finset.card_sigma]
    have hsum : ∑ ℓ ∈ signedDivisors d,
        (A.filter (fun w : ℕ => (differencePolynomial P ℓ d).eval (w : ℤ) = 0)).card ≤
        ∑ _ℓ ∈ signedDivisors d, P.natDegree := by
      apply Finset.sum_le_sum
      intro ℓ hℓ
      have hℓ0 := signedDivisors_ne_zero hℓ
      have hQ0 := differencePolynomial_ne_zero P ℓ d hdeg hℓ0
      let Q := differencePolynomial P ℓ d
      let emb : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
      have hc : (A.filter (fun w : ℕ => Q.eval (w : ℤ) = 0)).card =
          ((A.filter (fun w : ℕ => Q.eval (w : ℤ) = 0)).map emb).card := (Finset.card_map emb).symm
      have hsub : (A.filter (fun w : ℕ => Q.eval (w : ℤ) = 0)).map emb ⊆ Q.roots.toFinset := by
        intro z hz
        rcases Finset.mem_map.mp hz with ⟨w, hw, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
        exact (Finset.mem_filter.mp hw).2
      calc
        (A.filter (fun w : ℕ => Q.eval (w : ℤ) = 0)).card
          = ((A.filter (fun w : ℕ => Q.eval (w : ℤ) = 0)).map emb).card := hc
        _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
        _ ≤ P.natDegree := differencePolynomial_natDegree_le P ℓ d
    calc
      ∑ ℓ ∈ signedDivisors d, (A.filter (fun w : ℕ => (differencePolynomial P ℓ d).eval (w : ℤ) = 0)).card
        ≤ ∑ _ℓ ∈ signedDivisors d, P.natDegree := hsum
      _ = (signedDivisors d).card * P.natDegree := by simp [sum_const]
      _ ≤ 2 * d.natAbs.divisors.card * P.natDegree :=
          Nat.mul_le_mul_right P.natDegree (signedDivisors_card d)
      _ = 2 * P.natDegree * d.natAbs.divisors.card := by ring
  exact hle.trans hB

private def pairOther (i j : Fin 4) : Fin 4 × Fin 4 :=
  let a := if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2
  let b := if i ≠ 3 ∧ j ≠ 3 then 3 else if i ≠ 2 ∧ j ≠ 2 then 2 else 1
  (a, b)

private theorem sum_fin4_split (f : Fin 4 → ℤ) {i j : Fin 4} (hij : i ≠ j) :
    (∑ k : Fin 4, f k) = f i + f j + f (pairOther i j).1 + f (pairOther i j).2 := by
  fin_cases i <;> fin_cases j
  all_goals
    try exact absurd rfl hij
  all_goals
    simp [Fin.sum_univ_four, pairOther, Fin.ext_iff]
  all_goals ring

private theorem fin4_ext_of_pair {u v : Fin 4 → ℕ} {i j : Fin 4} (hij : i ≠ j)
    (hi : u i = v i) (hj : u j = v j)
    (h1 : u (pairOther i j).1 = v (pairOther i j).1)
    (h2 : u (pairOther i j).2 = v (pairOther i j).2) : u = v := by
  funext k
  fin_cases i <;> fin_cases j
  all_goals
    try exact absurd rfl hij
  all_goals
    fin_cases k <;> simp_all [pairOther]

private theorem e2_bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q =>
        P.eval (q.1.1 : ℤ) + P.eval (q.1.2 : ℤ) = P.eval (q.2.1 : ℤ) + P.eval (q.2.2 : ℤ))).card ≤
        C * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2 := by
  let δ : ℝ := ε / 6
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Cd, hCd, hdiv⟩ := divisor_bound hδ
  let Kcoef : ℝ := 2 * (∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|) + 1
  have hKpos : 1 ≤ Kcoef := by
    dsimp [Kcoef]
    have : 0 ≤ ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let C : ℝ := 9 + 6 * Cd * Kcoef ^ δ
  refine ⟨C, by positivity, fun M hM A hA => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hMε2 : (1 : ℝ) ≤ (M : ℝ) ^ (ε / 2) := Real.one_le_rpow hM1 (by positivity)
  let E2 := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q =>
    P.eval (q.1.1 : ℤ) + P.eval (q.1.2 : ℤ) = P.eval (q.2.1 : ℤ) + P.eval (q.2.2 : ℤ))
  let E2_z := E2.filter (fun q => P.eval (q.1.1 : ℤ) - P.eval (q.2.1 : ℤ) = 0)
  let E2_nz := E2.filter (fun q => P.eval (q.1.1 : ℤ) - P.eval (q.2.1 : ℤ) ≠ 0)
  have hsplit : E2 ⊆ E2_z ∪ E2_nz := by
    intro q hq
    by_cases hz : P.eval (q.1.1 : ℤ) - P.eval (q.2.1 : ℤ) = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hz⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hz⟩)
  have hz_bd : (E2_z.card : ℝ) ≤ 9 * (A.card : ℝ) ^ 2 := by
    let Bz := (A ×ˢ A).sigma fun v =>
      (evalFiberFin P A (P.eval (v.1 : ℤ))) ×ˢ (evalFiberFin P A (P.eval (v.2 : ℤ)))
    let fz : (ℕ × ℕ) × (ℕ × ℕ) → Σ _ : ℕ × ℕ, ℕ × ℕ :=
      fun q => ⟨(q.2.1, q.2.2), (q.1.1, q.1.2)⟩
    have hmaps : ∀ q ∈ E2_z, fz q ∈ Bz := by
      intro q hq
      have hqE := (Finset.mem_filter.mp hq).1
      have hqz := (Finset.mem_filter.mp hq).2
      have hqA := (Finset.mem_filter.mp hqE).1
      have hqeq := (Finset.mem_filter.mp hqE).2
      rcases Finset.mem_product.mp hqA with ⟨h1, h2⟩
      rcases Finset.mem_product.mp h1 with ⟨ha1, ha2⟩
      rcases Finset.mem_product.mp h2 with ⟨hb1, hb2⟩
      have he1 : P.eval (q.1.1 : ℤ) = P.eval (q.2.1 : ℤ) := sub_eq_zero.mp hqz
      have he2 : P.eval (q.1.2 : ℤ) = P.eval (q.2.2 : ℤ) := by linarith
      exact Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hb1, hb2⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha1, he1⟩,
          Finset.mem_filter.mpr ⟨ha2, he2⟩⟩⟩
    have hinj : Set.InjOn fz (↑E2_z : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
      intro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ _ ⟨⟨a1', a2'⟩, ⟨b1', b2'⟩⟩ _ h
      simp only [fz, Sigma.mk.inj_iff] at h
      rcases h with ⟨h1, h2⟩
      injection h1 with hb1 hb2
      have h2' := eq_of_heq h2
      injection h2' with ha1 ha2
      subst ha1; subst ha2; subst hb1; subst hb2
      rfl
    have hle : E2_z.card ≤ Bz.card := Finset.card_le_card_of_injOn fz hmaps hinj
    have hBz : Bz.card ≤ 9 * A.card ^ 2 := by
      rw [Finset.card_sigma]
      calc
        ∑ v ∈ A ×ˢ A, ((evalFiberFin P A (P.eval (v.1 : ℤ))) ×ˢ
            (evalFiberFin P A (P.eval (v.2 : ℤ)))).card
          ≤ ∑ _v ∈ A ×ˢ A, 9 := by
            apply Finset.sum_le_sum
            intro v _
            rw [Finset.card_product]
            have c1 := evalFiberFin_card_le P A (P.eval (v.1 : ℤ)) (by omega)
            have c2 := evalFiberFin_card_le P A (P.eval (v.2 : ℤ)) (by omega)
            rw [hdeg] at c1 c2
            exact (Nat.mul_le_mul c1 c2).trans (by norm_num)
        _ = (A ×ˢ A).card * 9 := by simp [Finset.sum_const]
        _ = 9 * A.card ^ 2 := by rw [Finset.card_product]; ring
    exact_mod_cast hle.trans hBz
  have hnz_bd : (E2_nz.card : ℝ) ≤ (6 * Cd * Kcoef ^ δ) * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2 := by
    let A2nz := (A ×ˢ A).filter (fun u => P.eval (u.1 : ℤ) - P.eval (u.2 : ℤ) ≠ 0)
    let Bnz := A2nz.sigma fun u =>
      (A ×ˢ A).filter (fun p => P.eval (p.2 : ℤ) - P.eval (p.1 : ℤ) = P.eval (u.1 : ℤ) - P.eval (u.2 : ℤ))
    let fnz : (ℕ × ℕ) × (ℕ × ℕ) → Σ _ : ℕ × ℕ, ℕ × ℕ :=
      fun q => ⟨(q.1.1, q.2.1), (q.1.2, q.2.2)⟩
    have hmaps : ∀ q ∈ E2_nz, fnz q ∈ Bnz := by
      intro q hq
      have hqE := (Finset.mem_filter.mp hq).1
      have hqnz := (Finset.mem_filter.mp hq).2
      have hqA := (Finset.mem_filter.mp hqE).1
      have hqeq := (Finset.mem_filter.mp hqE).2
      rcases Finset.mem_product.mp hqA with ⟨h1, h2⟩
      rcases Finset.mem_product.mp h1 with ⟨ha1, ha2⟩
      rcases Finset.mem_product.mp h2 with ⟨hb1, hb2⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha1, hb1⟩, hqnz⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha2, hb2⟩, ?_⟩⟩
      linarith
    have hinj : Set.InjOn fnz (↑E2_nz : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
      intro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ _ ⟨⟨a1', a2'⟩, ⟨b1', b2'⟩⟩ _ h
      simp only [fnz, Sigma.mk.inj_iff] at h
      rcases h with ⟨h1, h2⟩
      injection h1 with ha1 hb1
      have h2' := eq_of_heq h2
      injection h2' with ha2 hb2
      subst ha1; subst hb1; subst ha2; subst hb2
      rfl
    have hle : E2_nz.card ≤ Bnz.card := Finset.card_le_card_of_injOn fnz hmaps hinj
    have hBnz : (Bnz.card : ℝ) ≤ (6 * Cd * Kcoef ^ δ) * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2 := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc
        ∑ u ∈ A2nz, (((A ×ˢ A).filter (fun p =>
            P.eval (p.2 : ℤ) - P.eval (p.1 : ℤ) = P.eval (u.1 : ℤ) - P.eval (u.2 : ℤ))).card : ℝ)
          ≤ ∑ _u ∈ A2nz, (6 * Cd * Kcoef ^ δ) * (M : ℝ) ^ (ε / 2) := by
            apply Finset.sum_le_sum
            intro u hu
            have huA := (Finset.mem_filter.mp hu).1
            have hunz := (Finset.mem_filter.mp hu).2
            rcases Finset.mem_product.mp huA with ⟨hu1, hu2⟩
            have hc := diff_pair_fibers_le P (by omega) A (P.eval (u.1 : ℤ) - P.eval (u.2 : ℤ)) hunz
            have hcR : (((A ×ˢ A).filter (fun p =>
                P.eval (p.2 : ℤ) - P.eval (p.1 : ℤ) = P.eval (u.1 : ℤ) - P.eval (u.2 : ℤ))).card : ℝ) ≤
                6 * ((P.eval (u.1 : ℤ) - P.eval (u.2 : ℤ)).natAbs.divisors.card : ℝ) := by
              rw [hdeg] at hc
              exact_mod_cast hc
            let d := P.eval (u.1 : ℤ) - P.eval (u.2 : ℤ)
            have hdpos : 0 < d.natAbs := Int.natAbs_pos.mpr hunz
            have hd_div := hdiv d.natAbs hdpos
            have b1 := eval_le_of_mem_Icc P M (by omega) A hA hu1
            have b2 := eval_le_of_mem_Icc P M (by omega) A hA hu2
            have hd_abs : (d.natAbs : ℝ) ≤ Kcoef * (M : ℝ) ^ 3 := by
              have hcast : (d.natAbs : ℝ) = |(d : ℝ)| := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
              rw [hcast]
              dsimp [d, Kcoef]
              rw [Int.cast_sub]
              have hM3 : (0 : ℝ) ≤ (M : ℝ) ^ 3 := by positivity
              rw [hdeg] at b1 b2 ⊢
              calc
                |((P.eval (u.1 : ℤ) : ℤ) : ℝ) - ((P.eval (u.2 : ℤ) : ℤ) : ℝ)|
                  ≤ |((P.eval (u.1 : ℤ) : ℤ) : ℝ)| + |((P.eval (u.2 : ℤ) : ℤ) : ℝ)| := abs_sub _ _
                _ ≤ (∑ i ∈ range (3 + 1), |(P.coeff i : ℝ)|) * (M : ℝ) ^ 3 +
                    (∑ i ∈ range (3 + 1), |(P.coeff i : ℝ)|) * (M : ℝ) ^ 3 := add_le_add b1 b2
                _ = 2 * (∑ i ∈ range (3 + 1), |(P.coeff i : ℝ)|) * (M : ℝ) ^ 3 := by ring
                _ ≤ (2 * (∑ i ∈ range (3 + 1), |(P.coeff i : ℝ)|) + 1) * (M : ℝ) ^ 3 := by
                    nlinarith [hM3]
            have hpow_le : (d.natAbs : ℝ) ^ δ ≤ Kcoef ^ δ * (M : ℝ) ^ (ε / 2) := by
              have h1 := Real.rpow_le_rpow (Nat.cast_nonneg d.natAbs) hd_abs hδ.le
              rw [Real.mul_rpow (by linarith) (by positivity),
                ← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_mul (by positivity)] at h1
              have hexp : ((3 : ℕ) : ℝ) * δ = ε / 2 := by norm_num [δ]; ring
              rwa [hexp] at h1
            calc
              (((A ×ˢ A).filter (fun p =>
                  P.eval (p.2 : ℤ) - P.eval (p.1 : ℤ) = P.eval (u.1 : ℤ) - P.eval (u.2 : ℤ))).card : ℝ)
                ≤ 6 * (d.natAbs.divisors.card : ℝ) := hcR
              _ ≤ 6 * (Cd * (d.natAbs : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hd_div (by norm_num)
              _ ≤ 6 * (Cd * (Kcoef ^ δ * (M : ℝ) ^ (ε / 2))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hCd.le) (by norm_num)
              _ = (6 * Cd * Kcoef ^ δ) * (M : ℝ) ^ (ε / 2) := by ring
        _ = (A2nz.card : ℝ) * ((6 * Cd * Kcoef ^ δ) * (M : ℝ) ^ (ε / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A.card : ℝ) ^ 2 * ((6 * Cd * Kcoef ^ δ) * (M : ℝ) ^ (ε / 2)) := by
            have hsub : A2nz.card ≤ (A ×ˢ A).card := Finset.card_filter_le _ _
            have hcard : (A2nz.card : ℝ) ≤ (A.card : ℝ) ^ 2 := by
              exact_mod_cast hsub.trans_eq (Finset.card_product A A |>.trans (sq A.card).symm)
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring
    exact (Nat.cast_le.mpr hle).trans hBnz
  have hE2 : (E2.card : ℝ) ≤ (E2_z.card : ℝ) + (E2_nz.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  calc
    (E2.card : ℝ) ≤ 9 * (A.card : ℝ) ^ 2 + (6 * Cd * Kcoef ^ δ) * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2 :=
      hE2.trans (add_le_add hz_bd hnz_bd)
    _ ≤ 9 * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2 + (6 * Cd * Kcoef ^ δ) * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2 := by
      have h9 : 9 * (A.card : ℝ) ^ 2 ≤ 9 * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2 := by
        nlinarith [hMε2, sq_nonneg (A.card : ℝ)]
      linarith
    _ = C * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2 := by dsimp [C]; ring

theorem child1 :
    ∀ (x1 : Polynomial ℤ), x1.natDegree = (3 : ℕ) → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, (↑x6 : ℝ) ^ (x3 / (3 : ℝ)) < (↑x8.card : ℝ) → (↑{x11 ∈ {x11 ∈ {x11 ∈ {x11 ∈ {x11 ∈ (Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8).product (Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8) | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ ∀ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)), x11.1 x12.1 ≠ x11.2 x12.2} | ∀ (x12 x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 → x13.1 ≠ x13.2 → x11.1 x12.1 + x11.1 x12.2 ≠ x11.2 x13.1 + x11.2 x13.2 ∧ x11.1 x12.1 ^ (2 : ℕ) + x11.1 x12.2 ^ (2 : ℕ) ≠ x11.2 x13.1 ^ (2 : ℕ) + x11.2 x13.2 ^ (2 : ℕ)} | (Finset.image x11.1 Finset.univ ∪ Finset.image x11.2 Finset.univ).card = (8 : ℕ) ∧ ∑ x12 : Fin (4 : ℕ), x11.1 x12 ≠ ∑ x12 : Fin (4 : ℕ), x11.2 x12} | {x12 ∈ Finset.Icc (1 : ℤ) (Int.ofNat x6) | Polynomial.eval x12 x1 = Polynomial.eval (↑(x11.1 (0 : Fin (4 : ℕ))) : ℤ) x1 + Polynomial.eval (↑(x11.1 (1 : Fin (4 : ℕ))) : ℤ) x1 + Polynomial.eval (↑(x11.1 (2 : Fin (4 : ℕ))) : ℤ) x1}.card = (0 : ℕ)} | (0 : ℕ) < {p ∈ (Finset.univ : Finset ((Fin (4 : ℕ) × Fin (4 : ℕ)) × (Fin (4 : ℕ) × Fin (4 : ℕ)))) | p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2 ∧ Polynomial.eval (↑(x11.1 p.1.1) : ℤ) x1 + Polynomial.eval (↑(x11.1 p.1.2) : ℤ) x1 = Polynomial.eval (↑(x11.2 p.2.1) : ℤ) x1 + Polynomial.eval (↑(x11.2 p.2.2) : ℤ) x1}.card}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ) := by
  intro P hdeg ε hε
  obtain ⟨C2, hC2, hE2⟩ := e2_bound P hdeg ε hε
  refine ⟨256 * C2 ^ 2, by positivity, fun M hM A hA hAcard => ?_⟩
  let R1 := {x11 ∈ {x11 ∈ {x11 ∈ {x11 ∈ {x11 ∈ (Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => A).product (Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => A) | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) P = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) P ∧ ∀ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)), x11.1 x12.1 ≠ x11.2 x12.2} | ∀ (x12 x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 → x13.1 ≠ x13.2 → x11.1 x12.1 + x11.1 x12.2 ≠ x11.2 x13.1 + x11.2 x13.2 ∧ x11.1 x12.1 ^ (2 : ℕ) + x11.1 x12.2 ^ (2 : ℕ) ≠ x11.2 x13.1 ^ (2 : ℕ) + x11.2 x13.2 ^ (2 : ℕ)} | (Finset.image x11.1 Finset.univ ∪ Finset.image x11.2 Finset.univ).card = (8 : ℕ) ∧ ∑ x12 : Fin (4 : ℕ), x11.1 x12 ≠ ∑ x12 : Fin (4 : ℕ), x11.2 x12} | {x12 ∈ Finset.Icc (1 : ℤ) (Int.ofNat M) | Polynomial.eval x12 P = Polynomial.eval (↑(x11.1 (0 : Fin (4 : ℕ))) : ℤ) P + Polynomial.eval (↑(x11.1 (1 : Fin (4 : ℕ))) : ℤ) P + Polynomial.eval (↑(x11.1 (2 : Fin (4 : ℕ))) : ℤ) P}.card = (0 : ℕ)} | (0 : ℕ) < {p ∈ (Finset.univ : Finset ((Fin (4 : ℕ) × Fin (4 : ℕ)) × (Fin (4 : ℕ) × Fin (4 : ℕ)))) | p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2 ∧ Polynomial.eval (↑(x11.1 p.1.1) : ℤ) P + Polynomial.eval (↑(x11.1 p.1.2) : ℤ) P = Polynomial.eval (↑(x11.2 p.2.1) : ℤ) P + Polynomial.eval (↑(x11.2 p.2.2) : ℤ) P}.card}
  let E2 := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q =>
    P.eval (q.1.1 : ℤ) + P.eval (q.1.2 : ℤ) = P.eval (q.2.1 : ℤ) + P.eval (q.2.2 : ℤ))
  let Pidx := (Finset.univ : Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4))).filter
    (fun p => p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2)
  let R1_p (p : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
    R1.filter (fun x11 =>
      P.eval (x11.1 p.1.1 : ℤ) + P.eval (x11.1 p.1.2 : ℤ) =
        P.eval (x11.2 p.2.1 : ℤ) + P.eval (x11.2 p.2.2 : ℤ))
  have hcover : R1 ⊆ Pidx.biUnion R1_p := by
    intro x11 hx11
    have hxpos : 0 < ({p ∈ (Finset.univ : Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4))) |
        p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2 ∧
        Polynomial.eval (↑(x11.1 p.1.1) : ℤ) P + Polynomial.eval (↑(x11.1 p.1.2) : ℤ) P =
        Polynomial.eval (↑(x11.2 p.2.1) : ℤ) P + Polynomial.eval (↑(x11.2 p.2.2) : ℤ) P}).card :=
      (Finset.mem_filter.mp hx11).2
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hxpos
    have hpcond := (Finset.mem_filter.mp hp).2
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpcond.1, hpcond.2.1⟩,
      Finset.mem_filter.mpr ⟨hx11, hpcond.2.2⟩⟩
  have hR1_p_le : ∀ p ∈ Pidx, (R1_p p).card ≤ E2.card ^ 2 := by
    intro p hp
    have hp1 : p.1.1 ≠ p.1.2 := (Finset.mem_filter.mp hp).2.1
    have hp2 : p.2.1 ≠ p.2.2 := (Finset.mem_filter.mp hp).2.2
    let r1 := pairOther p.1.1 p.1.2
    let r2 := pairOther p.2.1 p.2.2
    let f : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) :=
      fun x11 =>
        (((x11.1 p.1.1, x11.1 p.1.2), (x11.2 p.2.1, x11.2 p.2.2)),
         ((x11.1 r1.1, x11.1 r1.2), (x11.2 r2.1, x11.2 r2.2)))
    have hmaps : ∀ x11 ∈ R1_p p, f x11 ∈ E2 ×ˢ E2 := by
      intro x11 hx
      have hxR1 := (Finset.mem_filter.mp hx).1
      have hpeq := (Finset.mem_filter.mp hx).2
      have hx4 := (Finset.mem_filter.mp hxR1).1
      have hx3 := (Finset.mem_filter.mp hx4).1
      have hx2 := (Finset.mem_filter.mp hx3).1
      have hx1 := (Finset.mem_filter.mp hx2).1
      have hx0 := (Finset.mem_filter.mp hx1).1
      have hsum : ∑ x12 : Fin 4, P.eval (x11.1 x12 : ℤ) = ∑ x12 : Fin 4, P.eval (x11.2 x12 : ℤ) :=
        (Finset.mem_filter.mp hx1).2.1
      have hmem1 : ∀ k : Fin 4, x11.1 k ∈ A :=
        Fintype.mem_piFinset.mp (Finset.mem_product.mp hx0).1
      have hmem2 : ∀ k : Fin 4, x11.2 k ∈ A :=
        Fintype.mem_piFinset.mp (Finset.mem_product.mp hx0).2
      have hq1 : ((x11.1 p.1.1, x11.1 p.1.2), (x11.2 p.2.1, x11.2 p.2.2)) ∈ E2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hmem1 p.1.1, hmem1 p.1.2⟩,
           Finset.mem_product.mpr ⟨hmem2 p.2.1, hmem2 p.2.2⟩⟩, hpeq⟩
      have hsum1 := sum_fin4_split (fun k => P.eval (x11.1 k : ℤ)) hp1
      have hsum2 := sum_fin4_split (fun k => P.eval (x11.2 k : ℤ)) hp2
      have hpeq2 : P.eval (x11.1 r1.1 : ℤ) + P.eval (x11.1 r1.2 : ℤ) =
          P.eval (x11.2 r2.1 : ℤ) + P.eval (x11.2 r2.2 : ℤ) := by
        dsimp [r1, r2]
        linarith
      have hq2 : ((x11.1 r1.1, x11.1 r1.2), (x11.2 r2.1, x11.2 r2.2)) ∈ E2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hmem1 r1.1, hmem1 r1.2⟩,
           Finset.mem_product.mpr ⟨hmem2 r2.1, hmem2 r2.2⟩⟩, hpeq2⟩
      exact Finset.mem_product.mpr ⟨hq1, hq2⟩
    have hinj : Set.InjOn f (↑(R1_p p) : Set ((Fin 4 → ℕ) × (Fin 4 → ℕ))) := by
      intro x _ y _ hxy
      have ha : x.1 = y.1 := fin4_ext_of_pair hp1
        (congrArg (fun z => z.1.1.1) hxy)
        (congrArg (fun z => z.1.1.2) hxy)
        (congrArg (fun z => z.2.1.1) hxy)
        (congrArg (fun z => z.2.1.2) hxy)
      have hb : x.2 = y.2 := fin4_ext_of_pair hp2
        (congrArg (fun z => z.1.2.1) hxy)
        (congrArg (fun z => z.1.2.2) hxy)
        (congrArg (fun z => z.2.2.1) hxy)
        (congrArg (fun z => z.2.2.2) hxy)
      exact Prod.ext ha hb
    exact (Finset.card_le_card_of_injOn f hmaps hinj).trans_eq
      ((Finset.card_product E2 E2).trans (sq E2.card).symm)
  have hPidx : Pidx.card ≤ 256 := by
    calc
      Pidx.card ≤ (Finset.univ : Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4))).card :=
        Finset.card_filter_le _ _
      _ = 256 := by simp [Finset.card_univ, Fintype.card_prod]
  have hR1_nat : R1.card ≤ 256 * E2.card ^ 2 := by
    calc
      R1.card ≤ (Pidx.biUnion R1_p).card := Finset.card_le_card hcover
      _ ≤ ∑ p ∈ Pidx, (R1_p p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Pidx, E2.card ^ 2 := Finset.sum_le_sum hR1_p_le
      _ = Pidx.card * E2.card ^ 2 := by simp [Finset.sum_const]
      _ ≤ 256 * E2.card ^ 2 := Nat.mul_le_mul_right _ hPidx
  have hR1_real : (R1.card : ℝ) ≤ 256 * C2 ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
    have hE2_bd := hE2 M hM A hA
    have hE2_sq : (E2.card : ℝ) ^ 2 ≤ (C2 * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hE2_bd 2
    have hcast : (R1.card : ℝ) ≤ 256 * (E2.card : ℝ) ^ 2 := by exact_mod_cast hR1_nat
    have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hMpow : ((M : ℝ) ^ (ε / 2)) ^ 2 = (M : ℝ) ^ ε := by
      rw [← Real.rpow_natCast ((M : ℝ) ^ (ε / 2)) 2, ← Real.rpow_mul hMnn]
      congr 1
      ring
    calc
      (R1.card : ℝ) ≤ 256 * (E2.card : ℝ) ^ 2 := hcast
      _ ≤ 256 * (C2 * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hE2_sq (by norm_num)
      _ = 256 * C2 ^ 2 * ((M : ℝ) ^ (ε / 2)) ^ 2 * (A.card : ℝ) ^ 4 := by ring
      _ = 256 * C2 ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by rw [hMpow]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hA1 : (1 : ℝ) ≤ (A.card : ℝ) :=
    (Real.one_le_rpow hM1 (by positivity)).trans hAcard.le
  have hA45 : (A.card : ℝ) ^ 4 ≤ (A.card : ℝ) ^ 5 := by
    calc
      (A.card : ℝ) ^ 4 = (A.card : ℝ) ^ 4 * 1 := (mul_one _).symm
      _ ≤ (A.card : ℝ) ^ 4 * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_left hA1 (by positivity)
      _ = (A.card : ℝ) ^ 5 := by ring
  exact hR1_real.trans (mul_le_mul_of_nonneg_left hA45 (by positivity))

end Conjectures.Cuts.Cut5b31165dChild1
