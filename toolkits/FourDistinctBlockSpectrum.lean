import Mathlib

namespace FourDistinctBlockSpectrum

/-- Power sum of order `k` over a finite index set `J`. -/
def powerSum {ι : Type*} (J : Finset ι) (f : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ J, (f j) ^ k

/-- Ordered 1-block sum. -/
def distinct1Sum {ι : Type*} (J : Finset ι) (f : ι → ℝ) : ℝ :=
  ∑ j₁ ∈ J, f j₁

/-- Ordered 2-distinct-block product sum. -/
def distinct2Sum {ι : Type*} [DecidableEq ι] (J : Finset ι) (f : ι → ℝ) : ℝ :=
  ∑ j₁ ∈ J, ∑ j₂ ∈ J.erase j₁, f j₁ * f j₂

/-- Ordered 3-distinct-block product sum. -/
def distinct3Sum {ι : Type*} [DecidableEq ι] (J : Finset ι) (f : ι → ℝ) : ℝ :=
  ∑ j₁ ∈ J, ∑ j₂ ∈ J.erase j₁, ∑ j₃ ∈ (J.erase j₁).erase j₂, f j₁ * f j₂ * f j₃

/-- Ordered 4-distinct-block product sum. -/
def distinct4Sum {ι : Type*} [DecidableEq ι] (J : Finset ι) (f : ι → ℝ) : ℝ :=
  ∑ j₁ ∈ J, ∑ j₂ ∈ J.erase j₁, ∑ j₃ ∈ (J.erase j₁).erase j₂,
    ∑ j₄ ∈ ((J.erase j₁).erase j₂).erase j₃, f j₁ * f j₂ * f j₃ * f j₄

lemma distinct1Sum_eq_powerSum {ι : Type*} (J : Finset ι) (f : ι → ℝ) :
    distinct1Sum J f = powerSum J f 1 := by
  simp [distinct1Sum, powerSum]

lemma distinct2Sum_insert {ι : Type*} [DecidableEq ι] {a : ι} {J : Finset ι} (ha : a ∉ J)
    (f : ι → ℝ) :
    distinct2Sum (insert a J) f = distinct2Sum J f + 2 * f a * distinct1Sum J f := by
  have h1 : ∀ j₁ ∈ J, (insert a J).erase j₁ = insert a (J.erase j₁) := by
    intro j₁ hj₁
    exact Finset.erase_insert_of_ne (fun h => ha (h ▸ hj₁))
  have h2 : ∀ j₁ ∈ J, ∑ j₂ ∈ (insert a J).erase j₁, f j₁ * f j₂ =
      f j₁ * f a + ∑ j₂ ∈ J.erase j₁, f j₁ * f j₂ := by
    intro j₁ hj₁
    rw [h1 j₁ hj₁, Finset.sum_insert (fun h => ha (Finset.mem_of_mem_erase h))]
  calc
    distinct2Sum (insert a J) f
      = (∑ j₂ ∈ (insert a J).erase a, f a * f j₂) +
          ∑ j₁ ∈ J, ∑ j₂ ∈ (insert a J).erase j₁, f j₁ * f j₂ := by
          simp [distinct2Sum, Finset.sum_insert ha]
    _ = (∑ j₂ ∈ J, f a * f j₂) +
          ∑ j₁ ∈ J, (f j₁ * f a + ∑ j₂ ∈ J.erase j₁, f j₁ * f j₂) := by
          rw [Finset.erase_insert ha]
          congr 1
          exact Finset.sum_congr rfl h2
    _ = distinct2Sum J f + 2 * f a * distinct1Sum J f := by
          simp only [distinct2Sum, distinct1Sum, Finset.sum_add_distrib]
          have h_comm : ∑ j₁ ∈ J, f j₁ * f a = ∑ j₁ ∈ J, f a * f j₁ :=
            Finset.sum_congr rfl fun j₁ _ => mul_comm _ _
          rw [h_comm, ← Finset.mul_sum]
          ring

lemma distinct3Sum_insert {ι : Type*} [DecidableEq ι] {a : ι} {J : Finset ι} (ha : a ∉ J)
    (f : ι → ℝ) :
    distinct3Sum (insert a J) f = distinct3Sum J f + 3 * f a * distinct2Sum J f := by
  have h_erase : ∀ j₁ ∈ J, (insert a J).erase j₁ = insert a (J.erase j₁) := by
    intro j₁ hj₁
    exact Finset.erase_insert_of_ne (fun h => ha (h ▸ hj₁))
  have h_inner : ∀ j₁ ∈ J,
      ∑ j₂ ∈ (insert a J).erase j₁, ∑ j₃ ∈ ((insert a J).erase j₁).erase j₂,
        f j₁ * f j₂ * f j₃ =
      (∑ j₂ ∈ J.erase j₁, f j₁ * f j₂ * f a) +
      (∑ j₂ ∈ J.erase j₁, ∑ j₃ ∈ (J.erase j₁).erase j₂, f j₁ * f j₂ * f j₃) +
      (∑ j₃ ∈ J.erase j₁, f j₁ * f a * f j₃) := by
    intro j₁ hj₁
    have ha1 : a ∉ J.erase j₁ := fun h => ha (Finset.mem_of_mem_erase h)
    rw [h_erase j₁ hj₁, Finset.sum_insert ha1, Finset.erase_insert ha1]
    have h_inner2 : ∀ j₂ ∈ J.erase j₁,
        (insert a (J.erase j₁)).erase j₂ = insert a ((J.erase j₁).erase j₂) := by
      intro j₂ hj₂
      exact Finset.erase_insert_of_ne (fun h => ha1 (h ▸ hj₂))
    have h_sum2 : ∀ j₂ ∈ J.erase j₁,
        ∑ j₃ ∈ (insert a (J.erase j₁)).erase j₂, f j₁ * f j₂ * f j₃ =
        f j₁ * f j₂ * f a + ∑ j₃ ∈ (J.erase j₁).erase j₂, f j₁ * f j₂ * f j₃ := by
      intro j₂ hj₂
      rw [h_inner2 j₂ hj₂,
        Finset.sum_insert (fun h => ha1 (Finset.mem_of_mem_erase h))]
    rw [Finset.sum_congr rfl h_sum2, Finset.sum_add_distrib]
    ring
  calc
    distinct3Sum (insert a J) f
      = (∑ j₂ ∈ (insert a J).erase a, ∑ j₃ ∈ ((insert a J).erase a).erase j₂,
          f a * f j₂ * f j₃) +
        ∑ j₁ ∈ J, ∑ j₂ ∈ (insert a J).erase j₁, ∑ j₃ ∈ ((insert a J).erase j₁).erase j₂,
          f j₁ * f j₂ * f j₃ := by
          simp [distinct3Sum, Finset.sum_insert ha]
    _ = (∑ j₂ ∈ J, ∑ j₃ ∈ J.erase j₂, f a * f j₂ * f j₃) +
        ∑ j₁ ∈ J, ((∑ j₂ ∈ J.erase j₁, f j₁ * f j₂ * f a) +
          (∑ j₂ ∈ J.erase j₁, ∑ j₃ ∈ (J.erase j₁).erase j₂, f j₁ * f j₂ * f j₃) +
          (∑ j₃ ∈ J.erase j₁, f j₁ * f a * f j₃)) := by
          rw [Finset.erase_insert ha]
          congr 1
          exact Finset.sum_congr rfl h_inner
    _ = distinct3Sum J f + 3 * f a * distinct2Sum J f := by
          simp only [distinct3Sum, distinct2Sum, Finset.sum_add_distrib]
          have h_assoc1 :
              ∑ j₂ ∈ J, ∑ j₃ ∈ J.erase j₂, f a * f j₂ * f j₃ =
              f a * ∑ j₁ ∈ J, ∑ j₂ ∈ J.erase j₁, f j₁ * f j₂ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ => ?_
            ring
          have h_assoc2 :
              ∑ j₁ ∈ J, ∑ j₂ ∈ J.erase j₁, f j₁ * f j₂ * f a =
              f a * ∑ j₁ ∈ J, ∑ j₂ ∈ J.erase j₁, f j₁ * f j₂ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ => ?_
            ring
          have h_assoc3 :
              ∑ j₁ ∈ J, ∑ j₃ ∈ J.erase j₁, f j₁ * f a * f j₃ =
              f a * ∑ j₁ ∈ J, ∑ j₂ ∈ J.erase j₁, f j₁ * f j₂ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ => ?_
            ring
          rw [h_assoc1, h_assoc2, h_assoc3]
          ring

lemma distinct4Sum_insert {ι : Type*} [DecidableEq ι] {a : ι} {J : Finset ι} (ha : a ∉ J)
    (f : ι → ℝ) :
    distinct4Sum (insert a J) f = distinct4Sum J f + 4 * f a * distinct3Sum J f := by
  have h_erase : ∀ j₁ ∈ J, (insert a J).erase j₁ = insert a (J.erase j₁) := by
    intro j₁ hj₁
    exact Finset.erase_insert_of_ne (fun h => ha (h ▸ hj₁))
  have h_step3 : ∀ (S : Finset ι) (c : ℝ), a ∉ S →
      (∑ j₂ ∈ insert a S, ∑ j₃ ∈ (insert a S).erase j₂,
        ∑ j₄ ∈ ((insert a S).erase j₂).erase j₃, c * f j₂ * f j₃ * f j₄) =
      c * distinct3Sum S f + 3 * c * f a * distinct2Sum S f := by
    intro S c haS
    have h_factor :
        (∑ j₂ ∈ insert a S, ∑ j₃ ∈ (insert a S).erase j₂,
          ∑ j₄ ∈ ((insert a S).erase j₂).erase j₃, c * f j₂ * f j₃ * f j₄) =
        c * distinct3Sum (insert a S) f := by
      rw [distinct3Sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₃ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₄ _ => ?_
      ring
    rw [h_factor, distinct3Sum_insert haS]
    ring
  calc
    distinct4Sum (insert a J) f
      = (∑ j₂ ∈ (insert a J).erase a, ∑ j₃ ∈ ((insert a J).erase a).erase j₂,
          ∑ j₄ ∈ (((insert a J).erase a).erase j₂).erase j₃, f a * f j₂ * f j₃ * f j₄) +
        ∑ j₁ ∈ J, ∑ j₂ ∈ (insert a J).erase j₁,
          ∑ j₃ ∈ ((insert a J).erase j₁).erase j₂,
          ∑ j₄ ∈ (((insert a J).erase j₁).erase j₂).erase j₃, f j₁ * f j₂ * f j₃ * f j₄ := by
          simp [distinct4Sum, Finset.sum_insert ha]
    _ = (∑ j₂ ∈ J, ∑ j₃ ∈ J.erase j₂, ∑ j₄ ∈ (J.erase j₂).erase j₃,
          f a * f j₂ * f j₃ * f j₄) +
        ∑ j₁ ∈ J, (f j₁ * distinct3Sum (J.erase j₁) f +
          3 * f j₁ * f a * distinct2Sum (J.erase j₁) f) := by
          rw [Finset.erase_insert ha]
          congr 1
          refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
          have ha1 : a ∉ J.erase j₁ := fun h => ha (Finset.mem_of_mem_erase h)
          rw [h_erase j₁ hj₁]
          exact h_step3 (J.erase j₁) (f j₁) ha1
    _ = distinct4Sum J f + 4 * f a * distinct3Sum J f := by
          have h_head :
              (∑ j₂ ∈ J, ∑ j₃ ∈ J.erase j₂, ∑ j₄ ∈ (J.erase j₂).erase j₃,
                f a * f j₂ * f j₃ * f j₄) =
              f a * distinct3Sum J f := by
            rw [distinct3Sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₃ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₄ _ => ?_
            ring
          have h_tail1 :
              ∑ j₁ ∈ J, f j₁ * distinct3Sum (J.erase j₁) f = distinct4Sum J f := by
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [distinct3Sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₃ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₄ _ => ?_
            ring
          have h_tail2 :
              ∑ j₁ ∈ J, 3 * f j₁ * f a * distinct2Sum (J.erase j₁) f =
              3 * f a * distinct3Sum J f := by
            have h_eq : ∀ j₁ ∈ J,
                3 * f j₁ * f a * distinct2Sum (J.erase j₁) f =
                3 * f a * (f j₁ * distinct2Sum (J.erase j₁) f) := fun j₁ _ => by ring
            rw [Finset.sum_congr rfl h_eq, ← Finset.mul_sum]
            congr 1
            rw [distinct3Sum]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [distinct2Sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₃ _ => ?_
            ring
          rw [h_head, Finset.sum_add_distrib, h_tail1, h_tail2]
          ring

/-- Newton identity for ordered 2-distinct-block products. -/
theorem distinct2Sum_eq_newton {ι : Type*} [DecidableEq ι] (J : Finset ι) (f : ι → ℝ) :
    distinct2Sum J f = (powerSum J f 1) ^ 2 - powerSum J f 2 := by
  induction J using Finset.induction_on with
  | empty => simp [distinct2Sum, powerSum]
  | insert a J ha ih =>
    rw [distinct2Sum_insert ha, ih, distinct1Sum_eq_powerSum]
    simp only [powerSum, Finset.sum_insert ha]
    ring

/-- Newton identity for ordered 3-distinct-block products. -/
theorem distinct3Sum_eq_newton {ι : Type*} [DecidableEq ι] (J : Finset ι) (f : ι → ℝ) :
    distinct3Sum J f =
      (powerSum J f 1) ^ 3 - 3 * powerSum J f 1 * powerSum J f 2 + 2 * powerSum J f 3 := by
  induction J using Finset.induction_on with
  | empty => simp [distinct3Sum, powerSum]
  | insert a J ha ih =>
    rw [distinct3Sum_insert ha, ih, distinct2Sum_eq_newton]
    simp only [powerSum, Finset.sum_insert ha]
    ring

/-- Newton identity for ordered 4-distinct-block products `24 * e_4(f)`. -/
theorem distinct4Sum_eq_newton {ι : Type*} [DecidableEq ι] (J : Finset ι) (f : ι → ℝ) :
    distinct4Sum J f =
      (powerSum J f 1) ^ 4 - 6 * (powerSum J f 1) ^ 2 * powerSum J f 2 +
      3 * (powerSum J f 2) ^ 2 + 8 * powerSum J f 1 * powerSum J f 3 -
      6 * powerSum J f 4 := by
  induction J using Finset.induction_on with
  | empty => simp [distinct4Sum, powerSum]
  | insert a J ha ih =>
    rw [distinct4Sum_insert ha, ih, distinct3Sum_eq_newton]
    simp only [powerSum, Finset.sum_insert ha]
    ring

/-- Triangle inequality upper bound for the 4-distinct-block product sum. -/
theorem abs_distinct4Sum_le_sum_abs_pow_four {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (f : ι → ℝ) :
    |distinct4Sum J f| ≤ (∑ j ∈ J, |f j|) ^ 4 := by
  have h1 : ∀ j₁ ∈ J, ∀ j₂ ∈ J.erase j₁, ∀ j₃ ∈ (J.erase j₁).erase j₂,
      |∑ j₄ ∈ ((J.erase j₁).erase j₂).erase j₃, f j₁ * f j₂ * f j₃ * f j₄| ≤
      |f j₁| * |f j₂| * |f j₃| * ∑ j₄ ∈ J, |f j₄| := by
    intro j₁ _ j₂ _ j₃ _
    calc
      |∑ j₄ ∈ ((J.erase j₁).erase j₂).erase j₃, f j₁ * f j₂ * f j₃ * f j₄|
        ≤ ∑ j₄ ∈ ((J.erase j₁).erase j₂).erase j₃, |f j₁ * f j₂ * f j₃ * f j₄| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = |f j₁| * |f j₂| * |f j₃| *
          ∑ j₄ ∈ ((J.erase j₁).erase j₂).erase j₃, |f j₄| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₄ _ => ?_
          simp [abs_mul]
      _ ≤ |f j₁| * |f j₂| * |f j₃| * ∑ j₄ ∈ J, |f j₄| := by
          gcongr
          exact fun x hx => Finset.mem_of_mem_erase
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
  have h2 : ∀ j₁ ∈ J, ∀ j₂ ∈ J.erase j₁,
      |∑ j₃ ∈ (J.erase j₁).erase j₂, ∑ j₄ ∈ ((J.erase j₁).erase j₂).erase j₃,
        f j₁ * f j₂ * f j₃ * f j₄| ≤
      |f j₁| * |f j₂| * (∑ j ∈ J, |f j|) ^ 2 := by
    intro j₁ hj₁ j₂ hj₂
    calc
      |∑ j₃ ∈ (J.erase j₁).erase j₂, ∑ j₄ ∈ ((J.erase j₁).erase j₂).erase j₃,
          f j₁ * f j₂ * f j₃ * f j₄|
        ≤ ∑ j₃ ∈ (J.erase j₁).erase j₂,
            |∑ j₄ ∈ ((J.erase j₁).erase j₂).erase j₃, f j₁ * f j₂ * f j₃ * f j₄| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j₃ ∈ (J.erase j₁).erase j₂, |f j₁| * |f j₂| * |f j₃| * ∑ j₄ ∈ J, |f j₄| := by
          refine Finset.sum_le_sum fun j₃ hj₃ => h1 j₁ hj₁ j₂ hj₂ j₃ hj₃
      _ = |f j₁| * |f j₂| * (∑ j₄ ∈ J, |f j₄|) * ∑ j₃ ∈ (J.erase j₁).erase j₂, |f j₃| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₃ _ => ?_
          ring
      _ ≤ |f j₁| * |f j₂| * (∑ j₄ ∈ J, |f j₄|) * ∑ j₃ ∈ J, |f j₃| := by
          gcongr
          exact fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      _ = |f j₁| * |f j₂| * (∑ j ∈ J, |f j|) ^ 2 := by ring
  have h3 : ∀ j₁ ∈ J,
      |∑ j₂ ∈ J.erase j₁, ∑ j₃ ∈ (J.erase j₁).erase j₂,
        ∑ j₄ ∈ ((J.erase j₁).erase j₂).erase j₃, f j₁ * f j₂ * f j₃ * f j₄| ≤
      |f j₁| * (∑ j ∈ J, |f j|) ^ 3 := by
    intro j₁ hj₁
    calc
      |∑ j₂ ∈ J.erase j₁, ∑ j₃ ∈ (J.erase j₁).erase j₂,
          ∑ j₄ ∈ ((J.erase j₁).erase j₂).erase j₃, f j₁ * f j₂ * f j₃ * f j₄|
        ≤ ∑ j₂ ∈ J.erase j₁,
            |∑ j₃ ∈ (J.erase j₁).erase j₂, ∑ j₄ ∈ ((J.erase j₁).erase j₂).erase j₃,
              f j₁ * f j₂ * f j₃ * f j₄| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j₂ ∈ J.erase j₁, |f j₁| * |f j₂| * (∑ j ∈ J, |f j|) ^ 2 := by
          refine Finset.sum_le_sum fun j₂ hj₂ => h2 j₁ hj₁ j₂ hj₂
      _ = |f j₁| * (∑ j ∈ J, |f j|) ^ 2 * ∑ j₂ ∈ J.erase j₁, |f j₂| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₂ _ => ?_
          ring
      _ ≤ |f j₁| * (∑ j ∈ J, |f j|) ^ 2 * ∑ j₂ ∈ J, |f j₂| := by
          gcongr
          exact Finset.erase_subset j₁ J
      _ = |f j₁| * (∑ j ∈ J, |f j|) ^ 3 := by ring
  calc
    |distinct4Sum J f|
      ≤ ∑ j₁ ∈ J, |∑ j₂ ∈ J.erase j₁, ∑ j₃ ∈ (J.erase j₁).erase j₂,
          ∑ j₄ ∈ ((J.erase j₁).erase j₂).erase j₃, f j₁ * f j₂ * f j₃ * f j₄| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j₁ ∈ J, |f j₁| * (∑ j ∈ J, |f j|) ^ 3 := by
        refine Finset.sum_le_sum fun j₁ hj₁ => h3 j₁ hj₁
    _ = (∑ j ∈ J, |f j|) ^ 4 := by
        rw [← Finset.sum_mul]
        ring

/-- Elementary four-term AM-GM inequality on reals. -/
lemma four_term_am_gm {a b c d : ℝ} :
    4 * (a * b * c * d) ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  have h1 : 2 * (a ^ 2 * b ^ 2) ≤ a ^ 4 + b ^ 4 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have h2 : 2 * (c ^ 2 * d ^ 2) ≤ c ^ 4 + d ^ 4 := by nlinarith [sq_nonneg (c ^ 2 - d ^ 2)]
  have h3 : 2 * (a * b * (c * d)) ≤ a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2 := by
    nlinarith [sq_nonneg (a * b - c * d)]
  linarith

lemma pow_four_nonneg_real (x : ℝ) : 0 ≤ x ^ 4 := by
  have hx : x ^ 4 = (x ^ 2) ^ 2 := by ring
  rw [hx]
  exact sq_nonneg _

lemma sum_pow_four_eq_zero_imp {κ : Type*} (Ξ : Finset κ) (g : κ → ℝ)
    (hg : ∑ ξ ∈ Ξ, (g ξ) ^ 4 = 0) : ∀ ξ ∈ Ξ, g ξ = 0 := by
  intro ξ hξ
  have h0 : (g ξ) ^ 4 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => pow_four_nonneg_real (g y))).mp hg ξ hξ
  have h2 : (g ξ) ^ 2 = 0 := by nlinarith [sq_nonneg ((g ξ) ^ 2)]
  exact sq_eq_zero_iff.mp h2

/-- Four-tuple Hölder bound on finite frequency sets. -/
lemma sum_four_prod_le_l4 {ι κ : Type*} (Ξ : Finset κ) (V : ι → κ → ℝ)
    (j₁ j₂ j₃ j₄ : ι) :
    ∑ ξ ∈ Ξ, V j₁ ξ * V j₂ ξ * V j₃ ξ * V j₄ ξ ≤
      (∑ ξ ∈ Ξ, (V j₁ ξ) ^ 4) ^ ((1 : ℝ) / 4) *
      (∑ ξ ∈ Ξ, (V j₂ ξ) ^ 4) ^ ((1 : ℝ) / 4) *
      (∑ ξ ∈ Ξ, (V j₃ ξ) ^ 4) ^ ((1 : ℝ) / 4) *
      (∑ ξ ∈ Ξ, (V j₄ ξ) ^ 4) ^ ((1 : ℝ) / 4) := by
  let S : ι → ℝ := fun j => ∑ ξ ∈ Ξ, (V j ξ) ^ 4
  let W : ι → ℝ := fun j => (S j) ^ ((1 : ℝ) / 4)
  have hS_nonneg : ∀ j, 0 ≤ S j := fun j => Finset.sum_nonneg fun ξ _ => pow_four_nonneg_real _
  have hW4 : ∀ j, (W j) ^ 4 = S j := by
    intro j
    have hpow : (W j) ^ 4 = (S j) ^ (((1 : ℝ) / 4) * 4) := by
      rw [← Real.rpow_natCast (W j) 4, ← Real.rpow_mul (hS_nonneg j)]
      norm_num
    rw [hpow]
    norm_num
  by_cases h1 : S j₁ = 0
  · have hz : ∀ ξ ∈ Ξ, V j₁ ξ = 0 := sum_pow_four_eq_zero_imp Ξ (V j₁) h1
    have hL : ∑ ξ ∈ Ξ, V j₁ ξ * V j₂ ξ * V j₃ ξ * V j₄ ξ = 0 :=
      Finset.sum_eq_zero fun ξ hξ => by simp [hz ξ hξ]
    rw [hL]
    positivity
  · by_cases h2 : S j₂ = 0
    · have hz : ∀ ξ ∈ Ξ, V j₂ ξ = 0 := sum_pow_four_eq_zero_imp Ξ (V j₂) h2
      have hL : ∑ ξ ∈ Ξ, V j₁ ξ * V j₂ ξ * V j₃ ξ * V j₄ ξ = 0 :=
        Finset.sum_eq_zero fun ξ hξ => by simp [hz ξ hξ]
      rw [hL]
      positivity
    · by_cases h3 : S j₃ = 0
      · have hz : ∀ ξ ∈ Ξ, V j₃ ξ = 0 := sum_pow_four_eq_zero_imp Ξ (V j₃) h3
        have hL : ∑ ξ ∈ Ξ, V j₁ ξ * V j₂ ξ * V j₃ ξ * V j₄ ξ = 0 :=
          Finset.sum_eq_zero fun ξ hξ => by simp [hz ξ hξ]
        rw [hL]
        positivity
      · by_cases h4 : S j₄ = 0
        · have hz : ∀ ξ ∈ Ξ, V j₄ ξ = 0 := sum_pow_four_eq_zero_imp Ξ (V j₄) h4
          have hL : ∑ ξ ∈ Ξ, V j₁ ξ * V j₂ ξ * V j₃ ξ * V j₄ ξ = 0 :=
            Finset.sum_eq_zero fun ξ hξ => by simp [hz ξ hξ]
          rw [hL]
          positivity
        · have hW1_pos : 0 < W j₁ := Real.rpow_pos_of_pos (lt_of_le_of_ne (hS_nonneg j₁) (Ne.symm h1)) _
          have hW2_pos : 0 < W j₂ := Real.rpow_pos_of_pos (lt_of_le_of_ne (hS_nonneg j₂) (Ne.symm h2)) _
          have hW3_pos : 0 < W j₃ := Real.rpow_pos_of_pos (lt_of_le_of_ne (hS_nonneg j₃) (Ne.symm h3)) _
          have hW4_pos : 0 < W j₄ := Real.rpow_pos_of_pos (lt_of_le_of_ne (hS_nonneg j₄) (Ne.symm h4)) _
          have h_term : ∀ ξ ∈ Ξ,
              4 * ((V j₁ ξ / W j₁) * (V j₂ ξ / W j₂) * (V j₃ ξ / W j₃) * (V j₄ ξ / W j₄)) ≤
              (V j₁ ξ / W j₁) ^ 4 + (V j₂ ξ / W j₂) ^ 4 +
                (V j₃ ξ / W j₃) ^ 4 + (V j₄ ξ / W j₄) ^ 4 :=
            fun ξ _ => four_term_am_gm
          have h_sum_amgm := Finset.sum_le_sum h_term
          have h_unit : ∀ j, S j ≠ 0 → ∑ ξ ∈ Ξ, (V j ξ / W j) ^ 4 = 1 := by
            intro j hj
            calc
              ∑ ξ ∈ Ξ, (V j ξ / W j) ^ 4
                = ∑ ξ ∈ Ξ, (V j ξ) ^ 4 / (W j) ^ 4 := by
                  refine Finset.sum_congr rfl fun ξ _ => by ring
              _ = S j / (W j) ^ 4 := by rw [← Finset.sum_div]
              _ = 1 := by rw [hW4 j, div_self hj]
          have h_le_one :
              ∑ ξ ∈ Ξ, (V j₁ ξ / W j₁) * (V j₂ ξ / W j₂) * (V j₃ ξ / W j₃) * (V j₄ ξ / W j₄) ≤ 1 := by
            rw [← Finset.mul_sum] at h_sum_amgm
            simp only [Finset.sum_add_distrib] at h_sum_amgm
            rw [h_unit j₁ h1, h_unit j₂ h2, h_unit j₃ h3, h_unit j₄ h4] at h_sum_amgm
            linarith
          have h_prod_pos : 0 < W j₁ * W j₂ * W j₃ * W j₄ :=
            mul_pos (mul_pos (mul_pos hW1_pos hW2_pos) hW3_pos) hW4_pos
          have h_scaled := mul_le_mul_of_nonneg_right h_le_one (le_of_lt h_prod_pos)
          rw [Finset.sum_mul] at h_scaled
          have h_eq : ∀ ξ ∈ Ξ,
              (V j₁ ξ / W j₁) * (V j₂ ξ / W j₂) * (V j₃ ξ / W j₃) * (V j₄ ξ / W j₄) *
                (W j₁ * W j₂ * W j₃ * W j₄) =
              V j₁ ξ * V j₂ ξ * V j₃ ξ * V j₄ ξ := by
            intro ξ _
            field_simp [ne_of_gt hW1_pos, ne_of_gt hW2_pos, ne_of_gt hW3_pos, ne_of_gt hW4_pos]
          rw [Finset.sum_congr rfl h_eq, one_mul] at h_scaled
          exact h_scaled

/-- Elementary `ℓ⁴` Minkowski inequality for block spectra:
    `∑_ξ (∑_j V(j, ξ))^4 ≤ (∑_j (∑_ξ V(j, ξ)^4)^(1/4))^4`. -/
theorem sum_l4_norm_le {ι κ : Type*} (J : Finset ι) (Ξ : Finset κ) (V : ι → κ → ℝ) :
    ∑ ξ ∈ Ξ, (∑ j ∈ J, V j ξ) ^ 4 ≤
      (∑ j ∈ J, (∑ ξ ∈ Ξ, (V j ξ) ^ 4) ^ ((1 : ℝ) / 4)) ^ 4 := by
  let W : ι → ℝ := fun j => (∑ ξ ∈ Ξ, (V j ξ) ^ 4) ^ ((1 : ℝ) / 4)
  have h_expand : ∀ ξ : κ, (∑ j ∈ J, V j ξ) ^ 4 =
      ∑ j₁ ∈ J, ∑ j₂ ∈ J, ∑ j₃ ∈ J, ∑ j₄ ∈ J, V j₁ ξ * V j₂ ξ * V j₃ ξ * V j₄ ξ := by
    intro ξ
    have h2 : (∑ j ∈ J, V j ξ) ^ 2 = ∑ j₁ ∈ J, ∑ j₂ ∈ J, V j₁ ξ * V j₂ ξ := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]
    calc
      (∑ j ∈ J, V j ξ) ^ 4 = (∑ j ∈ J, V j ξ) ^ 2 * (∑ j ∈ J, V j ξ) ^ 2 := by ring
      _ = (∑ j₁ ∈ J, ∑ j₂ ∈ J, V j₁ ξ * V j₂ ξ) *
            (∑ j₃ ∈ J, ∑ j₄ ∈ J, V j₃ ξ * V j₄ ξ) := by rw [h2]
      _ = ∑ j₁ ∈ J, ∑ j₂ ∈ J, ∑ j₃ ∈ J, ∑ j₄ ∈ J, V j₁ ξ * V j₂ ξ * V j₃ ξ * V j₄ ξ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₃ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₄ _ => ?_
            ring
  have hW_expand : (∑ j ∈ J, W j) ^ 4 =
      ∑ j₁ ∈ J, ∑ j₂ ∈ J, ∑ j₃ ∈ J, ∑ j₄ ∈ J, W j₁ * W j₂ * W j₃ * W j₄ := by
    have h2 : (∑ j ∈ J, W j) ^ 2 = ∑ j₁ ∈ J, ∑ j₂ ∈ J, W j₁ * W j₂ := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]
    calc
      (∑ j ∈ J, W j) ^ 4 = (∑ j ∈ J, W j) ^ 2 * (∑ j ∈ J, W j) ^ 2 := by ring
      _ = (∑ j₁ ∈ J, ∑ j₂ ∈ J, W j₁ * W j₂) * (∑ j₃ ∈ J, ∑ j₄ ∈ J, W j₃ * W j₄) := by rw [h2]
      _ = ∑ j₁ ∈ J, ∑ j₂ ∈ J, ∑ j₃ ∈ J, ∑ j₄ ∈ J, W j₁ * W j₂ * W j₃ * W j₄ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₃ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₄ _ => ?_
            ring
  rw [Finset.sum_congr rfl (fun ξ _ => h_expand ξ), hW_expand]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j₃ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j₄ _ => ?_
  exact sum_four_prod_le_l4 Ξ V j₁ j₂ j₃ j₄

end FourDistinctBlockSpectrum
