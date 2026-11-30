import Mathlib

namespace ParametricBlockChordSplit

/-- Local ordered cubic chords inside a single block S_blk: pairs (x, y) with y < x. -/
def localChords (S_blk : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S_blk ×ˢ S_blk).filter (fun p => p.2 < p.1)

/-- Block-summed local cubic chord count at difference z = x^3 - y^3. -/
def r {ι : Type*} (J : Finset ι) (B : ι → Finset ℕ) (z : ℕ) : ℕ :=
  ∑ j ∈ J, ((localChords (B j)).filter (fun p => p.1 ^ 3 - p.2 ^ 3 = z)).card

/-- Total number of local ordered chords across all blocks in J. -/
def totalChords {ι : Type*} (J : Finset ι) (B : ι → Finset ℕ) : ℕ :=
  ∑ j ∈ J, (localChords (B j)).card

/-- Every local chord (x, y) in a block B j subseteq Icc 1 M has 1 <= x^3 - y^3 <= M^3. -/
lemma chord_diff_mem_Icc {M x y : ℕ} (hx : x ∈ Finset.Icc 1 M) (_hy : y ∈ Finset.Icc 1 M)
    (hxy : y < x) :
    x ^ 3 - y ^ 3 ∈ Finset.Icc 1 (M ^ 3) := by
  have hxM : x ≤ M := (Finset.mem_Icc.mp hx).2
  have hlt : y ^ 3 < x ^ 3 := Nat.pow_lt_pow_left hxy (by norm_num)
  have hle : x ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hxM 3
  rw [Finset.mem_Icc]
  exact ⟨Nat.sub_pos_of_lt hlt, Nat.sub_le_of_le_add (le_trans hle (Nat.le_add_right _ _))⟩

/-- Summing r(z) over all z in Icc 1 (M^3) recovers the total local chord count S. -/
theorem sum_r_eq_totalChords {ι : Type*} {M : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 M) {J : Finset ι} {B : ι → Finset ℕ}
    (hcov : J.biUnion B = A) :
    ∑ z ∈ Finset.Icc 1 (M ^ 3), r J B z = totalChords J B := by
  simp only [r, totalChords]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hBj_sub : B j ⊆ Finset.Icc 1 M := by
    intro x hx
    apply hA
    rw [← hcov, Finset.mem_biUnion]
    exact ⟨j, hj, hx⟩
  have hpart :
      ∑ z ∈ Finset.Icc 1 (M ^ 3),
          ((localChords (B j)).filter (fun p => p.1 ^ 3 - p.2 ^ 3 = z)).card =
        (localChords (B j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨z, _, hp, _⟩; exact hp
      · intro hp
        have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        have hp_lt := (Finset.mem_filter.mp hp).2
        refine ⟨p.1 ^ 3 - p.2 ^ 3,
          chord_diff_mem_Icc (hBj_sub hp_prod.1) (hBj_sub hp_prod.2) hp_lt, hp, rfl⟩
    · intro z1 _ z2 _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      exact hne (h1.symm.trans h2)
  exact hpart

/-- Diameter (span) of a finite set of natural numbers. -/
def blockDiam (S_blk : Finset ℕ) : ℕ :=
  if h : S_blk.Nonempty then S_blk.max' h - S_blk.min' h else 0

/-- Blocks with diameter at most L0. -/
def smallBlocks {ι : Type*} (J : Finset ι) (B : ι → Finset ℕ) (L0 : ℕ) : Finset ι :=
  J.filter (fun j => blockDiam (B j) ≤ L0)

/-- Blocks with diameter strictly greater than L0. -/
def largeBlocks {ι : Type*} (J : Finset ι) (B : ι → Finset ℕ) (L0 : ℕ) : Finset ι :=
  J.filter (fun j => L0 < blockDiam (B j))

/-- Parametric block split of r(z) at arbitrary span threshold L0. -/
theorem r_split_by_diam {ι : Type*} (J : Finset ι) (B : ι → Finset ℕ) (L0 z : ℕ) :
    r J B z = r (smallBlocks J B L0) B z + r (largeBlocks J B L0) B z := by
  simp only [r, smallBlocks, largeBlocks]
  have h := Finset.sum_filter_add_sum_filter_not J (fun j => blockDiam (B j) ≤ L0)
    (fun j => ((localChords (B j)).filter (fun p => p.1 ^ 3 - p.2 ^ 3 = z)).card)
  simpa only [not_le] using h.symm

/-- Parametric block split of totalChords at arbitrary span threshold L0. -/
theorem totalChords_split_by_diam {ι : Type*} (J : Finset ι) (B : ι → Finset ℕ) (L0 : ℕ) :
    totalChords J B = totalChords (smallBlocks J B L0) B + totalChords (largeBlocks J B L0) B := by
  simp only [totalChords, smallBlocks, largeBlocks]
  have h := Finset.sum_filter_add_sum_filter_not J (fun j => blockDiam (B j) ≤ L0)
    (fun j => (localChords (B j)).card)
  simpa only [not_le] using h.symm

/-- Any local chord inside a block of diameter <= L0 has root difference x - y <= L0. -/
lemma chord_root_diff_le_of_diam_le {S_blk : Finset ℕ} {L0 : ℕ}
    (hdiam : blockDiam S_blk ≤ L0) {p : ℕ × ℕ} (hp : p ∈ localChords S_blk) :
    p.1 - p.2 ≤ L0 := by
  have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  have hne : S_blk.Nonempty := ⟨p.1, hp_prod.1⟩
  have h1 : p.1 ≤ S_blk.max' hne := Finset.le_max' S_blk p.1 hp_prod.1
  have h2 : S_blk.min' hne ≤ p.2 := Finset.min'_le S_blk p.2 hp_prod.2
  have hdiam_eq : blockDiam S_blk = S_blk.max' hne - S_blk.min' hne := by
    simp [blockDiam, hne]
  omega

/-- Short local chords (x - y <= H0) at cubic difference z. -/
def rShort {ι : Type*} (J : Finset ι) (B : ι → Finset ℕ) (H0 z : ℕ) : ℕ :=
  ∑ j ∈ J, ((localChords (B j)).filter (fun p => p.1 - p.2 ≤ H0 ∧ p.1 ^ 3 - p.2 ^ 3 = z)).card

/-- Long local chords (H0 < x - y) at cubic difference z. -/
def rLong {ι : Type*} (J : Finset ι) (B : ι → Finset ℕ) (H0 z : ℕ) : ℕ :=
  ∑ j ∈ J, ((localChords (B j)).filter (fun p => H0 < p.1 - p.2 ∧ p.1 ^ 3 - p.2 ^ 3 = z)).card

/-- Total short local chords across J. -/
def totalShortChords {ι : Type*} (J : Finset ι) (B : ι → Finset ℕ) (H0 : ℕ) : ℕ :=
  ∑ j ∈ J, ((localChords (B j)).filter (fun p => p.1 - p.2 ≤ H0)).card

/-- Total long local chords across J. -/
def totalLongChords {ι : Type*} (J : Finset ι) (B : ι → Finset ℕ) (H0 : ℕ) : ℕ :=
  ∑ j ∈ J, ((localChords (B j)).filter (fun p => H0 < p.1 - p.2)).card

/-- Parametric chord-length split of r(z) at arbitrary root-difference threshold H0. -/
theorem r_split_by_chordLen {ι : Type*} (J : Finset ι) (B : ι → Finset ℕ) (H0 z : ℕ) :
    r J B z = rShort J B H0 z + rLong J B H0 z := by
  simp only [r, rShort, rLong]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h := Finset.card_filter_add_card_filter_not
    (s := (localChords (B j)).filter (fun p => p.1 ^ 3 - p.2 ^ 3 = z))
    (fun p : ℕ × ℕ => p.1 - p.2 ≤ H0)
  simp only [Finset.filter_filter] at h
  have h1 :
      ((localChords (B j)).filter (fun p => p.1 ^ 3 - p.2 ^ 3 = z ∧ p.1 - p.2 ≤ H0)).card =
        ((localChords (B j)).filter (fun p => p.1 - p.2 ≤ H0 ∧ p.1 ^ 3 - p.2 ^ 3 = z)).card := by
    congr 1; ext p; simp [and_comm]
  have h2 :
      ((localChords (B j)).filter (fun p => p.1 ^ 3 - p.2 ^ 3 = z ∧ ¬ p.1 - p.2 ≤ H0)).card =
        ((localChords (B j)).filter (fun p => H0 < p.1 - p.2 ∧ p.1 ^ 3 - p.2 ^ 3 = z)).card := by
    congr 1; ext p; simp only [not_le, and_comm]
  omega

/-- Parametric chord-length split of totalChords at arbitrary root-difference threshold H0. -/
theorem totalChords_split_by_chordLen {ι : Type*} (J : Finset ι) (B : ι → Finset ℕ) (H0 : ℕ) :
    totalChords J B = totalShortChords J B H0 + totalLongChords J B H0 := by
  simp only [totalChords, totalShortChords, totalLongChords]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h := Finset.card_filter_add_card_filter_not
    (s := localChords (B j)) (fun p : ℕ × ℕ => p.1 - p.2 ≤ H0)
  simpa only [not_le] using h.symm

/-- Weighted additive energy of a weight function w on a finite set Z of natural numbers. -/
def weightedAddEnergy (Z : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ z1 ∈ Z, ∑ z2 ∈ Z, ∑ z3 ∈ Z, ∑ z4 ∈ Z,
    if z1 + z2 = z3 + z4 then w z1 * w z2 * w z3 * w z4 else 0

/-- For unit weights, weightedAddEnergy equals Finset.addEnergy Z Z. -/
theorem weightedAddEnergy_one_eq_addEnergy (Z : Finset ℕ) :
    weightedAddEnergy Z (fun _ => 1) = (Finset.addEnergy Z Z : ℝ) := by
  simp only [weightedAddEnergy, mul_one]
  rw [Finset.addEnergy]
  have hcard :
      (((Z ×ˢ Z) ×ˢ (Z ×ˢ Z)).filter (fun x => x.1.1 + x.2.1 = x.1.2 + x.2.2)).card =
        ∑ z1 ∈ Z, ∑ z3 ∈ Z, ∑ z2 ∈ Z, ∑ z4 ∈ Z,
          if z1 + z2 = z3 + z4 then (1 : ℕ) else 0 := by
    rw [Finset.card_filter]
    simp only [Finset.sum_product]
  have hswap :
      ∑ z1 ∈ Z, ∑ z3 ∈ Z, ∑ z2 ∈ Z, ∑ z4 ∈ Z,
          (if z1 + z2 = z3 + z4 then (1 : ℕ) else 0) =
        ∑ z1 ∈ Z, ∑ z2 ∈ Z, ∑ z3 ∈ Z, ∑ z4 ∈ Z,
          (if z1 + z2 = z3 + z4 then (1 : ℕ) else 0) := by
    apply Finset.sum_congr rfl; intro z1 _
    rw [Finset.sum_comm]
  rw [hswap] at hcard
  have hcast :
      ((((Z ×ˢ Z) ×ˢ (Z ×ˢ Z)).filter (fun x => x.1.1 + x.2.1 = x.1.2 + x.2.2)).card : ℝ) =
        ∑ z1 ∈ Z, ∑ z2 ∈ Z, ∑ z3 ∈ Z, ∑ z4 ∈ Z,
          if z1 + z2 = z3 + z4 then (1 : ℝ) else 0 := by
    rw [hcard]
    push_cast
    apply Finset.sum_congr rfl; intro z1 _
    apply Finset.sum_congr rfl; intro z2 _
    apply Finset.sum_congr rfl; intro z3 _
    apply Finset.sum_congr rfl; intro z4 _
    split_ifs <;> simp
  exact hcast.symm

/-- Weighted convolution count at sum s. -/
def weightedConv (Z : Finset ℕ) (w : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ z1 ∈ Z, ∑ z2 ∈ Z, if z1 + z2 = s then w z1 * w z2 else 0

/-- Equivalence between weightedAddEnergy and the squared L2 norm of weightedConv
    over any sumset T containing Z + Z. -/
theorem weightedAddEnergy_eq_sum_conv_sq {Z T : Finset ℕ}
    (hT : ∀ z1 ∈ Z, ∀ z2 ∈ Z, z1 + z2 ∈ T) (w : ℕ → ℝ) :
    weightedAddEnergy Z w = ∑ s ∈ T, (weightedConv Z w s) ^ 2 := by
  simp only [weightedAddEnergy, weightedConv, sq]
  have hswap :
      ∑ s ∈ T, (∑ z1 ∈ Z, ∑ z2 ∈ Z, if z1 + z2 = s then w z1 * w z2 else 0) *
          (∑ z3 ∈ Z, ∑ z4 ∈ Z, if z3 + z4 = s then w z3 * w z4 else 0) =
        ∑ z1 ∈ Z, ∑ z2 ∈ Z, ∑ z3 ∈ Z, ∑ z4 ∈ Z,
          ∑ s ∈ T, (if z1 + z2 = s then w z1 * w z2 else 0) *
            (if z3 + z4 = s then w z3 * w z4 else 0) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z1 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z2 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z3 _
    rw [Finset.sum_comm]
  rw [hswap]
  apply Finset.sum_congr rfl; intro z1 hz1
  apply Finset.sum_congr rfl; intro z2 hz2
  apply Finset.sum_congr rfl; intro z3 _
  apply Finset.sum_congr rfl; intro z4 _
  have hs_mem : z1 + z2 ∈ T := hT z1 hz1 z2 hz2
  have hsingle :
      ∑ s ∈ T, (if z1 + z2 = s then w z1 * w z2 else 0) *
          (if z3 + z4 = s then w z3 * w z4 else 0) =
        (w z1 * w z2) * (if z3 + z4 = z1 + z2 then w z3 * w z4 else 0) := by
    rw [Finset.sum_eq_single (z1 + z2)]
    · simp
    · intro s _ hs
      simp [Ne.symm hs]
    · intro hnot
      exact False.elim (hnot hs_mem)
  rw [hsingle]
  by_cases heq : z1 + z2 = z3 + z4
  · simp [heq, mul_assoc]
  · have heq' : z3 + z4 ≠ z1 + z2 := Ne.symm heq
    simp [heq, heq']

/-- 8-tuple cubic balance count across blocks in J:
    counts quadruples of local chords (p1, p2, p3, p4) with
    (x1^3 - y1^3) + (x2^3 - y2^3) = (x3^3 - y3^3) + (x4^3 - y4^3). -/
def eightTupleBalanceCount {ι : Type*} (J : Finset ι) (B : ι → Finset ℕ) : ℕ :=
  let allChords := J.sigma (fun j => localChords (B j))
  (((allChords ×ˢ allChords) ×ˢ (allChords ×ˢ allChords)).filter (fun q =>
    (q.1.1.2.1 ^ 3 - q.1.1.2.2 ^ 3) + (q.1.2.2.1 ^ 3 - q.1.2.2.2 ^ 3) =
    (q.2.1.2.1 ^ 3 - q.2.1.2.2 ^ 3) + (q.2.2.2.1 ^ 3 - q.2.2.2.2 ^ 3))).card

/-- Helper: counting pairs in allChords with cubic difference z equals r J B z. -/
private lemma card_allChords_diff_eq {ι : Type*} (J : Finset ι) (B : ι → Finset ℕ) (z : ℕ) :
    ((J.sigma (fun j => localChords (B j))).filter
      (fun c => c.2.1 ^ 3 - c.2.2 ^ 3 = z)).card = r J B z := by
  rw [r, Finset.filter_sigma, Finset.card_sigma]

/-- Equivalence between the 8-tuple cubic balance count and weightedAddEnergy
    weighted by r J B on Icc 1 (M^3). -/
theorem eightTupleBalanceCount_eq_weightedAddEnergy {ι : Type*} {M : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 M) {J : Finset ι} {B : ι → Finset ℕ}
    (hcov : J.biUnion B = A) :
    (eightTupleBalanceCount J B : ℝ) =
      weightedAddEnergy (Finset.Icc 1 (M ^ 3)) (fun z => (r J B z : ℝ)) := by
  let Z := Finset.Icc 1 (M ^ 3)
  let C := J.sigma (fun j => localChords (B j))
  have hmemZ : ∀ c ∈ C, c.2.1 ^ 3 - c.2.2 ^ 3 ∈ Z := by
    intro c hc
    rw [Finset.mem_sigma] at hc
    have hc_prod := Finset.mem_product.mp (Finset.mem_filter.mp hc.2).1
    have hc_lt := (Finset.mem_filter.mp hc.2).2
    have hxA : c.2.1 ∈ A := by rw [← hcov, Finset.mem_biUnion]; exact ⟨c.1, hc.1, hc_prod.1⟩
    have hyA : c.2.2 ∈ A := by rw [← hcov, Finset.mem_biUnion]; exact ⟨c.1, hc.1, hc_prod.2⟩
    exact chord_diff_mem_Icc (hA hxA) (hA hyA) hc_lt
  have hnat :
      eightTupleBalanceCount J B =
        ∑ z1 ∈ Z, ∑ z2 ∈ Z, ∑ z3 ∈ Z, ∑ z4 ∈ Z,
          if z1 + z2 = z3 + z4 then r J B z1 * r J B z2 * r J B z3 * r J B z4 else 0 := by
    rw [eightTupleBalanceCount]
    have hcard_eq :
        (((C ×ˢ C) ×ˢ (C ×ˢ C)).filter (fun q =>
          (q.1.1.2.1 ^ 3 - q.1.1.2.2 ^ 3) + (q.1.2.2.1 ^ 3 - q.1.2.2.2 ^ 3) =
          (q.2.1.2.1 ^ 3 - q.2.1.2.2 ^ 3) + (q.2.2.2.1 ^ 3 - q.2.2.2.2 ^ 3))).card =
        ∑ z1 ∈ Z, ∑ z2 ∈ Z, ∑ z3 ∈ Z, ∑ z4 ∈ Z,
          if z1 + z2 = z3 + z4 then
            ((C.filter (fun c => c.2.1 ^ 3 - c.2.2 ^ 3 = z1)).card *
             (C.filter (fun c => c.2.1 ^ 3 - c.2.2 ^ 3 = z2)).card *
             (C.filter (fun c => c.2.1 ^ 3 - c.2.2 ^ 3 = z3)).card *
             (C.filter (fun c => c.2.1 ^ 3 - c.2.2 ^ 3 = z4)).card)
          else 0 := by
      rw [Finset.card_filter]
      have hdecomp :
          ∀ f : (Σ j : ι, ℕ × ℕ) → ℕ,
            (∀ c ∈ C, f c ∈ Z) →
            ∑ c1 ∈ C, ∑ c2 ∈ C, ∑ c3 ∈ C, ∑ c4 ∈ C,
              (if f c1 + f c2 = f c3 + f c4 then (1 : ℕ) else 0) =
            ∑ z1 ∈ Z, ∑ z2 ∈ Z, ∑ z3 ∈ Z, ∑ z4 ∈ Z,
              if z1 + z2 = z3 + z4 then
                (C.filter (fun c => f c = z1)).card *
                (C.filter (fun c => f c = z2)).card *
                (C.filter (fun c => f c = z3)).card *
                (C.filter (fun c => f c = z4)).card
              else 0 := by
        intro f hf
        have h1 : ∀ z1 z2 z3 z4 : ℕ,
            (if z1 + z2 = z3 + z4 then
              (C.filter (fun c => f c = z1)).card *
              (C.filter (fun c => f c = z2)).card *
              (C.filter (fun c => f c = z3)).card *
              (C.filter (fun c => f c = z4)).card
            else 0) =
            ∑ c1 ∈ C.filter (fun c => f c = z1),
            ∑ c2 ∈ C.filter (fun c => f c = z2),
            ∑ c3 ∈ C.filter (fun c => f c = z3),
            ∑ c4 ∈ C.filter (fun c => f c = z4),
              if z1 + z2 = z3 + z4 then (1 : ℕ) else 0 := by
          intro z1 z2 z3 z4
          split_ifs with h
          · simp [Finset.sum_const, mul_assoc]
          · simp
        simp_rw [h1]
        have hfiber_sum : ∀ (g : (Σ j : ι, ℕ × ℕ) → ℕ),
            ∑ c ∈ C, g c = ∑ z ∈ Z, ∑ c ∈ C.filter (fun c => f c = z), g c := by
          intro g
          exact (Finset.sum_fiberwise_of_maps_to (fun c hc => hf c hc) g).symm
        rw [hfiber_sum]
        apply Finset.sum_congr rfl; intro z1 _
        simp_rw [fun c1 => hfiber_sum (fun c2 => ∑ c3 ∈ C, ∑ c4 ∈ C,
          if f c1 + f c2 = f c3 + f c4 then 1 else 0)]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro z2 _
        simp_rw [fun c2 c1 => hfiber_sum (fun c3 => ∑ c4 ∈ C,
          if f c1 + f c2 = f c3 + f c4 then 1 else 0)]
        have hswap23 :
            (∑ c1 ∈ C.filter (fun c => f c = z1), ∑ c2 ∈ C.filter (fun c => f c = z2),
              ∑ z3 ∈ Z, ∑ c3 ∈ C.filter (fun c => f c = z3), ∑ c4 ∈ C,
                if f c1 + f c2 = f c3 + f c4 then 1 else 0) =
            ∑ z3 ∈ Z, ∑ c1 ∈ C.filter (fun c => f c = z1), ∑ c2 ∈ C.filter (fun c => f c = z2),
              ∑ c3 ∈ C.filter (fun c => f c = z3), ∑ c4 ∈ C,
                if f c1 + f c2 = f c3 + f c4 then 1 else 0 := by
          calc (∑ c1 ∈ C.filter (fun c => f c = z1), ∑ c2 ∈ C.filter (fun c => f c = z2),
                ∑ z3 ∈ Z, ∑ c3 ∈ C.filter (fun c => f c = z3), ∑ c4 ∈ C,
                  if f c1 + f c2 = f c3 + f c4 then 1 else 0)
              = ∑ c1 ∈ C.filter (fun c => f c = z1), ∑ z3 ∈ Z, ∑ c2 ∈ C.filter (fun c => f c = z2),
                  ∑ c3 ∈ C.filter (fun c => f c = z3), ∑ c4 ∈ C,
                    if f c1 + f c2 = f c3 + f c4 then 1 else 0 := by
                  apply Finset.sum_congr rfl; intro c1 _; exact Finset.sum_comm
            _ = ∑ z3 ∈ Z, ∑ c1 ∈ C.filter (fun c => f c = z1), ∑ c2 ∈ C.filter (fun c => f c = z2),
                  ∑ c3 ∈ C.filter (fun c => f c = z3), ∑ c4 ∈ C,
                    if f c1 + f c2 = f c3 + f c4 then 1 else 0 := Finset.sum_comm
        rw [hswap23]
        apply Finset.sum_congr rfl; intro z3 _
        simp_rw [fun c3 c2 c1 => hfiber_sum (fun c4 =>
          if f c1 + f c2 = f c3 + f c4 then 1 else 0)]
        have hswap34 :
            (∑ c1 ∈ C.filter (fun c => f c = z1), ∑ c2 ∈ C.filter (fun c => f c = z2),
              ∑ c3 ∈ C.filter (fun c => f c = z3), ∑ z4 ∈ Z,
                ∑ c4 ∈ C.filter (fun c => f c = z4),
                  if f c1 + f c2 = f c3 + f c4 then 1 else 0) =
            ∑ z4 ∈ Z, ∑ c1 ∈ C.filter (fun c => f c = z1), ∑ c2 ∈ C.filter (fun c => f c = z2),
              ∑ c3 ∈ C.filter (fun c => f c = z3), ∑ c4 ∈ C.filter (fun c => f c = z4),
                if f c1 + f c2 = f c3 + f c4 then 1 else 0 := by
          calc (∑ c1 ∈ C.filter (fun c => f c = z1), ∑ c2 ∈ C.filter (fun c => f c = z2),
                ∑ c3 ∈ C.filter (fun c => f c = z3), ∑ z4 ∈ Z,
                  ∑ c4 ∈ C.filter (fun c => f c = z4),
                    if f c1 + f c2 = f c3 + f c4 then 1 else 0)
              = ∑ c1 ∈ C.filter (fun c => f c = z1), ∑ c2 ∈ C.filter (fun c => f c = z2),
                  ∑ z4 ∈ Z, ∑ c3 ∈ C.filter (fun c => f c = z3),
                    ∑ c4 ∈ C.filter (fun c => f c = z4),
                      if f c1 + f c2 = f c3 + f c4 then 1 else 0 := by
                    apply Finset.sum_congr rfl; intro c1 _
                    apply Finset.sum_congr rfl; intro c2 _
                    exact Finset.sum_comm
            _ = ∑ c1 ∈ C.filter (fun c => f c = z1), ∑ z4 ∈ Z,
                  ∑ c2 ∈ C.filter (fun c => f c = z2), ∑ c3 ∈ C.filter (fun c => f c = z3),
                    ∑ c4 ∈ C.filter (fun c => f c = z4),
                      if f c1 + f c2 = f c3 + f c4 then 1 else 0 := by
                    apply Finset.sum_congr rfl; intro c1 _; exact Finset.sum_comm
            _ = ∑ z4 ∈ Z, ∑ c1 ∈ C.filter (fun c => f c = z1),
                  ∑ c2 ∈ C.filter (fun c => f c = z2), ∑ c3 ∈ C.filter (fun c => f c = z3),
                    ∑ c4 ∈ C.filter (fun c => f c = z4),
                      if f c1 + f c2 = f c3 + f c4 then 1 else 0 := Finset.sum_comm
        rw [hswap34]
        apply Finset.sum_congr rfl; intro z4 _
        apply Finset.sum_congr rfl; intro c1 hc1
        apply Finset.sum_congr rfl; intro c2 hc2
        apply Finset.sum_congr rfl; intro c3 hc3
        apply Finset.sum_congr rfl; intro c4 hc4
        rw [(Finset.mem_filter.mp hc1).2, (Finset.mem_filter.mp hc2).2,
            (Finset.mem_filter.mp hc3).2, (Finset.mem_filter.mp hc4).2]
      have hprod_sum :
          ∑ q ∈ (C ×ˢ C) ×ˢ (C ×ˢ C),
            (if (q.1.1.2.1 ^ 3 - q.1.1.2.2 ^ 3) + (q.1.2.2.1 ^ 3 - q.1.2.2.2 ^ 3) =
                (q.2.1.2.1 ^ 3 - q.2.1.2.2 ^ 3) + (q.2.2.2.1 ^ 3 - q.2.2.2.2 ^ 3)
             then (1 : ℕ) else 0) =
          ∑ c1 ∈ C, ∑ c2 ∈ C, ∑ c3 ∈ C, ∑ c4 ∈ C,
            if (c1.2.1 ^ 3 - c1.2.2 ^ 3) + (c2.2.1 ^ 3 - c2.2.2 ^ 3) =
               (c3.2.1 ^ 3 - c3.2.2 ^ 3) + (c4.2.1 ^ 3 - c4.2.2 ^ 3)
            then (1 : ℕ) else 0 := by
        simp only [Finset.sum_product]
      rw [hprod_sum]
      exact hdecomp (fun c => c.2.1 ^ 3 - c.2.2 ^ 3) hmemZ
    rw [hcard_eq]
    apply Finset.sum_congr rfl; intro z1 _
    apply Finset.sum_congr rfl; intro z2 _
    apply Finset.sum_congr rfl; intro z3 _
    apply Finset.sum_congr rfl; intro z4 _
    simp only [C, card_allChords_diff_eq]
  rw [hnat, weightedAddEnergy]
  push_cast
  apply Finset.sum_congr rfl; intro z1 _
  apply Finset.sum_congr rfl; intro z2 _
  apply Finset.sum_congr rfl; intro z3 _
  apply Finset.sum_congr rfl; intro z4 _
  split_ifs <;> simp

/-- Cauchy-Schwarz inequality for weighted convolution sums over any target set T. -/
theorem weightedConv_cauchy_schwarz (Z T : Finset ℕ) (f g : ℕ → ℝ) :
    (∑ s ∈ T, weightedConv Z f s * weightedConv Z g s) ^ 2 ≤
      (∑ s ∈ T, (weightedConv Z f s) ^ 2) * (∑ s ∈ T, (weightedConv Z g s) ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq T (weightedConv Z f) (weightedConv Z g)

/-- Upper bound on weightedAddEnergy by L-infinity weight bound times Finset.addEnergy. -/
theorem weightedAddEnergy_le_sup_mul_addEnergy {Z : Finset ℕ} {w : ℕ → ℝ} {W : ℝ}
    (hw_nn : ∀ z ∈ Z, 0 ≤ w z) (hw_le : ∀ z ∈ Z, w z ≤ W) :
    weightedAddEnergy Z w ≤ W ^ 4 * (Finset.addEnergy Z Z : ℝ) := by
  by_cases hZ : Z.Nonempty
  · obtain ⟨z0, hz0⟩ := hZ
    have hW_nn : 0 ≤ W := le_trans (hw_nn z0 hz0) (hw_le z0 hz0)
    rw [← weightedAddEnergy_one_eq_addEnergy]
    simp only [weightedAddEnergy, mul_one, Finset.mul_sum]
    apply Finset.sum_le_sum; intro z1 hz1
    apply Finset.sum_le_sum; intro z2 hz2
    apply Finset.sum_le_sum; intro z3 hz3
    apply Finset.sum_le_sum; intro z4 hz4
    split_ifs
    · have h1 := hw_le z1 hz1
      have h2 := hw_le z2 hz2
      have h3 := hw_le z3 hz3
      have h4 := hw_le z4 hz4
      have hn1 := hw_nn z1 hz1
      have hn2 := hw_nn z2 hz2
      have hn3 := hw_nn z3 hz3
      have hn4 := hw_nn z4 hz4
      have hmul : w z1 * w z2 * w z3 * w z4 ≤ W * W * W * W := by gcongr
      linarith [show W ^ 4 = W * W * W * W by ring]
    · simp
  · have hZe : Z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hZ
    subst hZe
    simp only [weightedAddEnergy, Finset.addEnergy, Finset.sum_empty,
      Finset.product_empty, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero, mul_zero, le_refl]

end ParametricBlockChordSplit
