import AdditiveDichotomyRebuild.SparseWidthSeparation

/-!
# Density limits and simultaneous avoidance

If a set is eventually separated by every prescribed positive distance,
its counting function on `[0, N)` gives natural density zero. Finite unions
and affine preimages with positive integer slopes preserve this property.
For signed shifts the defining equality is in the integers, so a negative
value contributes no preimage.

On every arithmetic progression of positive step, the parameters avoiding
all the prescribed exceptional sets have density one.
-/

namespace AdditiveDichotomyRebuild
namespace SparseDensityLimits

open SparseWidthSeparation

/-- Epsilon form of the actual density limit. The threshold can absorb `N=0`. -/
theorem hasNaturalDensityZero_iff {E : Set ℕ} :
    HasNaturalDensityZero E ↔
      ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ N ≥ T,
        (countBelow E N : ℝ) < ε * (N : ℝ) := by
  unfold HasNaturalDensityZero
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨T, hT⟩ := h ε hε
    refine ⟨max T 1, ?_⟩
    intro N hN
    have hNT : T ≤ N := (le_max_left T 1).trans hN
    have hN1 : 1 ≤ N := (le_max_right T 1).trans hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hnonneg : (0 : ℝ) ≤ (countBelow E N : ℝ) / (N : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hratio : (countBelow E N : ℝ) / (N : ℝ) < ε := by
      simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hT N hNT
    exact (div_lt_iff₀ hNR).mp hratio
  · intro h ε hε
    obtain ⟨T, hT⟩ := h ε hε
    refine ⟨max T 1, ?_⟩
    intro N hN
    have hNT : T ≤ N := (le_max_left T 1).trans hN
    have hN1 : 1 ≤ N := (le_max_right T 1).trans hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hnonneg : (0 : ℝ) ≤ (countBelow E N : ℝ) / (N : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hratio := (div_lt_iff₀ hNR).mpr (hT N hNT)
    simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hratio

/-- Arbitrarily large eventual spacing forces the counting ratio to zero.

The proof multiplies the exact ceiling bound by `d`, so no limit of a floor
or ceiling function is assumed. A finite exceptional «prefix» is absorbed by
an explicit Archimedean threshold.
-/
theorem hasNaturalDensityZero_of_separatedAfter {E : Set ℕ}
    (hsep : ∀ d : ℕ, 0 < d → ∃ T, SeparatedAfter E d T) :
    HasNaturalDensityZero E := by
  apply hasNaturalDensityZero_iff.mpr
  intro ε hε
  obtain ⟨d, hd⟩ := exists_nat_gt ((2 : ℝ) / ε)
  have htwo : (2 : ℝ) < (d : ℝ) * ε := (div_lt_iff₀ hε).mp hd
  have hdR : (0 : ℝ) < d := (div_pos (by norm_num : (0 : ℝ) < 2) hε).trans hd
  have hdNat : 0 < d := by exact_mod_cast hdR
  have hhalf : (1 : ℝ) < (ε / 2) * (d : ℝ) := by nlinarith
  obtain ⟨T, hT⟩ := hsep d hdNat
  let C : ℕ := countBelow E T
  obtain ⟨Q, hQ⟩ := exists_nat_gt (((C : ℝ) + 1) / (ε / 2))
  refine ⟨max Q 1, ?_⟩
  intro N hN
  have hNQ : Q ≤ N := (le_max_left Q 1).trans hN
  have hN1 : 1 ≤ N := (le_max_right Q 1).trans hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hQN : (Q : ℝ) ≤ N := by exact_mod_cast hNQ
  have hC : (C : ℝ) + 1 < (ε / 2) * (N : ℝ) := by
    have hc := (div_lt_iff₀ (half_pos hε)).mp (hQ.trans_le hQN)
    nlinarith
  have hcount := countBelow_le_prefix_add_ceil hdNat hT N
  have hquot : d * ((N + d - 1) / d) ≤ N + d := by
    have hdiv := Nat.div_mul_le_self (N + d - 1) d
    have hsub := Nat.sub_le (N + d) 1
    nlinarith
  have hscaled : d * countBelow E N ≤ d * C + N + d := by
    have hm := Nat.mul_le_mul_left d hcount
    dsimp [C]
    nlinarith
  have hscaledR : (d : ℝ) * (countBelow E N : ℝ) ≤
      (d : ℝ) * (C : ℝ) + (N : ℝ) + (d : ℝ) := by
    exact_mod_cast hscaled
  have hNsmall : (N : ℝ) ≤ ((ε / 2) * (d : ℝ)) * (N : ℝ) := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_of_lt hhalf) (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hfinal : (d : ℝ) * (countBelow E N : ℝ) <
      (d : ℝ) * (ε * (N : ℝ)) := calc
    (d : ℝ) * (countBelow E N : ℝ)
        ≤ (d : ℝ) * ((C : ℝ) + 1) + (N : ℝ) := by nlinarith [hscaledR]
    _ < (d : ℝ) * ((ε / 2) * (N : ℝ)) + (N : ℝ) :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hC hdR) le_rfl
    _ ≤ (d : ℝ) * ((ε / 2) * (N : ℝ)) +
        ((ε / 2) * (d : ℝ)) * (N : ℝ) := add_le_add le_rfl hNsmall
    _ = (d : ℝ) * (ε * (N : ℝ)) := by ring
  nlinarith [hfinal]

/-- A general counting bound at a positive affine cutoff preserves density zero. -/
theorem hasNaturalDensityZero_of_countBelow_affine_bound {E F : Set ℕ}
    (hE : HasNaturalDensityZero E) {a : ℕ} (ha : 0 < a) (b : ℕ)
    (hcount : ∀ N, countBelow F N ≤ countBelow E (a * N + b)) :
    HasNaturalDensityZero F := by
  apply hasNaturalDensityZero_iff.mpr
  intro ε hε
  let C : ℝ := (a : ℝ) + (b : ℝ) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 < ε / C := div_pos hε hC
  obtain ⟨T, hT⟩ := hasNaturalDensityZero_iff.mp hE (ε / C) hδ
  refine ⟨max T 1, ?_⟩
  intro N hN
  have hNT : T ≤ N := (le_max_left T 1).trans hN
  have hN1 : 1 ≤ N := (le_max_right T 1).trans hN
  have hdom : N ≤ a * N + b := by
    have hm := Nat.mul_le_mul_right N (by omega : 1 ≤ a)
    omega
  have hlarge := hT (a * N + b) (hNT.trans hdom)
  have hboundR : (countBelow F N : ℝ) ≤ (countBelow E (a * N + b) : ℝ) := by
    exact_mod_cast hcount N
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hcut : ((a * N + b : ℕ) : ℝ) ≤ C * (N : ℝ) := by
    dsimp [C]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg b) (sub_nonneg.mpr hN1R)]
  calc
    (countBelow F N : ℝ) ≤ (countBelow E (a * N + b) : ℝ) := hboundR
    _ < (ε / C) * ((a * N + b : ℕ) : ℝ) := hlarge
    _ ≤ (ε / C) * (C * (N : ℝ)) := mul_le_mul_of_nonneg_left hcut (le_of_lt hδ)
    _ = ε * (N : ℝ) := by field_simp [ne_of_gt hC]

/-- Natural positive affine preimages preserve the actual density limit. -/
theorem hasNaturalDensityZero_affine_preimage {E : Set ℕ}
    (hE : HasNaturalDensityZero E) {a : ℕ} (ha : 0 < a) (b : ℕ) :
    HasNaturalDensityZero ((fun k : ℕ => a * k + b) ⁻¹' E) := by
  apply hasNaturalDensityZero_of_countBelow_affine_bound hE ha b
  intro N
  exact countBelow_affine_preimage_le E ha b N

theorem hasNaturalDensityZero_empty : HasNaturalDensityZero (∅ : Set ℕ) := by
  apply hasNaturalDensityZero_iff.mpr
  intro ε hε
  refine ⟨1, ?_⟩
  intro N hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  simpa [countBelow, «prefix»] using mul_pos hε hNR

/-- Binary union closure follows from subadditivity and two epsilon halves. -/
theorem hasNaturalDensityZero_union {E F : Set ℕ}
    (hE : HasNaturalDensityZero E) (hF : HasNaturalDensityZero F) :
    HasNaturalDensityZero (E ∪ F) := by
  apply hasNaturalDensityZero_iff.mpr
  intro ε hε
  obtain ⟨T, hT⟩ := hasNaturalDensityZero_iff.mp hE (ε / 2) (half_pos hε)
  obtain ⟨U, hU⟩ := hasNaturalDensityZero_iff.mp hF (ε / 2) (half_pos hε)
  refine ⟨max T U, ?_⟩
  intro N hN
  have hEN := hT N ((le_max_left T U).trans hN)
  have hFN := hU N ((le_max_right T U).trans hN)
  have hbound : (countBelow (E ∪ F) N : ℝ) ≤
      (countBelow E N : ℝ) + (countBelow F N : ℝ) := by
    exact_mod_cast countBelow_union_le E F N
  linarith

/-- Finite union closure, with no uniform rate hypothesis on the family. -/
theorem hasNaturalDensityZero_finiteUnion {ι : Type*} (J : Finset ι)
    (E : ι → Set ℕ) (hE : ∀ j ∈ J, HasNaturalDensityZero (E j)) :
    HasNaturalDensityZero (finiteUnion J E) := by
  classical
  revert hE
  induction J using Finset.induction_on with
  | empty =>
    intro _
    simpa [finiteUnion] using hasNaturalDensityZero_empty
  | @insert j J hj ih =>
    intro hE
    have hsets : finiteUnion (insert j J) E = E j ∪ finiteUnion J E := by
      ext n
      simp only [finiteUnion, Set.mem_setOf_eq, Set.mem_union, Finset.mem_insert]
      aesop
    rw [hsets]
    exact hasNaturalDensityZero_union (hE j (Finset.mem_insert_self j J))
      (ih (fun i hi => hE i (Finset.mem_insert_of_mem hi)))

/-- A finite union of all affine failures still has density zero. -/
theorem hasNaturalDensityZero_finite_affine_bad {ι : Type*} (J : Finset ι)
    (E : ι → Set ℕ) (a b : ι → ℕ)
    (ha : ∀ j ∈ J, 0 < a j) (hE : ∀ j ∈ J, HasNaturalDensityZero (E j)) :
    HasNaturalDensityZero
      (finiteUnion J (fun j => (fun k => a j * k + b j) ⁻¹' E j)) := by
  apply hasNaturalDensityZero_finiteUnion
  intro j hj
  exact hasNaturalDensityZero_affine_preimage (hE j hj) (ha j hj) (b j)

/-- Direct finite pigeonhole lemma for the complement of any exceptional set. -/
theorem exists_not_mem_of_count_bound (E : Set ℕ) (K N : ℕ)
    (hsmall : K + countBelow E N < N) :
    ∃ k, K ≤ k ∧ k < N ∧ k ∉ E := by
  classical
  by_contra hnone
  have hcover : Finset.range N ⊆ Finset.range K ∪ «prefix» E N := by
    intro k hk
    have hkN := Finset.mem_range.mp hk
    by_cases hkK : k < K
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_range.mpr hkK))
    · have hkE : k ∈ E := by
        by_contra hknot
        exact hnone ⟨k, by omega, hkN, hknot⟩
      exact Finset.mem_union.mpr (Or.inr (mem_prefix.mpr ⟨hkN, hkE⟩))
  have hc := Finset.card_le_card hcover
  have hu := Finset.card_union_le (Finset.range K) («prefix» E N)
  simp only [Finset.card_range] at hc hu
  unfold countBelow at hsmall
  omega

/-- Density zero, rather than an assumed small-count conclusion, gives unbounded avoidance. -/
theorem exists_ge_not_mem_of_hasNaturalDensityZero {E : Set ℕ}
    (hE : HasNaturalDensityZero E) (K : ℕ) :
    ∃ k, K ≤ k ∧ k ∉ E := by
  obtain ⟨T, hT⟩ := hasNaturalDensityZero_iff.mp hE (1 / 2) (by norm_num)
  let N := max T (2 * K + 1)
  have hTN : T ≤ N := le_max_left _ _
  have hKN : 2 * K + 1 ≤ N := le_max_right _ _
  have hsmallR := hT N hTN
  have hKNReal : 2 * (K : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hKN
  have hsumR : (K : ℝ) + (countBelow E N : ℝ) < (N : ℝ) := by linarith
  have hsum : K + countBelow E N < N := by exact_mod_cast hsumR
  obtain ⟨k, hkK, _, hkE⟩ := exists_not_mem_of_count_bound E K N hsum
  exact ⟨k, hkK, hkE⟩

/-- Arbitrarily large natural widths avoid every natural affine failure simultaneously. -/
theorem exists_simultaneous_good_of_densityZero {ι : Type*} (J : Finset ι)
    (E : ι → Set ℕ) (a b : ι → ℕ)
    (ha : ∀ j ∈ J, 0 < a j) (hE : ∀ j ∈ J, HasNaturalDensityZero (E j))
    (K : ℕ) : ∃ k, K ≤ k ∧ ∀ j ∈ J, a j * k + b j ∉ E j := by
  obtain ⟨k, hkK, hk⟩ := exists_ge_not_mem_of_hasNaturalDensityZero
    (hasNaturalDensityZero_finite_affine_bad J E a b ha hE) K
  refine ⟨k, hkK, ?_⟩
  intro j hj hjbad
  exact hk ⟨j, hj, hjbad⟩

/-- Signed affine membership is equality with a nonnegative member of `E`.

In particular, a negative integer output is not identified with natural zero.
-/
def signedAffinePreimage (E : Set ℕ) (a : ℕ) (b : ℤ) : Set ℕ :=
  {k | ∃ n ∈ E, (n : ℤ) = (a : ℤ) * (k : ℤ) + b}

theorem mem_signedAffinePreimage_iff {E : Set ℕ} {a k : ℕ} {b : ℤ} :
    k ∈ signedAffinePreimage E a b ↔
      0 ≤ (a : ℤ) * (k : ℤ) + b ∧
        ((a : ℤ) * (k : ℤ) + b).toNat ∈ E := by
  constructor
  · rintro ⟨n, hn, heq⟩
    rw [← heq]
    exact ⟨by positivity, by simpa using hn⟩
  · rintro ⟨hnonneg, hmem⟩
    exact ⟨_, hmem, Int.toNat_of_nonneg hnonneg⟩

theorem not_mem_signedAffinePreimage_of_neg {E : Set ℕ} {a k : ℕ} {b : ℤ}
    (hneg : (a : ℤ) * (k : ℤ) + b < 0) :
    k ∉ signedAffinePreimage E a b := by
  intro hk
  exact (not_le_of_gt hneg) (mem_signedAffinePreimage_iff.mp hk).1

/-- Every possibly negative affine output occurs before the explicit finite cutoff `|b|`. -/
theorem signed_affine_nonnegative_after {a k : ℕ} (ha : 0 < a) (b : ℤ)
    (hk : b.natAbs ≤ k) : 0 ≤ (a : ℤ) * (k : ℤ) + b := by
  have hmul : k ≤ a * k := by
    have hm := Nat.mul_le_mul_right k (by omega : 1 ≤ a)
    simpa using hm
  have hmulZ : (k : ℤ) ≤ (a : ℤ) * (k : ℤ) := by exact_mod_cast hmul
  have hkZ : (b.natAbs : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hb : -b ≤ (b.natAbs : ℤ) := by
    simpa using (Int.le_natAbs (a := -b))
  omega

/-- Signed affine counting bound. The injection is applied only to genuine
nonnegative outputs; negative outputs contribute nothing, even if `0 ∈ E`. -/
theorem countBelow_signedAffinePreimage_le (E : Set ℕ) {a : ℕ}
    (ha : 0 < a) (b : ℤ) (N : ℕ) :
    countBelow (signedAffinePreimage E a b) N ≤ countBelow E (a * N + b.natAbs) := by
  classical
  let s := «prefix» (signedAffinePreimage E a b) N
  let f : ℕ → ℕ := fun k => ((a : ℤ) * (k : ℤ) + b).toNat
  have hinj : Set.InjOn f (↑s : Set ℕ) := by
    intro x hx y hy hxy
    have hxnonneg := (mem_signedAffinePreimage_iff.mp (mem_prefix.mp hx).2).1
    have hynonneg := (mem_signedAffinePreimage_iff.mp (mem_prefix.mp hy).2).1
    have hfx : (f x : ℤ) = (a : ℤ) * (x : ℤ) + b :=
      Int.toNat_of_nonneg hxnonneg
    have hfy : (f y : ℤ) = (a : ℤ) * (y : ℤ) + b :=
      Int.toNat_of_nonneg hynonneg
    have heq : (a : ℤ) * (x : ℤ) + b = (a : ℤ) * (y : ℤ) + b := by
      rw [← hfx, ← hfy, hxy]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : (a : ℤ) * (x : ℤ) < (a : ℤ) * (y : ℤ) := by
        exact_mod_cast Nat.mul_lt_mul_of_pos_left hlt ha
      omega
    · have hm : (a : ℤ) * (y : ℤ) < (a : ℤ) * (x : ℤ) := by
        exact_mod_cast Nat.mul_lt_mul_of_pos_left hgt ha
      omega
  have hsub : s.image f ⊆ «prefix» E (a * N + b.natAbs) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hkN, hkE⟩ := mem_prefix.mp hk
    obtain ⟨hnonneg, hmem⟩ := mem_signedAffinePreimage_iff.mp hkE
    have hm : (a : ℤ) * (k : ℤ) < (a : ℤ) * (N : ℤ) := by
      exact_mod_cast Nat.mul_lt_mul_of_pos_left hkN ha
    have hb : b ≤ (b.natAbs : ℤ) := Int.le_natAbs
    have hf : (f k : ℤ) = (a : ℤ) * (k : ℤ) + b :=
      Int.toNat_of_nonneg hnonneg
    have hboundZ : (f k : ℤ) < ((a * N + b.natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, hf]
      exact add_lt_add_of_lt_of_le hm hb
    have hbound : f k < a * N + b.natAbs := by exact_mod_cast hboundZ
    exact mem_prefix.mpr ⟨hbound, hmem⟩
  calc
    countBelow (signedAffinePreimage E a b) N = s.card := rfl
    _ = (s.image f).card := (Finset.card_image_iff.mpr hinj).symm
    _ ≤ («prefix» E (a * N + b.natAbs)).card := Finset.card_le_card hsub
    _ = countBelow E (a * N + b.natAbs) := rfl

theorem hasNaturalDensityZero_signedAffinePreimage {E : Set ℕ}
    (hE : HasNaturalDensityZero E) {a : ℕ} (ha : 0 < a) (b : ℤ) :
    HasNaturalDensityZero (signedAffinePreimage E a b) := by
  apply hasNaturalDensityZero_of_countBelow_affine_bound hE ha b.natAbs
  intro N
  exact countBelow_signedAffinePreimage_le E ha b N

/-- Finite simultaneous failure sets with arbitrary integer intercepts. -/
theorem hasNaturalDensityZero_finite_signed_affine_bad {ι : Type*} (J : Finset ι)
    (E : ι → Set ℕ) (a : ι → ℕ) (b : ι → ℤ)
    (ha : ∀ j ∈ J, 0 < a j) (hE : ∀ j ∈ J, HasNaturalDensityZero (E j)) :
    HasNaturalDensityZero (finiteUnion J (fun j => signedAffinePreimage (E j) (a j) (b j))) := by
  apply hasNaturalDensityZero_finiteUnion
  intro j hj
  exact hasNaturalDensityZero_signedAffinePreimage (hE j hj) (ha j hj) (b j)

/-- Arbitrarily large good widths for the source's signed intercept convention. -/
theorem exists_simultaneous_signed_good_of_densityZero {ι : Type*} (J : Finset ι)
    (E : ι → Set ℕ) (a : ι → ℕ) (b : ι → ℤ)
    (ha : ∀ j ∈ J, 0 < a j) (hE : ∀ j ∈ J, HasNaturalDensityZero (E j))
    (K : ℕ) : ∃ k, K ≤ k ∧
      ∀ j ∈ J, ∀ n ∈ E j, (n : ℤ) ≠ (a j : ℤ) * (k : ℤ) + b j := by
  obtain ⟨k, hkK, hk⟩ := exists_ge_not_mem_of_hasNaturalDensityZero
    (hasNaturalDensityZero_finite_signed_affine_bad J E a b ha hE) K
  refine ⟨k, hkK, ?_⟩
  intro j hj n hn heq
  exact hk ⟨j, hj, n, hn, heq⟩

/-- Complementary actual «prefix» counts add to the exact interval length. -/
theorem countBelow_compl_add (E : Set ℕ) (N : ℕ) :
    countBelow Eᶜ N + countBelow E N = N := by
  classical
  have hdis : Disjoint («prefix» Eᶜ N) («prefix» E N) := by
    apply Finset.disjoint_left.mpr
    intro n hnc hn
    exact (mem_prefix.mp hnc).2 (mem_prefix.mp hn).2
  have hunion : «prefix» Eᶜ N ∪ «prefix» E N = Finset.range N := by
    ext n
    simp only [Finset.mem_union, mem_prefix, Finset.mem_range, Set.mem_compl_iff]
    tauto
  have hcard := Finset.card_union_of_disjoint hdis
  rw [hunion, Finset.card_range] at hcard
  exact hcard.symm

/-- A density-zero exceptional set has a density-one complement, as a real limit. -/
theorem tendsto_density_compl {E : Set ℕ} (hE : HasNaturalDensityZero E) :
    Filter.Tendsto (fun N : ℕ => (countBelow Eᶜ N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 : ℝ)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T, hT⟩ := hasNaturalDensityZero_iff.mp hE ε hε
  refine ⟨max T 1, ?_⟩
  intro N hN
  have hNT : T ≤ N := (le_max_left T 1).trans hN
  have hN1 : 1 ≤ N := (le_max_right T 1).trans hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have htotal : (countBelow Eᶜ N : ℝ) + (countBelow E N : ℝ) = (N : ℝ) := by
    exact_mod_cast countBelow_compl_add E N
  have hquot : (countBelow Eᶜ N : ℝ) / (N : ℝ) +
      (countBelow E N : ℝ) / (N : ℝ) = 1 := by
    rw [← add_div, htotal]
    exact div_self (ne_of_gt hNR)
  have hid : (countBelow Eᶜ N : ℝ) / (N : ℝ) - 1 =
      -((countBelow E N : ℝ) / (N : ℝ)) := by linarith
  have hnonneg : (0 : ℝ) ≤ (countBelow E N : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hdist : dist ((countBelow Eᶜ N : ℝ) / (N : ℝ)) 1 =
      (countBelow E N : ℝ) / (N : ℝ) := by
    rw [Real.dist_eq, hid, abs_neg, abs_of_nonneg hnonneg]
  rw [hdist]
  exact (div_lt_iff₀ hNR).mpr (hT N hNT)

/-- Widths whose integer-valued affine outputs all avoid their exceptional sets. -/
def signedGoodWidths {ι : Type*} (J : Finset ι) (E : ι → Set ℕ)
    (a : ι → ℕ) (b : ι → ℤ) : Set ℕ :=
  {k | ∀ j ∈ J, ∀ n ∈ E j, (n : ℤ) ≠ (a j : ℤ) * (k : ℤ) + b j}

theorem signedGoodWidths_eq_compl {ι : Type*} (J : Finset ι) (E : ι → Set ℕ)
    (a : ι → ℕ) (b : ι → ℤ) :
    signedGoodWidths J E a b =
      (finiteUnion J (fun j => signedAffinePreimage (E j) (a j) (b j)))ᶜ := by
  ext k
  simp [signedGoodWidths, finiteUnion, signedAffinePreimage]

/-- Relative density one on the progression `r, r+h, r+2h, ...`.

The count uses the first `N` progression parameters, so the denominator is
exactly `N`. Positive `h` ensures these are distinct increasing widths.
-/
theorem tendsto_density_signedGoodWidths_on_progression {ι : Type*} (J : Finset ι)
    (E : ι → Set ℕ) (a : ι → ℕ) (b : ι → ℤ)
    (ha : ∀ j ∈ J, 0 < a j) (hE : ∀ j ∈ J, HasNaturalDensityZero (E j))
    {h : ℕ} (hh : 0 < h) (r : ℕ) :
    Filter.Tendsto
      (fun N : ℕ =>
        (countBelow ((fun s : ℕ => h * s + r) ⁻¹' signedGoodWidths J E a b) N : ℝ) /
          (N : ℝ))
      Filter.atTop (nhds (1 : ℝ)) := by
  have hbad := hasNaturalDensityZero_finite_signed_affine_bad J E a b ha hE
  have hprogression := hasNaturalDensityZero_affine_preimage hbad hh r
  simpa only [signedGoodWidths_eq_compl, Set.preimage_compl] using
    tendsto_density_compl hprogression

/-- Arbitrarily large simultaneous good widths on every positive-step progression.

This is the source corollary's existential conclusion, with signed intercepts
and actual density-zero hypotheses. No small-count or good-width hypothesis
is required.
-/
theorem exists_simultaneous_signed_good_on_progression {ι : Type*} (J : Finset ι)
    (E : ι → Set ℕ) (a : ι → ℕ) (b : ι → ℤ)
    (ha : ∀ j ∈ J, 0 < a j) (hE : ∀ j ∈ J, HasNaturalDensityZero (E j))
    {h : ℕ} (hh : 0 < h) (r K : ℕ) :
    ∃ k, K ≤ k ∧ (∃ s : ℕ, k = h * s + r) ∧
      ∀ j ∈ J, ∀ n ∈ E j, (n : ℤ) ≠ (a j : ℤ) * (k : ℤ) + b j := by
  have hbad := hasNaturalDensityZero_finite_signed_affine_bad J E a b ha hE
  obtain ⟨s, hsK, hs⟩ := exists_ge_not_mem_of_hasNaturalDensityZero
    (hasNaturalDensityZero_affine_preimage hbad hh r) K
  refine ⟨h * s + r, ?_, ⟨s, rfl⟩, ?_⟩
  · have hm := Nat.mul_le_mul_right s (by omega : 1 ≤ h)
    omega
  · intro j hj n hn heq
    exact hs ⟨j, hj, n, hn, heq⟩

end SparseDensityLimits
end AdditiveDichotomyRebuild
