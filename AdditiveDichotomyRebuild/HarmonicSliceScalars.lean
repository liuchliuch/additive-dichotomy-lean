import Mathlib

/-!
# The scalar commutant on the top harmonic subset slice

A matrix commuting with wire permutations acts by a scalar on the kernel of
the downward incidence map. The size of the intersection determines the
orbit of an ordered pair of subsets. The incidence Gram matrices have
binomial entries in this size and span the matrices constant on these
orbits. All lower incidence maps vanish on the harmonic kernel.

Only the separate dimension and projection estimates require `2 * s ≤ n`.
For `s = 0` the downward map is zero.
-/

namespace AdditiveDichotomyRebuild.HarmonicSliceScalars

open scoped BigOperators

noncomputable section

/-- Literal `s`-element subsets of the physical wire set. -/
abbrev Slice (n s : ℕ) := {A : Finset (Fin n) // A.card = s}

abbrev SliceVector (n s : ℕ) := Slice n s → ℂ
abbrev SliceMatrix (n s : ℕ) := Matrix (Slice n s) (Slice n s) ℂ

/-- The coordinate cardinality is the actual number of finite subsets. -/
theorem card_slice (n s : ℕ) : Fintype.card (Slice n s) = n.choose s := by
  classical
  have hcard : Fintype.card (Slice n s) =
      ((Finset.univ : Finset (Fin n)).powersetCard s).card := by
    apply Fintype.card_of_subtype
    intro A
    simp [Finset.mem_powersetCard]
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Rename actual wires, rather than postulating an abstract representation. -/
def slicePerm {n s : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Slice n s) where
  toFun A := ⟨A.1.image σ, (Finset.card_image_of_injective _ σ.injective).trans A.2⟩
  invFun A := ⟨A.1.image σ.symm, (Finset.card_image_of_injective _ σ.symm.injective).trans A.2⟩
  left_inv A := by
    apply Subtype.ext
    simp [Finset.image_image, Function.comp_def]
  right_inv A := by
    apply Subtype.ext
    simp [Finset.image_image, Function.comp_def]

@[simp] theorem slicePerm_symm {n s : ℕ} (σ : Equiv.Perm (Fin n)) :
    (slicePerm (s := s) σ).symm = slicePerm σ.symm := rfl

/-- The actual zero-one matrix of a wire permutation on the subset basis. -/
def permutationMatrix {n s : ℕ} (σ : Equiv.Perm (Fin n)) : SliceMatrix n s :=
  fun A B => if A = slicePerm σ B then 1 else 0

/-- Commutation with every physical wire permutation, in the subset basis. -/
def CommutesWithWirePermutations {n s : ℕ} (M : SliceMatrix n s) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), M * permutationMatrix σ = permutationMatrix σ * M

/-- Simultaneous entry invariance follows from actual matrix commutation. -/
theorem entries_invariant {n s : ℕ} {M : SliceMatrix n s}
    (hM : CommutesWithWirePermutations M) (σ : Equiv.Perm (Fin n))
    (A B : Slice n s) : M (slicePerm σ A) (slicePerm σ B) = M A B := by
  classical
  have h := congrArg (fun X : SliceMatrix n s => X (slicePerm σ A) B) (hM σ)
  simpa [Matrix.mul_apply, permutationMatrix, mul_ite, ite_mul,
    (slicePerm σ).injective.eq_iff] using h

/-! ## Pair orbits, constructed by matching the four membership cells -/

private def fiberDecomposition {α β : Type*} (f : α → β) :
    α ≃ Σ b : β, {a : α // f a = b} where
  toFun a := ⟨f a, a, rfl⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨b, a, ha⟩
    subst b
    rfl

/-- Equal finite fiber sizes produce an actual permutation matching colors. -/
private theorem exists_color_preserving_perm {α β : Type*}
    [Fintype α] [DecidableEq β] (f g : α → β)
    (h : ∀ b, Fintype.card {a // f a = b} = Fintype.card {a // g a = b}) :
    ∃ σ : Equiv.Perm α, ∀ a, g (σ a) = f a := by
  classical
  let e := fun b => Fintype.equivOfCardEq (h b)
  let σ : Equiv.Perm α :=
    (fiberDecomposition f).trans
      ((Equiv.sigmaCongrRight e).trans (fiberDecomposition g).symm)
  refine ⟨σ, ?_⟩
  intro a
  exact (e (f a) ⟨a, rfl⟩).2

private def membershipColor {n : ℕ} (A B : Finset (Fin n)) (x : Fin n) :
    Bool × Bool := (decide (x ∈ A), decide (x ∈ B))

private def membershipCell {n : ℕ} (A B : Finset (Fin n))
    (a b : Bool) : Finset (Fin n) :=
  if a then (if b then A ∩ B else A \ B)
  else (if b then B \ A else Finset.univ \ (A ∪ B))

private theorem card_colorFiber {n : ℕ} (A B : Finset (Fin n)) (a b : Bool) :
    Fintype.card {x // membershipColor A B x = (a, b)} =
      (membershipCell A B a b).card := by
  classical
  apply Fintype.card_of_subtype
  intro x
  cases a <;> cases b <;>
    simp [membershipColor, membershipCell, not_or, and_comm, and_left_comm]

/-- Ordered pairs of equally sized subsets with the same intersection size
lie in the same physical wire orbit. No range-realization or `n ≥ 2s`
premise is used. -/
theorem pair_orbit_transitive {n s : ℕ} (A B A' B' : Slice n s)
    (hinter : (A.1 ∩ B.1).card = (A'.1 ∩ B'.1).card) :
    ∃ σ : Equiv.Perm (Fin n), slicePerm σ A = A' ∧ slicePerm σ B = B' := by
  classical
  have hUnion : (A.1 ∪ B.1).card = (A'.1 ∪ B'.1).card := by
    have h := Finset.card_union_add_card_inter A.1 B.1
    have h' := Finset.card_union_add_card_inter A'.1 B'.1
    rw [A.2, B.2] at h
    rw [A'.2, B'.2] at h'
    omega
  have hCells : ∀ a b,
      (membershipCell A.1 B.1 a b).card = (membershipCell A'.1 B'.1 a b).card := by
    intro a b
    cases a <;> cases b
    · change (Finset.univ \ (A.1 ∪ B.1)).card = (Finset.univ \ (A'.1 ∪ B'.1)).card
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_sdiff_of_subset (Finset.subset_univ _), hUnion]
    · change (B.1 \ A.1).card = (B'.1 \ A'.1).card
      rw [Finset.card_sdiff, Finset.card_sdiff, B.2, B'.2, hinter]
    · change (A.1 \ B.1).card = (A'.1 \ B'.1).card
      rw [Finset.card_sdiff, Finset.card_sdiff, A.2, A'.2,
        Finset.inter_comm B.1 A.1, Finset.inter_comm B'.1 A'.1, hinter]
    · exact hinter
  obtain ⟨σ, hσ⟩ := exists_color_preserving_perm
    (membershipColor A.1 B.1) (membershipColor A'.1 B'.1) (by
      rintro ⟨a, b⟩
      rw [card_colorFiber, card_colorFiber]
      exact hCells a b)
  have hA : ∀ x, x ∈ A.1 ↔ σ x ∈ A'.1 := by
    intro x
    have h := congrArg Prod.fst (hσ x)
    by_cases hx : x ∈ A.1 <;> by_cases hy : σ x ∈ A'.1 <;>
      simp [membershipColor, hx, hy] at h ⊢
  have hB : ∀ x, x ∈ B.1 ↔ σ x ∈ B'.1 := by
    intro x
    have h := congrArg Prod.snd (hσ x)
    by_cases hx : x ∈ B.1 <;> by_cases hy : σ x ∈ B'.1 <;>
      simp [membershipColor, hx, hy] at h ⊢
  have himage : ∀ C C' : Finset (Fin n),
      (∀ x, x ∈ C ↔ σ x ∈ C') → C.image σ = C' := by
    intro C C' hC
    ext y
    constructor
    · rintro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (hC x).mp hx
    · intro hy
      exact Finset.mem_image.mpr
        ⟨σ.symm y, (hC (σ.symm y)).mpr (by simpa using hy), by simp⟩
  refine ⟨σ, Subtype.ext (himage A.1 A'.1 hA), Subtype.ext (himage B.1 B'.1 hB)⟩

/-- The orbit-constant form is a consequence, not a hypothesis. -/
theorem entry_eq_of_intersection_card_eq {n s : ℕ} {M : SliceMatrix n s}
    (hM : CommutesWithWirePermutations M) (A B A' B' : Slice n s)
    (hinter : (A.1 ∩ B.1).card = (A'.1 ∩ B'.1).card) : M A B = M A' B' := by
  obtain ⟨σ, hA, hB⟩ := pair_orbit_transitive A B A' B' hinter
  simpa [hA, hB] using (entries_invariant hM σ A B).symm

theorem exists_intersection_profile {n s : ℕ} {M : SliceMatrix n s}
    (hM : CommutesWithWirePermutations M) :
    ∃ f : ℕ → ℂ, ∀ A B, M A B = f (A.1 ∩ B.1).card := by
  classical
  let f : ℕ → ℂ := fun k =>
    if h : ∃ p : Slice n s × Slice n s, (p.1.1 ∩ p.2.1).card = k then
      M (Classical.choose h).1 (Classical.choose h).2
    else 0
  refine ⟨f, ?_⟩
  intro A B
  have h : ∃ p : Slice n s × Slice n s, (p.1.1 ∩ p.2.1).card = (A.1 ∩ B.1).card :=
    ⟨(A, B), rfl⟩
  dsimp only [f]
  rw [dif_pos h]
  exact entry_eq_of_intersection_card_eq hM A B _ _ (Classical.choose_spec h).symm

/-! ## Incidence matrices and their literal binomial Gram entries -/

/-- Summing over all `s`-subsets containing the specified `j`-subset. -/
def incidence (n s j : ℕ) : Matrix (Slice n j) (Slice n s) ℂ :=
  fun J A => if J.1 ⊆ A.1 then 1 else 0

/-- The operator is given by the actual incidence matrix. -/
def incidenceMap (n s j : ℕ) : SliceVector n s →ₗ[ℂ] SliceVector n j where
  toFun v := (incidence n s j).mulVec v
  map_add' v w := by simp [Matrix.mulVec_add]
  map_smul' c v := by simp [Matrix.mulVec_smul]

/-- Transpose suffices since the incidence entries are real zeroes and ones. -/
def incidenceGram (n s j : ℕ) : SliceMatrix n s :=
  (incidence n s j).transpose * incidence n s j

/-- Convert a slice sum to a sum over the actual finite family inside `A`. -/
private theorem sum_slice_subsets {n j : ℕ} (A : Finset (Fin n))
    (F : Finset (Fin n) → ℂ) :
    (∑ J : Slice n j, if J.1 ⊆ A then F J.1 else 0) =
      ∑ J ∈ A.powersetCard j, F J := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun J _ => J.1) ?_ ?_ ?_ ?_
  · intro J hJ
    exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hJ).2, J.2⟩
  · intro J hJ K hK h
    exact Subtype.ext h
  · intro J hJ
    have hm := Finset.mem_powersetCard.mp hJ
    exact ⟨⟨J, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
  · intro J hJ
    rfl

/-- The incidence Gram coefficients are derived by counting common subsets. -/
theorem incidenceGram_apply (n s j : ℕ) (A B : Slice n s) :
    incidenceGram n s j A B = ((A.1 ∩ B.1).card.choose j : ℂ) := by
  classical
  have hsum : incidenceGram n s j A B =
      ∑ J : Slice n j, if J.1 ⊆ A.1 ∩ B.1 then (1 : ℂ) else 0 := by
    unfold incidenceGram
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro J hJ
    simp only [Matrix.transpose_apply, incidence]
    by_cases hA : J.1 ⊆ A.1 <;> by_cases hB : J.1 ⊆ B.1 <;>
      simp [hA, hB, Finset.subset_inter_iff]
  rw [hsum, sum_slice_subsets (A.1 ∩ B.1) (fun _ => (1 : ℂ))]
  simp [Finset.card_powersetCard]

/-- Equal-cardinality containment is equality, including the empty slice. -/
theorem incidence_self (n s : ℕ) : incidence n s s = 1 := by
  classical
  ext A B
  have hiff : A.1 ⊆ B.1 ↔ A = B := by
    constructor
    · intro h
      apply Subtype.ext
      exact Finset.eq_of_subset_of_card_le h (by rw [A.2, B.2])
    · rintro rfl
      exact fun _ hx => hx
  simp [incidence, Matrix.one_apply, hiff]

@[simp] theorem incidenceGram_top (n s : ℕ) : incidenceGram n s s = 1 := by
  simp [incidenceGram, incidence_self]

/-- Count the intermediate `k`-sets between a `j`-set and an `s`-set. -/
theorem incidence_comp (n s k j : ℕ) (hjk : j ≤ k) :
    incidence n k j * incidence n s k =
      ((s - j).choose (k - j) : ℂ) • incidence n s j := by
  classical
  ext J A
  rw [Matrix.mul_apply]
  have hsum : (∑ K : Slice n k, incidence n k j J K * incidence n s k K A) =
      ∑ K ∈ A.1.powersetCard k, if J.1 ⊆ K then (1 : ℂ) else 0 := by
    rw [← sum_slice_subsets]
    apply Finset.sum_congr rfl
    intro K hK
    by_cases h1 : J.1 ⊆ K.1 <;> by_cases h2 : K.1 ⊆ A.1 <;>
      simp [incidence, h1, h2]
  rw [hsum]
  change _ = ((s - j).choose (k - j) : ℂ) * (if J.1 ⊆ A.1 then 1 else 0)
  by_cases hJA : J.1 ⊆ A.1
  · rw [if_pos hJA, mul_one, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc := Finset.card_filter_powersetCard_subset J.1 A.1 k hJA
      (by simpa only [J.2] using hjk)
    rw [J.2, A.2] at hc
    exact_mod_cast hc
  · rw [if_neg hJA, mul_zero]
    apply Finset.sum_eq_zero
    intro K hK
    have hKA := (Finset.mem_powersetCard.mp hK).1
    have hJK : ¬ J.1 ⊆ K := fun h => hJA (h.trans hKA)
    simp [hJK]

/-- Incidence is unchanged by simultaneous physical wire renaming. -/
theorem incidence_permute {n s j : ℕ} (σ : Equiv.Perm (Fin n))
    (J : Slice n j) (A : Slice n s) :
    incidence n s j (slicePerm σ J) (slicePerm σ A) = incidence n s j J A := by
  change (if J.1.image σ ⊆ A.1.image σ then (1 : ℂ) else 0) =
    (if J.1 ⊆ A.1 then 1 else 0)
  simp only [Finset.image_subset_image_iff σ.injective]

/-- Exact intertwining of the actual incidence maps and coordinate actions. -/
theorem incidenceMap_permute {n s j : ℕ} (σ : Equiv.Perm (Fin n))
    (v : SliceVector n s) :
    incidenceMap n s j (fun A => v ((slicePerm σ).symm A)) =
      fun J => incidenceMap n s j v ((slicePerm σ).symm J) := by
  classical
  ext J
  change (∑ A : Slice n s, incidence n s j J A * v ((slicePerm σ).symm A)) =
    ∑ A : Slice n s, incidence n s j ((slicePerm σ).symm J) A * v A
  calc
    _ = ∑ A : Slice n s, incidence n s j J (slicePerm σ A) * v A := by
      symm
      simpa only [Equiv.symm_apply_apply] using
        Equiv.sum_comp (slicePerm (s := s) σ)
          (fun A => incidence n s j J A * v ((slicePerm σ).symm A))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A hA
      have h := incidence_permute σ ((slicePerm σ).symm J) A
      simpa only [Equiv.apply_symm_apply] using congrArg (fun z : ℂ => z * v A) h

/-! ## The genuine harmonic kernel -/

/-- At weight zero there is no negative slice: the downward map is zero. -/
def downward (n s : ℕ) : SliceVector n s →ₗ[ℂ] SliceVector n (s - 1) :=
  if s = 0 then 0 else incidenceMap n s (s - 1)

/-- This is a kernel of an explicit matrix, not an irreducibility predicate. -/
def harmonic (n s : ℕ) : Submodule ℂ (SliceVector n s) :=
  LinearMap.ker (downward n s)

@[simp] theorem harmonic_zero (n : ℕ) : harmonic n 0 = ⊤ := by
  simp [harmonic, downward]

/-- The kernel is invariant under the genuine coordinate permutation action. -/
theorem harmonic_permute {n s : ℕ} (σ : Equiv.Perm (Fin n))
    {v : SliceVector n s} (hv : v ∈ harmonic n s) :
    (fun A => v ((slicePerm σ).symm A)) ∈ harmonic n s := by
  by_cases hs : s = 0
  · subst s
    simp
  · have hDv : incidenceMap n s (s - 1) v = 0 := by
      simpa [harmonic, downward, hs] using hv
    change downward n s (fun A => v ((slicePerm σ).symm A)) = 0
    rw [downward, if_neg hs, incidenceMap_permute, hDv]
    rfl

theorem harmonic_permute_iff {n s : ℕ} (σ : Equiv.Perm (Fin n))
    (v : SliceVector n s) :
    (fun A => v ((slicePerm σ).symm A)) ∈ harmonic n s ↔ v ∈ harmonic n s := by
  constructor
  · intro hv
    have h := harmonic_permute σ.symm hv
    change (fun A => v ((slicePerm σ).symm (slicePerm σ A))) ∈ harmonic n s at h
    simpa only [Equiv.symm_apply_apply] using h
  · exact harmonic_permute σ

/-- All lower incidence sums vanish on `ker D`. A single intermediate-set
count suffices; repeated downward operators and factorial cancellation are
not needed. -/
theorem incidenceMap_eq_zero_of_mem_harmonic {n s j : ℕ} (hjs : j < s)
    {v : SliceVector n s} (hv : v ∈ harmonic n s) : incidenceMap n s j v = 0 := by
  classical
  have hs : s ≠ 0 := by omega
  have hDv : (incidence n s (s - 1)).mulVec v = 0 := by
    simpa [harmonic, downward, hs, incidenceMap] using hv
  have hcomp := incidence_comp n s (s - 1) j (by omega)
  have hzero := congrArg (fun M : Matrix (Slice n j) (Slice n s) ℂ => M.mulVec v) hcomp
  rw [← Matrix.mulVec_mulVec, hDv, Matrix.mulVec_zero, Matrix.smul_mulVec] at hzero
  have hnonzero : ((s - j).choose (s - 1 - j) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega : s - 1 - j ≤ s - j)))
  ext J
  have hJ := congrFun hzero J
  change 0 = ((s - j).choose (s - 1 - j) : ℂ) * incidenceMap n s j v J at hJ
  exact (mul_eq_zero.mp hJ.symm).resolve_left hnonzero

/-- Consequently every lower incidence Gram matrix annihilates the top
harmonic space. -/
theorem incidenceGram_mulVec_eq_zero {n s j : ℕ} (hjs : j < s)
    {v : SliceVector n s} (hv : v ∈ harmonic n s) :
    (incidenceGram n s j).mulVec v = 0 := by
  have h := incidenceMap_eq_zero_of_mem_harmonic hjs hv
  change (incidence n s j).mulVec v = 0 at h
  rw [incidenceGram, ← Matrix.mulVec_mulVec, h]
  simp

/-! ## Finite triangular binomial inversion and the scalar theorem -/

/-- Triangular binomial interpolation on `0, …, s`, proved without an
inverse-matrix assumption or an assumed commutant basis. -/
theorem exists_binomial_expansion (f : ℕ → ℂ) (s : ℕ) :
    ∃ c : ℕ → ℂ, ∀ k, k ≤ s →
      f k = ∑ j ∈ Finset.range (s + 1), c j * (k.choose j : ℂ) := by
  induction s with
  | zero =>
      refine ⟨fun _ => f 0, ?_⟩
      intro k hk
      have hk0 : k = 0 := by omega
      subst k
      simp
  | succ s ih =>
      obtain ⟨c, hc⟩ := ih
      let d : ℕ → ℂ := fun j =>
        if j = s + 1 then f (s + 1) -
          ∑ i ∈ Finset.range (s + 1), c i * ((s + 1).choose i : ℂ)
        else c j
      refine ⟨d, ?_⟩
      intro k hk
      rw [Finset.sum_range_succ]
      have hlower : (∑ j ∈ Finset.range (s + 1), d j * (k.choose j : ℂ)) =
          ∑ j ∈ Finset.range (s + 1), c j * (k.choose j : ℂ) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hne : j ≠ s + 1 := by have := Finset.mem_range.mp hj; omega
        simp [d, hne]
      rw [hlower]
      by_cases hks : k = s + 1
      · subst k
        simp only [d, if_pos rfl, Nat.choose_self, Nat.cast_one, mul_one]
        ring
      · have hks' : k < s + 1 := by omega
        rw [Nat.choose_eq_zero_of_lt hks']
        simpa using hc k (by omega)

/-- Actual commuting matrices are finite linear combinations of the actual
incidence Gram matrices. -/
theorem exists_incidenceGram_expansion {n s : ℕ} {M : SliceMatrix n s}
    (hM : CommutesWithWirePermutations M) :
    ∃ c : ℕ → ℂ, M = ∑ j ∈ Finset.range (s + 1), c j • incidenceGram n s j := by
  obtain ⟨f, hf⟩ := exists_intersection_profile hM
  obtain ⟨c, hc⟩ := exists_binomial_expansion f s
  refine ⟨c, ?_⟩
  ext A B
  rw [hf]
  have hcard : (A.1 ∩ B.1).card ≤ s := by
    simpa only [A.2] using Finset.card_le_card (Finset.inter_subset_left : A.1 ∩ B.1 ⊆ A.1)
  rw [hc _ hcard]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, incidenceGram_apply]

/-- Every matrix commuting with all actual physical permutations acts by
one scalar on `ker D`. The scalar is derived from its entries. -/
theorem scalar_on_harmonic {n s : ℕ} {M : SliceMatrix n s}
    (hM : CommutesWithWirePermutations M) :
    ∃ c : ℂ, ∀ v ∈ harmonic n s, M.mulVec v = c • v := by
  classical
  obtain ⟨c, hc⟩ := exists_incidenceGram_expansion hM
  refine ⟨c s, ?_⟩
  intro v hv
  ext A
  have haction : M.mulVec v A =
      ∑ j ∈ Finset.range (s + 1), c j * ((incidenceGram n s j).mulVec v A) := by
    rw [hc]
    rw [Matrix.sum_mulVec]
    simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [haction, Finset.sum_range_succ]
  have hlower : (∑ j ∈ Finset.range s,
      c j * ((incidenceGram n s j).mulVec v A)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [incidenceGram_mulVec_eq_zero (Finset.mem_range.mp hj) hv]
    simp
  rw [hlower, incidenceGram_top]
  simp

end

end AdditiveDichotomyRebuild.HarmonicSliceScalars
