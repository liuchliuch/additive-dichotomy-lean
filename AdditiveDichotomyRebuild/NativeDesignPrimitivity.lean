import AdditiveDichotomyRebuild.NativeDesignTensorIndecomposability

/-! # Primitivity from the actual finite fourth moment

A label function partitions the actual orthonormal coordinate basis into
orthogonal subspaces. We express block permutation by the literal matrix
maps on those subspaces. Its same-block selector is proved to belong to the
actual tensor-square commutant. Explicit entries and rank-one minors exclude
that selector from the unitary and bilinear-form commutant spans whenever
the partition is nontrivial. Unitary coordinate changes are handled below
using actual conjugated representations and transported tensor forms.
-/

namespace AdditiveDichotomyRebuild.NativeDesignPrimitivity

open DesignCommutantGenerators FiniteMomentCommutant NativeDesignTensorIndecomposability
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- The actual coordinate subspace of one orthogonal block. Empty labels
are allowed and are harmless; nontriviality concerns occupied blocks. -/
def blockSpace (label : ι → β) (b : β) : Submodule ℂ (ι → ℂ) where
  carrier := {v | ∀ i, label i ≠ b → v i = 0}
  zero_mem' := by simp
  add_mem' hx hy := by intro i hi; simp [hx i hi, hy i hi]
  smul_mem' c v hv := by intro i hi; simp [hv i hi]

/-- Actual matrix action on each coordinate block, for a specified permutation. -/
def MapsBlocks (U : Matrix ι ι ℂ) (label : ι → β) (σ : Equiv.Perm β) : Prop :=
  ∀ b : β, ∀ v ∈ blockSpace label b, U.mulVec v ∈ blockSpace label (σ b)

theorem mapsBlocks_iff_support (U : Matrix ι ι ℂ) (label : ι → β)
    (σ : Equiv.Perm β) :
    MapsBlocks U label σ ↔ ∀ i j, label i ≠ σ (label j) → U i j = 0 := by
  constructor
  · intro h i j hij
    have hv : Pi.single j (1 : ℂ) ∈ blockSpace label (label j) := by
      intro k hk
      have hkj : k ≠ j := by intro hkj; subst k; exact hk rfl
      simp [Pi.single_apply, hkj]
    have he := h (label j) (Pi.single j 1) hv i hij
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using he
  · intro h b v hv i hi
    change ∑ j, U i j * v j = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : label j = b
    · have he : label i ≠ σ (label j) := by simpa [hj] using hi
      rw [h i j he, zero_mul]
    · rw [hv j hj, mul_zero]

/-- Equality of the two block labels, as an actual diagonal projector on
ordered pairs of coordinate basis vectors. -/
def blockSelector (label : ι → β) : PairMatrix ι :=
  Matrix.diagonal (fun p => if label p.1 = label p.2 then 1 else 0)

@[simp] theorem blockSelector_apply (label : ι → β) (p q : ι × ι) :
    blockSelector label p q = if p = q then (if label p.1 = label p.2 then 1 else 0) else 0 := by
  simp [blockSelector, Matrix.diagonal_apply]

/-- Block permutation, rather than any commutant premise, proves that the
same-block projector commutes with the actual tensor square. -/
theorem blockSelector_commutes (U : Matrix ι ι ℂ) (label : ι → β)
    (σ : Equiv.Perm β) (hU : MapsBlocks U label σ) :
    blockSelector label * tensorSquareMatrix U = tensorSquareMatrix U * blockSelector label := by
  have hs := (mapsBlocks_iff_support U label σ).mp hU
  ext p q
  simp only [blockSelector, Matrix.diagonal_mul, Matrix.mul_diagonal, tensorSquareMatrix]
  by_cases h₁ : label p.1 = σ (label q.1)
  · by_cases h₂ : label p.2 = σ (label q.2)
    · have he : label p.1 = label p.2 ↔ label q.1 = label q.2 := by
        rw [h₁, h₂]
        exact σ.injective.eq_iff
      by_cases hq : label q.1 = label q.2
      · simp [hq, he.mpr hq]
      · have hp := mt he.mp hq
        simp [hq, hp]
    · rw [hs _ _ h₂]
      simp
  · rw [hs _ _ h₁]
    simp

theorem blockSelector_mem_pairCommutant {G : Type*}
    (ρ : G → Matrix ι ι ℂ) (label : ι → β)
    (hblocks : ∀ g, ∃ σ : Equiv.Perm β, MapsBlocks (ρ g) label σ) :
    blockSelector label ∈ pairCommutant ρ := by
  intro g
  obtain ⟨σ, hσ⟩ := hblocks g
  exact blockSelector_commutes (ρ g) label σ hσ

/-- A nontrivial block selector is never in the identity/full-flip span. -/
theorem blockSelector_not_mem_unitarySpan (label : ι → β)
    (hsplit : ∃ i j, label i ≠ label j) : blockSelector label ∉ unitarySpan := by
  intro h
  obtain ⟨i, j, hij⟩ := hsplit
  have hne : i ≠ j := by intro he; exact hij (congrArg label he)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  have hh : c 0 • (1 : PairMatrix ι) + c 1 • flipMatrix = blockSelector label := by
    simpa [unitaryGenerators, Fin.sum_univ_two] using hc
  have hzero : c 0 = 0 := by
    simpa [Matrix.one_apply, flipMatrix, blockSelector_apply, Prod.ext_iff,
      hne, hne.symm, hij, hij.symm, smul_eq_mul] using
      congrArg (fun M : PairMatrix ι => M (i, j) (i, j)) hh
  have hflip : c 1 = 0 := by
    simpa [Matrix.one_apply, flipMatrix, blockSelector_apply, Prod.ext_iff,
      hne, hne.symm, smul_eq_mul] using
      congrArg (fun M : PairMatrix ι => M (i, j) (j, i)) hh
  have hdiag := congrArg (fun M : PairMatrix ι => M (i, i) (i, i)) hh
  simp [hzero, hflip, blockSelector_apply] at hdiag

/-- Three distinct physical coordinates force the flip coefficient in any
selector-plus-rank-one relation to vanish. No form convention is needed. -/
theorem selector_relation_flip_coefficient (label : ι → β)
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (v : PairVector ι) (x y z : ℂ)
    (h : x • (1 : PairMatrix ι) + y • flipMatrix + z • contraction v = blockSelector label) :
    y = 0 := by
  have h₁ : z * contraction v (i, j) (j, i) = -y := by
    have he := congrArg (fun M : PairMatrix ι => M (i, j) (j, i)) h
    simp [Matrix.one_apply, flipMatrix, blockSelector_apply, Prod.ext_iff,
      hij, hij.symm, smul_eq_mul] at he
    linear_combination he
  have h₂ : z * contraction v (i, k) (k, i) = -y := by
    have he := congrArg (fun M : PairMatrix ι => M (i, k) (k, i)) h
    simp [Matrix.one_apply, flipMatrix, blockSelector_apply, Prod.ext_iff,
      hik, hik.symm, smul_eq_mul] at he
    linear_combination he
  have h₃ : z * contraction v (i, j) (k, i) = 0 := by
    simpa [Matrix.one_apply, flipMatrix, blockSelector_apply, Prod.ext_iff,
      hij, hij.symm, hik, hik.symm, hjk, hjk.symm, smul_eq_mul] using
      congrArg (fun M : PairMatrix ι => M (i, j) (k, i)) h
  have h₄ : z * contraction v (i, k) (j, i) = 0 := by
    simpa [Matrix.one_apply, flipMatrix, blockSelector_apply, Prod.ext_iff,
      hij, hij.symm, hik, hik.symm, hjk, hjk.symm, smul_eq_mul] using
      congrArg (fun M : PairMatrix ι => M (i, k) (j, i)) h
  have he := scaled_contraction_minor z v (i, j) (i, k) (j, i) (k, i)
  rw [h₁, h₂, h₃, h₄] at he
  have hy : y * y = 0 := by simpa using he
  exact (mul_self_eq_zero.mp hy)

/-- In dimension at least three, the extra rank-one form contraction cannot
supply the nontrivial same-block selector either. -/
theorem blockSelector_not_mem_formSpan (label : ι → β)
    (hd : 3 ≤ Fintype.card ι) (hsplit : ∃ i j, label i ≠ label j)
    (v : PairVector ι) : blockSelector label ∉ formSpan v := by
  intro h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  have hh : c 0 • (1 : PairMatrix ι) + c 1 • flipMatrix +
      c 2 • contraction v = blockSelector label := by
    simpa [formGenerators, Fin.sum_univ_three, add_assoc] using hc
  let e := indexEmbedding (ι := ι) 3 hd
  have he (a b : Fin 3) (hab : a ≠ b) : e a ≠ e b := fun h => hab (e.injective h)
  have hy : c 1 = 0 := selector_relation_flip_coefficient label (e 0) (e 1) (e 2)
    (he _ _ (by decide)) (he _ _ (by decide)) (he _ _ (by decide)) v (c 0) (c 1) (c 2) hh
  rw [hy, zero_smul, add_zero] at hh
  obtain ⟨i, j, hij⟩ := hsplit
  have hne : i ≠ j := fun h => hij (congrArg label h)
  have hdiag (a : ι) : c 2 * contraction v (a, a) (a, a) = 1 - c 0 := by
    have h := congrArg (fun M : PairMatrix ι => M (a, a) (a, a)) hh
    simp [Matrix.one_apply, blockSelector_apply, smul_eq_mul] at h
    linear_combination h
  have ho₁ : c 2 * contraction v (i, i) (j, j) = 0 := by
    simpa [Matrix.one_apply, blockSelector_apply, Prod.ext_iff, hne, hne.symm,
      smul_eq_mul] using congrArg (fun M : PairMatrix ι => M (i, i) (j, j)) hh
  have ho₂ : c 2 * contraction v (j, j) (i, i) = 0 := by
    simpa [Matrix.one_apply, blockSelector_apply, Prod.ext_iff, hne, hne.symm,
      smul_eq_mul] using congrArg (fun M : PairMatrix ι => M (j, j) (i, i)) hh
  have hminor := scaled_contraction_minor (c 2) v (i, i) (j, j) (i, i) (j, j)
  rw [hdiag, hdiag, ho₁, ho₂] at hminor
  have hx : c 0 = 1 := by
    have hz : (1 - c 0) * (1 - c 0) = 0 := by simpa using hminor
    exact (sub_eq_zero.mp (mul_self_eq_zero.mp hz)).symm
  rw [hx, one_smul] at hh
  have hp : c 2 * contraction v (i, j) (i, j) = -1 := by
    have h := congrArg (fun M : PairMatrix ι => M (i, j) (i, j)) hh
    simp [Matrix.one_apply, blockSelector_apply, hij, smul_eq_mul] at h
    linear_combination h
  have hq : c 2 * contraction v (j, i) (j, i) = -1 := by
    have h := congrArg (fun M : PairMatrix ι => M (j, i) (j, i)) hh
    simp [Matrix.one_apply, blockSelector_apply, hij.symm, smul_eq_mul] at h
    linear_combination h
  have hpq : c 2 * contraction v (i, j) (j, i) = 0 := by
    simpa [Matrix.one_apply, blockSelector_apply, Prod.ext_iff, hne, hne.symm,
      smul_eq_mul] using congrArg (fun M : PairMatrix ι => M (i, j) (j, i)) hh
  have hqp : c 2 * contraction v (j, i) (i, j) = 0 := by
    simpa [Matrix.one_apply, blockSelector_apply, Prod.ext_iff, hne, hne.symm,
      smul_eq_mul] using congrArg (fun M : PairMatrix ι => M (j, i) (i, j)) hh
  have hminor' := scaled_contraction_minor (c 2) v (i, j) (j, i) (i, j) (j, i)
  rw [hp, hq, hpq, hqp] at hminor'
  norm_num at hminor'

/-- A concrete partition of the actual orthonormal coordinate basis, whose
subspaces are permuted by every represented group element. -/
def HasBlockSystem {G : Type*} (ρ : G → Matrix ι ι ℂ) (label : ι → β) : Prop :=
  (∃ i j, label i ≠ label j) ∧
    ∀ g, ∃ σ : Equiv.Perm β, MapsBlocks (ρ g) label σ

theorem unitarySpan_no_block_system {G : Type*} (ρ : G → Matrix ι ι ℂ)
    (hC : pairCommutant ρ = unitarySpan) (label : ι → β) : ¬ HasBlockSystem ρ label := by
  rintro ⟨hsplit, hblocks⟩
  have h := blockSelector_mem_pairCommutant ρ label hblocks
  rw [hC] at h
  exact blockSelector_not_mem_unitarySpan label hsplit h

theorem formSpan_no_block_system {G : Type*} (ρ : G → Matrix ι ι ℂ)
    (hd : 3 ≤ Fintype.card ι) (v : PairVector ι)
    (hC : pairCommutant ρ = formSpan v) (label : ι → β) : ¬ HasBlockSystem ρ label := by
  rintro ⟨hsplit, hblocks⟩
  have h := blockSelector_mem_pairCommutant ρ label hblocks
  rw [hC] at h
  exact blockSelector_not_mem_formSpan label hd hsplit v h

/-- Moment two forces primitivity of the actual represented matrices. -/
theorem moment_two_no_block_system {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (matrixValue ρ) = 2) (label : ι → β) :
    ¬ HasBlockSystem (matrixValue ρ) label :=
  unitarySpan_no_block_system _ (pairCommutant_eq_unitarySpan_of_moment_two ρ hρ hd hm) label

/-- The actual form-preserving moment-three condition also forces primitivity. -/
theorem moment_three_no_block_system {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, matrixValue ρ g * B * (matrixValue ρ g).transpose = B)
    (hm : FiniteMoment.fourthMoment (matrixValue ρ) = 3) (label : ι → β) :
    ¬ HasBlockSystem (matrixValue ρ) label :=
  formSpan_no_block_system _ hd (vec B)
    (pairCommutant_eq_formSpan_of_moment_three ρ hρ hd B hBn hB hm) label

/-- No unitary coordinate change admits a nontrivial orthogonal block system.
The fourth moment of the actual conjugated representation is derived. -/
theorem moment_two_primitive {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (W : Matrix.unitaryGroup ι ℂ) (label : ι → β) :
    ¬ HasBlockSystem (fun g => W.val * (ρ g).val * (W⁻¹).val) label := by
  exact moment_two_no_block_system (unitaryUnits (unitaryConjugate ρ W))
    (unitaryUnits_isUnitary _) hd ((unitaryConjugate_moment ρ W).trans hm) label

/-- Form and moment transport are internal, so this is the corresponding
primitivity endpoint in every unitary coordinate system for the form branch. -/
theorem moment_three_primitive {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 3 ≤ Fintype.card ι)
    (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (W : Matrix.unitaryGroup ι ℂ) (label : ι → β) :
    ¬ HasBlockSystem (fun g => W.val * (ρ g).val * (W⁻¹).val) label := by
  exact moment_three_no_block_system (unitaryUnits (unitaryConjugate ρ W))
    (unitaryUnits_isUnitary _) hd (conjugateTensorForm W B)
    (conjugateTensorForm_ne_zero W B hBn) (unitaryConjugate_preserves_form ρ W B hB)
    ((unitaryConjugate_moment ρ W).trans hm) label

end
end AdditiveDichotomyRebuild.NativeDesignPrimitivity
