import AdditiveDichotomyRebuild.DesignCommutantGenerators

/-! # Tensor indecomposability forced by the actual fourth moment

An actual product decomposition of every represented matrix supplies an
extra partial flip in the tensor-square commutant. A literal two-by-two
minor proves that this partial flip cannot be a linear combination of the
identity, the full flip, and any rank-one form contraction. Both moment-two
and form-preserving moment-three representations are therefore excluded
from every nontrivial product decomposition. No primitivity or tensor
indecomposability premise is used.
-/

namespace AdditiveDichotomyRebuild.NativeDesignTensorIndecomposability

open DesignCommutantGenerators FiniteMomentCommutant
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Swap only the I coordinates of the two tensor copies. -/
def partialSwap (p : (I × J) × (I × J)) : (I × J) × (I × J) :=
  ((p.2.1, p.1.2), (p.1.1, p.2.2))

@[simp] theorem partialSwap_involutive (p : (I × J) × (I × J)) :
    partialSwap (partialSwap p) = p := by cases p; rfl

def partialSwapEquiv : ((I × J) × (I × J)) ≃ ((I × J) × (I × J)) where
  toFun := partialSwap
  invFun := partialSwap
  left_inv := partialSwap_involutive
  right_inv := partialSwap_involutive

/-- The actual permutation matrix of the partial tensor-factor flip. -/
def partialFlip : PairMatrix (I × J) :=
  fun p q => if partialSwap p = q then 1 else 0

@[simp] theorem partialFlip_mul_apply (A : PairMatrix (I × J)) (p q) :
    ((partialFlip : PairMatrix (I × J)) * A) p q = A (partialSwap p) q := by
  simp [Matrix.mul_apply, partialFlip, ite_mul]

@[simp] theorem mul_partialFlip_apply (A : PairMatrix (I × J)) (p q) :
    (A * (partialFlip : PairMatrix (I × J))) p q = A p (partialSwap q) := by
  have he (r) : partialSwap r = q ↔ r = partialSwap q := by
    constructor <;> intro h
    · simpa using congrArg partialSwap h
    · rw [h, partialSwap_involutive]
  simp [Matrix.mul_apply, partialFlip, he, mul_ite]

/-- Pointwise product matrices commute with the constructed partial flip.
The factors need not themselves be supplied as coherent representations. -/
theorem partialFlip_commutes_product (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    (partialFlip : PairMatrix (I × J)) * tensorSquareMatrix (A ⊗ₖ B) =
      tensorSquareMatrix (A ⊗ₖ B) * (partialFlip : PairMatrix (I × J)) := by
  ext p q
  simp only [partialFlip_mul_apply, mul_partialFlip_apply, tensorSquareMatrix,
    Matrix.kroneckerMap_apply, partialSwap]
  ring

theorem partialFlip_mem_pairCommutant {G : Type*} (ρ : G → Matrix (I × J) (I × J) ℂ)
    (hprod : ∀ g, ∃ A : Matrix I I ℂ, ∃ B : Matrix J J ℂ, ρ g = A ⊗ₖ B) :
    partialFlip ∈ pairCommutant ρ := by
  intro g
  obtain ⟨A, B, h⟩ := hprod g
  rw [h]
  exact partialFlip_commutes_product A B

/-- A two-by-two minor consisting of off-diagonal partial-flip entries is
identity. Every scaled rank-one contraction has zero determinant there. -/
theorem partialFlip_ne_identity_flip_contraction
    (i₀ i₁ : I) (hi : i₀ ≠ i₁) (j₀ j₁ : J) (hj : j₀ ≠ j₁)
    (v : PairVector (I × J)) (x y z : ℂ) :
    partialFlip ≠ x • (1 : PairMatrix (I × J)) + y • flipMatrix + z • contraction v := by
  intro h
  let p : (I × J) × (I × J) := ((i₀, j₀), (i₁, j₁))
  let q : (I × J) × (I × J) := ((i₁, j₁), (i₀, j₀))
  let r : (I × J) × (I × J) := ((i₁, j₀), (i₀, j₁))
  let t : (I × J) × (I × J) := ((i₀, j₁), (i₁, j₀))
  have hpr : z * contraction v p r = 1 := by
    simpa [p, r, partialFlip, partialSwap, Matrix.one_apply, flipMatrix,
      Prod.ext_iff, hi, hi.symm, hj, hj.symm, smul_eq_mul] using
      congrArg (fun M : PairMatrix (I × J) => M p r) h.symm
  have hqt : z * contraction v q t = 1 := by
    simpa [q, t, partialFlip, partialSwap, Matrix.one_apply, flipMatrix,
      Prod.ext_iff, hi, hi.symm, hj, hj.symm, smul_eq_mul] using
      congrArg (fun M : PairMatrix (I × J) => M q t) h.symm
  have hpt : z * contraction v p t = 0 := by
    simpa [p, t, partialFlip, partialSwap, Matrix.one_apply, flipMatrix,
      Prod.ext_iff, hi, hi.symm, hj, hj.symm, smul_eq_mul] using
      congrArg (fun M : PairMatrix (I × J) => M p t) h.symm
  have hqr : z * contraction v q r = 0 := by
    simpa [q, r, partialFlip, partialSwap, Matrix.one_apply, flipMatrix,
      Prod.ext_iff, hi, hi.symm, hj, hj.symm, smul_eq_mul] using
      congrArg (fun M : PairMatrix (I × J) => M q r) h.symm
  have he := scaled_contraction_minor z v p q r t
  rw [hpr, hqt, hpt, hqr] at he
  norm_num at he

variable [Nontrivial I] [Nontrivial J]

theorem partialFlip_not_mem_formSpan (v : PairVector (I × J)) :
    partialFlip ∉ formSpan v := by
  intro h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne I
  obtain ⟨j₀, j₁, hj⟩ := exists_pair_ne J
  apply partialFlip_ne_identity_flip_contraction i₀ i₁ hi j₀ j₁ hj v (c 0) (c 1) (c 2)
  simpa [formGenerators, Fin.sum_univ_three, add_assoc] using hc.symm

theorem partialFlip_not_mem_unitarySpan :
    (partialFlip : PairMatrix (I × J)) ∉ unitarySpan := by
  intro h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne I
  obtain ⟨j₀, j₁, hj⟩ := exists_pair_ne J
  apply partialFlip_ne_identity_flip_contraction i₀ i₁ hi j₀ j₁ hj 0 (c 0) (c 1) 0
  simpa [unitaryGenerators, Fin.sum_univ_two] using hc.symm

/-- Every actual matrix family with the two-generator commutant has a
member that cannot be a product across this nontrivial tensor splitting. -/
theorem not_all_products_of_unitarySpan {G : Type*}
    (ρ : G → Matrix (I × J) (I × J) ℂ)
    (hC : pairCommutant ρ = unitarySpan) :
    ¬ ∀ g, ∃ A : Matrix I I ℂ, ∃ B : Matrix J J ℂ, ρ g = A ⊗ₖ B := by
  intro hprod
  have h := partialFlip_mem_pairCommutant ρ hprod
  rw [hC] at h
  exact partialFlip_not_mem_unitarySpan h

/-- The form branch is excluded by the same actual minor, with no
normalization, symmetry or nonzero premise on the contraction vector. -/
theorem not_all_products_of_formSpan {G : Type*}
    (ρ : G → Matrix (I × J) (I × J) ℂ) (v : PairVector (I × J))
    (hC : pairCommutant ρ = formSpan v) :
    ¬ ∀ g, ∃ A : Matrix I I ℂ, ∃ B : Matrix J J ℂ, ρ g = A ⊗ₖ B := by
  intro hprod
  have h := partialFlip_mem_pairCommutant ρ hprod
  rw [hC] at h
  exact partialFlip_not_mem_formSpan v h

private theorem product_dimension : 4 ≤ Fintype.card (I × J) := by
  have hi : 2 ≤ Fintype.card I := Fintype.one_lt_card
  have hj : 2 ≤ Fintype.card J := Fintype.one_lt_card
  rw [Fintype.card_prod]
  nlinarith

/-- Finite actual fourth moment two alone (with unitary representation)
forces tensor indecomposability; no commutant equality is a hypothesis. -/
theorem moment_two_not_all_products {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (Matrix (I × J) (I × J) ℂ)ˣ) (hρ : IsUnitary ρ)
    (hm : FiniteMoment.fourthMoment (matrixValue ρ) = 2) :
    ¬ ∀ g, ∃ A : Matrix I I ℂ, ∃ B : Matrix J J ℂ, matrixValue ρ g = A ⊗ₖ B := by
  apply not_all_products_of_unitarySpan
  exact pairCommutant_eq_unitarySpan_of_moment_two ρ hρ
    (by have h := product_dimension (I := I) (J := J); omega) hm

/-- The exact form-preserving fourth-moment-three condition likewise
forces tensor indecomposability for the actual represented matrices. -/
theorem moment_three_not_all_products {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (Matrix (I × J) (I × J) ℂ)ˣ) (hρ : IsUnitary ρ)
    (B : Matrix (I × J) (I × J) ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, matrixValue ρ g * B * (matrixValue ρ g).transpose = B)
    (hm : FiniteMoment.fourthMoment (matrixValue ρ) = 3) :
    ¬ ∀ g, ∃ A : Matrix I I ℂ, ∃ C : Matrix J J ℂ, matrixValue ρ g = A ⊗ₖ C := by
  apply not_all_products_of_formSpan (matrixValue ρ) (vec B)
  exact pairCommutant_eq_formSpan_of_moment_three ρ hρ
    (by have h := product_dimension (I := I) (J := J); omega) B hBn hB hm

/-! The source representation may be conjugated into any proposed tensor
coordinates. The following adapters perform that conjugation on the actual
unitary matrices, transporting the moment and the preserved tensor form. -/

section UnitaryCoordinates
variable {G K : Type*} [Group G] [Fintype G] [Fintype K] [DecidableEq K]

/-- The actual matrix-units representation underlying a unitary representation. -/
def unitaryUnits (ρ : G →* Matrix.unitaryGroup K ℂ) :
    G →* (Matrix K K ℂ)ˣ := Unitary.toUnits.comp ρ

theorem unitaryUnits_isUnitary (ρ : G →* Matrix.unitaryGroup K ℂ) :
    IsUnitary (unitaryUnits ρ) := fun g => (ρ g).property.1

/-- Actual change of unitary coordinates, not a tensor-decomposition premise. -/
def unitaryConjugate (ρ : G →* Matrix.unitaryGroup K ℂ)
    (W : Matrix.unitaryGroup K ℂ) : G →* Matrix.unitaryGroup K ℂ :=
  (MulAut.conj W).toMonoidHom.comp ρ

@[simp] theorem unitaryConjugate_matrix (ρ : G →* Matrix.unitaryGroup K ℂ)
    (W : Matrix.unitaryGroup K ℂ) (g : G) :
    (unitaryConjugate ρ W g).val = W.val * (ρ g).val * (W⁻¹).val := rfl

theorem unitaryConjugate_moment (ρ : G →* Matrix.unitaryGroup K ℂ)
    (W : Matrix.unitaryGroup K ℂ) :
    FiniteMoment.fourthMoment (fun g => (unitaryConjugate ρ W g).val) =
      FiniteMoment.fourthMoment (fun g => (ρ g).val) := by
  unfold FiniteMoment.fourthMoment
  apply FiniteMoment.finiteMean_congr
  intro g
  have h := Matrix.trace_units_conj (Unitary.toUnits W) (ρ g).val
  change Matrix.trace (W.val * (ρ g).val * (W⁻¹).val) = Matrix.trace (ρ g).val at h
  change ‖Matrix.trace (unitaryConjugate ρ W g).val‖ ^ 4 = ‖Matrix.trace (ρ g).val‖ ^ 4
  rw [unitaryConjugate_matrix, h]

/-- The tensor-form matrix transforms by the actual congruence W B Wᵀ. -/
def conjugateTensorForm (W : Matrix.unitaryGroup K ℂ) (B : Matrix K K ℂ) :
    Matrix K K ℂ := W.val * B * W.val.transpose

theorem conjugateTensorForm_ne_zero (W : Matrix.unitaryGroup K ℂ)
    (B : Matrix K K ℂ) (hB : B ≠ 0) : conjugateTensorForm W B ≠ 0 := by
  intro h
  have hi : (W⁻¹).val * W.val = 1 := by
    change ((W⁻¹ * W : Matrix.unitaryGroup K ℂ) : Matrix K K ℂ) = 1
    simp
  have hit : W.val.transpose * (W⁻¹).val.transpose = 1 := by
    rw [← Matrix.transpose_mul, hi, Matrix.transpose_one]
  have he := congrArg (fun M : Matrix K K ℂ =>
    (W⁻¹).val * M * (W⁻¹).val.transpose) h
  apply hB
  change (W⁻¹).val * (W.val * B * W.val.transpose) * (W⁻¹).val.transpose = _ at he
  calc
    B = ((W⁻¹).val * W.val) * B * (W.val.transpose * (W⁻¹).val.transpose) := by
      rw [hi, hit, one_mul, mul_one]
    _ = (W⁻¹).val * (W.val * B * W.val.transpose) * (W⁻¹).val.transpose := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by simpa using he

theorem unitaryConjugate_preserves_form (ρ : G →* Matrix.unitaryGroup K ℂ)
    (W : Matrix.unitaryGroup K ℂ) (B : Matrix K K ℂ)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B) :
    ∀ g, (unitaryConjugate ρ W g).val * conjugateTensorForm W B *
      (unitaryConjugate ρ W g).val.transpose = conjugateTensorForm W B := by
  intro g
  have hi : (W⁻¹).val * W.val = 1 := by
    change ((W⁻¹ * W : Matrix.unitaryGroup K ℂ) : Matrix K K ℂ) = 1
    simp
  have hit : W.val.transpose * (W⁻¹).val.transpose = 1 := by
    rw [← Matrix.transpose_mul, hi, Matrix.transpose_one]
  rw [unitaryConjugate_matrix, conjugateTensorForm]
  simp only [Matrix.transpose_mul]
  calc
    _ = W.val * (ρ g).val * ((W⁻¹).val * W.val) * B *
        (W.val.transpose * (W⁻¹).val.transpose) * (ρ g).val.transpose * W.val.transpose := by
          simp only [Matrix.mul_assoc]
    _ = W.val * ((ρ g).val * B * (ρ g).val.transpose) * W.val.transpose := by
      rw [hi, hit]
      simp only [mul_one, Matrix.mul_assoc]
    _ = _ := by rw [hB]

end UnitaryCoordinates

/-- No unitary change of basis can make all members of an actual finite
unitary moment-two representation product matrices across I and J. -/
theorem moment_two_tensor_indecomposable {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Matrix.unitaryGroup (I × J) ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (W : Matrix.unitaryGroup (I × J) ℂ) :
    ¬ ∀ g, ∃ A : Matrix I I ℂ, ∃ B : Matrix J J ℂ,
      W.val * (ρ g).val * (W⁻¹).val = A ⊗ₖ B := by
  have hm' : FiniteMoment.fourthMoment
      (matrixValue (unitaryUnits (unitaryConjugate ρ W))) = 2 :=
    (unitaryConjugate_moment ρ W).trans hm
  exact moment_two_not_all_products (unitaryUnits (unitaryConjugate ρ W))
    (unitaryUnits_isUnitary _) hm'

/-- The form-preserving moment-three branch is tensor indecomposable in
all actual unitary coordinates, with the form transported internally. -/
theorem moment_three_tensor_indecomposable {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Matrix.unitaryGroup (I × J) ℂ)
    (B : Matrix (I × J) (I × J) ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (W : Matrix.unitaryGroup (I × J) ℂ) :
    ¬ ∀ g, ∃ A : Matrix I I ℂ, ∃ C : Matrix J J ℂ,
      W.val * (ρ g).val * (W⁻¹).val = A ⊗ₖ C := by
  have hm' : FiniteMoment.fourthMoment
      (matrixValue (unitaryUnits (unitaryConjugate ρ W))) = 3 :=
    (unitaryConjugate_moment ρ W).trans hm
  exact moment_three_not_all_products (unitaryUnits (unitaryConjugate ρ W))
    (unitaryUnits_isUnitary _) (conjugateTensorForm W B)
    (conjugateTensorForm_ne_zero W B hBn) (unitaryConjugate_preserves_form ρ W B hB) hm'

end
end AdditiveDichotomyRebuild.NativeDesignTensorIndecomposability
