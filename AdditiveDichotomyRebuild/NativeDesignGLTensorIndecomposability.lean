import AdditiveDichotomyRebuild.NativeDesignTensorIndecomposability

/-! Tensor indecomposability in arbitrary invertible coordinates.
The physical representation is unitary; the coordinate matrix and tensor
factors need not be unitary. A transported contraction is an arbitrary dyad. -/
namespace AdditiveDichotomyRebuild.NativeDesignGLTensorIndecomposability
open DesignCommutantGenerators FiniteMomentCommutant NativeDesignTensorIndecomposability
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section Conjugation
variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Actual similarity by an arbitrary invertible matrix. -/
def matrixConj (W : (Matrix K K ℂ)ˣ) (A : Matrix K K ℂ) : Matrix K K ℂ :=
  (W : Matrix K K ℂ) * A * ((W⁻¹ : (Matrix K K ℂ)ˣ) : Matrix K K ℂ)

@[simp] theorem matrixConj_one (W : (Matrix K K ℂ)ˣ) : matrixConj W 1 = 1 := by
  simp [matrixConj]

@[simp] theorem matrixConj_add (W : (Matrix K K ℂ)ˣ) (A B : Matrix K K ℂ) :
    matrixConj W (A + B) = matrixConj W A + matrixConj W B := by
  simp [matrixConj, mul_add, add_mul]

@[simp] theorem matrixConj_smul (W : (Matrix K K ℂ)ˣ) (z : ℂ) (A : Matrix K K ℂ) :
    matrixConj W (z • A) = z • matrixConj W A := by
  simp [matrixConj]

@[simp] theorem matrixConj_mul (W : (Matrix K K ℂ)ˣ) (A B : Matrix K K ℂ) :
    matrixConj W (A * B) = matrixConj W A * matrixConj W B := by
  simp [matrixConj, mul_assoc]

@[simp] theorem matrixConj_inv_cancel (W : (Matrix K K ℂ)ˣ) (A : Matrix K K ℂ) :
    matrixConj W (matrixConj W⁻¹ A) = A := by
  simp [matrixConj, mul_assoc]

theorem matrixConj_injective (W : (Matrix K K ℂ)ˣ) : Function.Injective (matrixConj W) := by
  intro A B h
  have h' := congrArg (matrixConj W⁻¹) h
  simpa [matrixConj, mul_assoc] using h'

/-- Tensor square of the actual invertible coordinate change. -/
def tensorSquareUnit (W : (Matrix K K ℂ)ˣ) : (PairMatrix K)ˣ where
  val := tensorSquareMatrix (W : Matrix K K ℂ)
  inv := tensorSquareMatrix ((W⁻¹ : (Matrix K K ℂ)ˣ) : Matrix K K ℂ)
  val_inv := by rw [← tensorSquareMatrix_mul]; simp
  inv_val := by rw [← tensorSquareMatrix_mul]; simp

@[simp] theorem tensorSquareUnit_val (W : (Matrix K K ℂ)ˣ) :
    (tensorSquareUnit W : PairMatrix K) = tensorSquareMatrix (W : Matrix K K ℂ) := rfl

@[simp] theorem tensorSquareUnit_inv_val (W : (Matrix K K ℂ)ˣ) :
    (((tensorSquareUnit W)⁻¹ : (PairMatrix K)ˣ) : PairMatrix K) =
      tensorSquareMatrix ((W⁻¹ : (Matrix K K ℂ)ˣ) : Matrix K K ℂ) := rfl

@[simp] theorem tensorSquareMatrix_matrixConj (W : (Matrix K K ℂ)ˣ) (A : Matrix K K ℂ) :
    tensorSquareMatrix (matrixConj W A) = matrixConj (tensorSquareUnit W) (tensorSquareMatrix A) := by
  simp only [matrixConj, tensorSquareMatrix_mul, tensorSquareUnit_val, tensorSquareUnit_inv_val]

@[simp] theorem matrixConj_tensor_flip (W : (Matrix K K ℂ)ˣ) :
    matrixConj (tensorSquareUnit W) flipMatrix = flipMatrix := by
  unfold matrixConj
  rw [tensorSquareUnit_val, ← flip_commutes, mul_assoc]
  change flipMatrix * ((tensorSquareUnit W : PairMatrix K) *
    (((tensorSquareUnit W)⁻¹ : (PairMatrix K)ˣ) : PairMatrix K)) = flipMatrix
  rw [Units.mul_inv, mul_one]

/-- A general similarity preserves rank one, but not the Hermitian outer
product form. The left and right vectors are transported independently. -/
theorem matrixConj_contraction (T : (PairMatrix K)ˣ) (v : PairVector K) :
    matrixConj T (contraction v) = Matrix.vecMulVec
      ((T : PairMatrix K).mulVec v)
      ((fun p => star (v p)) ᵥ* ((T⁻¹ : (PairMatrix K)ˣ) : PairMatrix K)) := by
  change (T : PairMatrix K) * Matrix.vecMulVec v (fun p => star (v p)) *
    ((T⁻¹ : (PairMatrix K)ˣ) : PairMatrix K) = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]

/-- Transport an actual tensor-square commutant element back to the original
representation; no conjugated representation is presumed unitary. -/
theorem inverse_conjugate_mem_pairCommutant {G : Type*}
    (ρ : G → Matrix K K ℂ) (W : (Matrix K K ℂ)ˣ) (P : PairMatrix K)
    (hP : P ∈ pairCommutant (fun g => matrixConj W (ρ g))) :
    matrixConj (tensorSquareUnit W)⁻¹ P ∈ pairCommutant ρ := by
  intro g
  apply matrixConj_injective (tensorSquareUnit W)
  simp only [matrixConj_mul, matrixConj_inv_cancel,
    ← tensorSquareMatrix_matrixConj]
  exact hP g
end Conjugation

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype I] [Fintype J] in
/-- The partial-flip minor excludes any general rank-one dyad, including
non-Hermitian dyads produced by arbitrary invertible coordinates. -/
theorem partialFlip_ne_identity_flip_dyad
    (i₀ i₁ : I) (hi : i₀ ≠ i₁) (j₀ j₁ : J) (hj : j₀ ≠ j₁)
    (u v : PairVector (I × J)) (x y z : ℂ) :
    partialFlip ≠ x • (1 : PairMatrix (I × J)) + y • flipMatrix +
      z • Matrix.vecMulVec u v := by
  intro h
  let p : (I × J) × (I × J) := ((i₀, j₀), (i₁, j₁))
  let q : (I × J) × (I × J) := ((i₁, j₁), (i₀, j₀))
  let r : (I × J) × (I × J) := ((i₁, j₀), (i₀, j₁))
  let t : (I × J) × (I × J) := ((i₀, j₁), (i₁, j₀))
  have hpr : z * (u p * v r) = 1 := by
    simpa [p, r, partialFlip, partialSwap, Matrix.one_apply, flipMatrix,
      Prod.ext_iff, hi, hi.symm, hj, hj.symm, smul_eq_mul, Matrix.vecMulVec] using
      congrArg (fun M : PairMatrix (I × J) => M p r) h.symm
  have hqt : z * (u q * v t) = 1 := by
    simpa [q, t, partialFlip, partialSwap, Matrix.one_apply, flipMatrix,
      Prod.ext_iff, hi, hi.symm, hj, hj.symm, smul_eq_mul, Matrix.vecMulVec] using
      congrArg (fun M : PairMatrix (I × J) => M q t) h.symm
  have hpt : z * (u p * v t) = 0 := by
    simpa [p, t, partialFlip, partialSwap, Matrix.one_apply, flipMatrix,
      Prod.ext_iff, hi, hi.symm, hj, hj.symm, smul_eq_mul, Matrix.vecMulVec] using
      congrArg (fun M : PairMatrix (I × J) => M p t) h.symm
  have hqr : z * (u q * v r) = 0 := by
    simpa [q, r, partialFlip, partialSwap, Matrix.one_apply, flipMatrix,
      Prod.ext_iff, hi, hi.symm, hj, hj.symm, smul_eq_mul, Matrix.vecMulVec] using
      congrArg (fun M : PairMatrix (I × J) => M q r) h.symm
  have he : (z * (u p * v r)) * (z * (u q * v t)) =
      (z * (u p * v t)) * (z * (u q * v r)) := by ring
  rw [hpr, hqt, hpt, hqr] at he
  norm_num at he

variable [Nontrivial I] [Nontrivial J]

/-- An arbitrary invertible coordinate matrix cannot turn a two-generator
commutant family into product matrices. -/
theorem not_all_GL_products_of_unitarySpan {G : Type*}
    (ρ : G → Matrix (I × J) (I × J) ℂ) (hC : pairCommutant ρ = unitarySpan)
    (W : (Matrix (I × J) (I × J) ℂ)ˣ) :
    ¬ ∀ g, ∃ A : Matrix I I ℂ, ∃ B : Matrix J J ℂ, matrixConj W (ρ g) = A ⊗ₖ B := by
  intro hprod
  have h := inverse_conjugate_mem_pairCommutant ρ W partialFlip
    (partialFlip_mem_pairCommutant _ hprod)
  rw [hC] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  have he := congrArg (matrixConj (tensorSquareUnit W)) hc.symm
  have he' : (partialFlip : PairMatrix (I × J)) = c 0 • 1 + c 1 • flipMatrix := by
    simpa [unitaryGenerators, Fin.sum_univ_two] using he
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne I
  obtain ⟨j₀, j₁, hj⟩ := exists_pair_ne J
  apply partialFlip_ne_identity_flip_dyad i₀ i₁ hi j₀ j₁ hj 0 0 (c 0) (c 1) 0
  simpa using he'

/-- The form branch likewise excludes arbitrary GL coordinates; the moved
rank-one contraction is handled as a general dyad rather than as bb†. -/
theorem not_all_GL_products_of_formSpan {G : Type*}
    (ρ : G → Matrix (I × J) (I × J) ℂ) (v : PairVector (I × J))
    (hC : pairCommutant ρ = formSpan v) (W : (Matrix (I × J) (I × J) ℂ)ˣ) :
    ¬ ∀ g, ∃ A : Matrix I I ℂ, ∃ B : Matrix J J ℂ, matrixConj W (ρ g) = A ⊗ₖ B := by
  intro hprod
  have h := inverse_conjugate_mem_pairCommutant ρ W partialFlip
    (partialFlip_mem_pairCommutant _ hprod)
  rw [hC] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  have he := congrArg (matrixConj (tensorSquareUnit W)) hc.symm
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne I
  obtain ⟨j₀, j₁, hj⟩ := exists_pair_ne J
  apply partialFlip_ne_identity_flip_dyad i₀ i₁ hi j₀ j₁ hj _ _ (c 0) (c 1) (c 2)
  simpa [formGenerators, Fin.sum_univ_three, add_assoc, matrixConj_contraction] using he

omit [DecidableEq I] [DecidableEq J] in
private theorem product_card_ge_four : 4 ≤ Fintype.card (I × J) := by
  have hi : 2 ≤ Fintype.card I := Fintype.one_lt_card
  have hj : 2 ≤ Fintype.card J := Fintype.one_lt_card
  rw [Fintype.card_prod]
  nlinarith

/-- Actual unitary moment-two representations are tensor indecomposable in
arbitrary GL coordinates. The factors are completely unrestricted matrices. -/
theorem moment_two_GL_tensor_indecomposable_units {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (Matrix (I × J) (I × J) ℂ)ˣ) (hρ : IsUnitary ρ)
    (hm : FiniteMoment.fourthMoment (matrixValue ρ) = 2)
    (W : (Matrix (I × J) (I × J) ℂ)ˣ) :
    ¬ ∀ g, ∃ A : Matrix I I ℂ, ∃ B : Matrix J J ℂ,
      (W : Matrix (I × J) (I × J) ℂ) * matrixValue ρ g *
        ((W⁻¹ : (Matrix (I × J) (I × J) ℂ)ˣ) : Matrix (I × J) (I × J) ℂ) = A ⊗ₖ B := by
  apply not_all_GL_products_of_unitarySpan
  exact pairCommutant_eq_unitarySpan_of_moment_two ρ hρ
    (by have h := product_card_ge_four (I := I) (J := J); omega) hm

/-- The original nonzero preserved tensor form and actual unitary moment
three suffice; arbitrary GL coordinates need no transported-unitarity premise. -/
theorem moment_three_GL_tensor_indecomposable_units {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (Matrix (I × J) (I × J) ℂ)ˣ) (hρ : IsUnitary ρ)
    (B : Matrix (I × J) (I × J) ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, matrixValue ρ g * B * (matrixValue ρ g).transpose = B)
    (hm : FiniteMoment.fourthMoment (matrixValue ρ) = 3)
    (W : (Matrix (I × J) (I × J) ℂ)ˣ) :
    ¬ ∀ g, ∃ A : Matrix I I ℂ, ∃ C : Matrix J J ℂ,
      (W : Matrix (I × J) (I × J) ℂ) * matrixValue ρ g *
        ((W⁻¹ : (Matrix (I × J) (I × J) ℂ)ˣ) : Matrix (I × J) (I × J) ℂ) = A ⊗ₖ C := by
  apply not_all_GL_products_of_formSpan (matrixValue ρ) (vec B)
  exact pairCommutant_eq_formSpan_of_moment_three ρ hρ
    (by have h := product_card_ge_four (I := I) (J := J); omega) B hBn hB hm

theorem moment_two_GL_tensor_indecomposable {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Matrix.unitaryGroup (I × J) ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (W : (Matrix (I × J) (I × J) ℂ)ˣ) :
    ¬ ∀ g, ∃ A : Matrix I I ℂ, ∃ B : Matrix J J ℂ,
      matrixConj W (ρ g).val = A ⊗ₖ B :=
  moment_two_GL_tensor_indecomposable_units (unitaryUnits ρ) (unitaryUnits_isUnitary ρ) hm W

theorem moment_three_GL_tensor_indecomposable {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Matrix.unitaryGroup (I × J) ℂ)
    (B : Matrix (I × J) (I × J) ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (W : (Matrix (I × J) (I × J) ℂ)ˣ) :
    ¬ ∀ g, ∃ A : Matrix I I ℂ, ∃ C : Matrix J J ℂ,
      matrixConj W (ρ g).val = A ⊗ₖ C :=
  moment_three_GL_tensor_indecomposable_units (unitaryUnits ρ)
    (unitaryUnits_isUnitary ρ) B hBn hB hm W

end
end AdditiveDichotomyRebuild.NativeDesignGLTensorIndecomposability
