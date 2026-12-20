import AdditiveDichotomyRebuild.NativeDesignGLTensorIndecomposability
import AdditiveDichotomyRebuild.MultiplicityBellForms

/-! Arbitrary ordinary representation coordinates may have different basis
index types. Rectangular inverse matrices transport the partial flip exactly. -/
namespace AdditiveDichotomyRebuild.NativeDesignGLTensorIndecomposability
open DesignCommutantGenerators FiniteMomentCommutant NativeDesignTensorIndecomposability
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section Rectangular
variable {K L M : Type*} [Fintype K] [Fintype L] [Fintype M]
  [DecidableEq K] [DecidableEq L] [DecidableEq M]

/-- Tensor square of a possibly rectangular coordinate map. -/
def tensorRect (A : Matrix L K ℂ) : Matrix (L × L) (K × K) ℂ :=
  fun p q => A p.1 q.1 * A p.2 q.2

omit [Fintype K] [DecidableEq K] in
@[simp] theorem tensorRect_square (A : Matrix K K ℂ) : tensorRect A = tensorSquareMatrix A := rfl

omit [Fintype L] [Fintype M] [DecidableEq K] [DecidableEq L] [DecidableEq M] in
theorem tensorRect_mul (A : Matrix L K ℂ) (B : Matrix K M ℂ) :
    tensorRect (A * B) = tensorRect A * tensorRect B := by
  ext p q
  simp only [tensorRect, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem tensorRect_flip (A : Matrix L K ℂ) :
    tensorRect A * (flipMatrix : PairMatrix K) =
      (flipMatrix : PairMatrix L) * tensorRect A := by
  ext p q
  have he (r : K × K) : r.swap = q ↔ r = q.swap := by
    constructor <;> intro h <;> simpa using congrArg Prod.swap h
  simp [Matrix.mul_apply, flipMatrix, he, mul_ite, tensorRect, mul_comm]

omit [Fintype K] [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M] in
theorem unitarySpan_le_formSpan (v : PairVector K) : unitarySpan ≤ formSpan v := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact Submodule.subset_span ⟨0,rfl⟩
  · exact Submodule.subset_span ⟨1,rfl⟩
end Rectangular

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [Nontrivial I] [Nontrivial J]

/-- Rectangular inverse coordinates preserve the same obstruction. The only
commutant premise is on the original physical representation. -/
theorem not_all_rectangular_products_of_formSpan {G : Type*}
    (ρ : G → Matrix K K ℂ) (v : PairVector K) (hC : pairCommutant ρ ≤ formSpan v)
    (W : Matrix (I × J) K ℂ) (V : Matrix K (I × J) ℂ)
    (hWV : W * V = 1) (hVW : V * W = 1) :
    ¬ ∀ g, ∃ A : Matrix I I ℂ, ∃ B : Matrix J J ℂ, W * ρ g * V = A ⊗ₖ B := by
  intro hprod
  let T := tensorRect W
  let S := tensorRect V
  have hTS : T * S = 1 := by
    dsimp [T,S]
    rw [← tensorRect_mul, hWV, tensorRect_square, tensorSquareMatrix_one]
  have hST : S * T = 1 := by
    dsimp [T,S]
    rw [← tensorRect_mul, hVW, tensorRect_square, tensorSquareMatrix_one]
  have hcomm := partialFlip_mem_pairCommutant (fun g => W * ρ g * V) hprod
  have hQ : S * (partialFlip : PairMatrix (I × J)) * T ∈ pairCommutant ρ := by
    intro g
    have h := congrArg (fun A : PairMatrix (I × J) => S * A * T) (hcomm g)
    have ht : tensorSquareMatrix (W * ρ g * V) = T * tensorSquareMatrix (ρ g) * S := by
      change tensorRect (W * ρ g * V) = _
      rw [tensorRect_mul, tensorRect_mul, tensorRect_square]
    rw [ht] at h
    calc
      (S * (partialFlip : PairMatrix (I × J)) * T) * tensorSquareMatrix (ρ g) =
          (S * (partialFlip : PairMatrix (I × J)) * T) * tensorSquareMatrix (ρ g) * (S * T) := by
            rw [hST, Matrix.mul_one]
      _ = S * ((partialFlip : PairMatrix (I × J)) *
          (T * tensorSquareMatrix (ρ g) * S)) * T := by simp only [Matrix.mul_assoc]
      _ = S * ((T * tensorSquareMatrix (ρ g) * S) *
          (partialFlip : PairMatrix (I × J))) * T := h
      _ = (S * T) * tensorSquareMatrix (ρ g) *
          (S * (partialFlip : PairMatrix (I × J)) * T) := by simp only [Matrix.mul_assoc]
      _ = tensorSquareMatrix (ρ g) * (S * (partialFlip : PairMatrix (I × J)) * T) := by
        rw [hST, Matrix.one_mul]
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hC hQ)
  have he := congrArg (fun A : PairMatrix K => T * A * S) hc.symm
  have hcancel : T * (S * (partialFlip : PairMatrix (I × J)) * T) * S = (partialFlip : PairMatrix (I × J)) := by
    calc
      _ = (T * S) * (partialFlip : PairMatrix (I × J)) * (T * S) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTS, Matrix.one_mul, Matrix.mul_one]
  have hflip : T * (flipMatrix : PairMatrix K) * S = (flipMatrix : PairMatrix (I × J)) := by
    rw [show T * flipMatrix = flipMatrix * T from tensorRect_flip W, Matrix.mul_assoc, hTS, Matrix.mul_one]
  have hid : T * (1 : PairMatrix K) * S = 1 := by rw [Matrix.mul_one, hTS]
  have hdyad : T * contraction v * S =
      Matrix.vecMulVec (T.mulVec v) ((fun p => star (v p)) ᵥ* S) := by
    change T * Matrix.vecMulVec v (fun p => star (v p)) * S = _
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  obtain ⟨i₀,i₁,hi⟩ := exists_pair_ne I
  obtain ⟨j₀,j₁,hj⟩ := exists_pair_ne J
  apply partialFlip_ne_identity_flip_dyad i₀ i₁ hi j₀ j₁ hj
    (T.mulVec v) ((fun p => star (v p)) ᵥ* S) (c 0) (c 1) (c 2)
  simpa only [hcancel, formGenerators, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, hid, hflip, hdyad, add_assoc] using he

section Equivalence
variable {G : Type*} [Group G] [Fintype G]

/-- Coordinate and inverse-coordinate matrices of an actual ordinary linear
equivalence. Their inverse identities are proved, not supplied. -/
def forwardCoordinates (e : (I × J → ℂ) ≃ₗ[ℂ] (K → ℂ)) : Matrix K (I × J) ℂ :=
  LinearMap.toMatrix' e.toLinearMap

def inverseCoordinates (e : (I × J → ℂ) ≃ₗ[ℂ] (K → ℂ)) : Matrix (I × J) K ℂ :=
  LinearMap.toMatrix' e.symm.toLinearMap

omit [Nontrivial I] [Nontrivial J] in
theorem inverse_forward_coordinates (e : (I × J → ℂ) ≃ₗ[ℂ] (K → ℂ)) :
    inverseCoordinates e * forwardCoordinates e = 1 := by
  rw [inverseCoordinates, forwardCoordinates, ← LinearMap.toMatrix'_comp]
  have he : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext x; simp
  rw [he, LinearMap.toMatrix'_id]

omit [Nontrivial I] [Nontrivial J] in
theorem forward_inverse_coordinates (e : (I × J → ℂ) ≃ₗ[ℂ] (K → ℂ)) :
    forwardCoordinates e * inverseCoordinates e = 1 := by
  rw [inverseCoordinates, forwardCoordinates, ← LinearMap.toMatrix'_comp]
  have he : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext x; simp
  rw [he, LinearMap.toMatrix'_id]

omit [Nontrivial I] [Nontrivial J] [Fintype G] in
theorem equiv_coordinates_matrix
    (ρ : G →* Matrix.unitaryGroup K ℂ) (σ : G →* (Matrix (I × J) (I × J) ℂ)ˣ)
    (E : Representation.Equiv (matrixRepresentation σ) (MultiplicityBellForms.representation ρ))
    (g : G) :
    inverseCoordinates E.toLinearEquiv * (ρ g).val * forwardCoordinates E.toLinearEquiv =
      matrixValue σ g := by
  apply Matrix.toLin'.injective
  simp only [Matrix.toLin'_mul, forwardCoordinates, inverseCoordinates,
    Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  have he := congrArg (fun f : (I × J → ℂ) →ₗ[ℂ] (K → ℂ) => f x) (E.isIntertwining' g)
  change E.toLinearEquiv (Matrix.toLin' (matrixValue σ g) x) =
    Matrix.toLin' (ρ g).val (E.toLinearEquiv x) at he
  change E.toLinearEquiv.symm (Matrix.toLin' (ρ g).val (E.toLinearEquiv x)) = _
  rw [← he, LinearEquiv.symm_apply_apply]

omit [Fintype G] in
theorem equiv_product_card_ge_four
    (ρ : G →* Matrix.unitaryGroup K ℂ) (σ : G →* (Matrix (I × J) (I × J) ℂ)ˣ)
    (E : Representation.Equiv (matrixRepresentation σ) (MultiplicityBellForms.representation ρ)) :
    4 ≤ Fintype.card K := by
  have hd : Fintype.card (I × J) = Fintype.card K := by
    simpa using E.toLinearEquiv.finrank_eq
  have hi : 2 ≤ Fintype.card I := Fintype.one_lt_card
  have hj : 2 ≤ Fintype.card J := Fintype.one_lt_card
  rw [Fintype.card_prod] at hd
  nlinarith

theorem moment_two_tensor_indecomposable_of_equiv
    (ρ : G →* Matrix.unitaryGroup K ℂ) (σ : G →* (Matrix (I × J) (I × J) ℂ)ˣ)
    (E : Representation.Equiv (matrixRepresentation σ) (MultiplicityBellForms.representation ρ))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    ¬ ∀ g, ∃ A : Matrix I I ℂ, ∃ B : Matrix J J ℂ, matrixValue σ g = A ⊗ₖ B := by
  have hd := equiv_product_card_ge_four ρ σ E
  have hC := pairCommutant_eq_unitarySpan_of_moment_two (unitaryUnits ρ)
    (unitaryUnits_isUnitary ρ) (by omega) hm
  intro hp
  apply not_all_rectangular_products_of_formSpan (fun g => (ρ g).val) 0
    (by rw [show pairCommutant (fun g => (ρ g).val) = unitarySpan from hC]
        exact unitarySpan_le_formSpan 0)
    (inverseCoordinates E.toLinearEquiv) (forwardCoordinates E.toLinearEquiv)
    (inverse_forward_coordinates E.toLinearEquiv) (forward_inverse_coordinates E.toLinearEquiv)
  intro g
  rw [equiv_coordinates_matrix ρ σ E g]
  exact hp g

theorem moment_three_tensor_indecomposable_of_equiv
    (ρ : G →* Matrix.unitaryGroup K ℂ) (σ : G →* (Matrix (I × J) (I × J) ℂ)ˣ)
    (E : Representation.Equiv (matrixRepresentation σ) (MultiplicityBellForms.representation ρ))
    (B : Matrix K K ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    ¬ ∀ g, ∃ A : Matrix I I ℂ, ∃ C : Matrix J J ℂ, matrixValue σ g = A ⊗ₖ C := by
  have hd := equiv_product_card_ge_four ρ σ E
  have hC := pairCommutant_eq_formSpan_of_moment_three (unitaryUnits ρ)
    (unitaryUnits_isUnitary ρ) (by omega) B hBn hB hm
  intro hp
  apply not_all_rectangular_products_of_formSpan (fun g => (ρ g).val) (vec B)
    (by rw [show pairCommutant (fun g => (ρ g).val) = formSpan (vec B) from hC])
    (inverseCoordinates E.toLinearEquiv) (forwardCoordinates E.toLinearEquiv)
    (inverse_forward_coordinates E.toLinearEquiv) (forward_inverse_coordinates E.toLinearEquiv)
  intro g
  rw [equiv_coordinates_matrix ρ σ E g]
  exact hp g
end Equivalence
end
end AdditiveDichotomyRebuild.NativeDesignGLTensorIndecomposability
