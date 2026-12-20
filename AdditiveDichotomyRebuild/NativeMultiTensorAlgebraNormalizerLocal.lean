import AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizerBasic

/-! Inner implementation of the induced full single-site algebra automorphism.
The local invertible is constructed by Skolem--Noether; it is not an input. -/
namespace AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizer
open NativePermutedTensorObstructionFinite
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {S D : Type*} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]
local notation "C" => Config (S := S) (D := D)

/-- Actual conjugation by an invertible complex matrix, as an algebra equivalence. -/
def matrixConjAlgEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (W : (Matrix I I ℂ)ˣ) : Matrix I I ℂ ≃ₐ[ℂ] Matrix I I ℂ where
  toFun A := (W : Matrix I I ℂ) * A * (↑(W⁻¹) : Matrix I I ℂ)
  invFun A := (↑(W⁻¹) : Matrix I I ℂ) * A * (W : Matrix I I ℂ)
  left_inv A := by simp [mul_assoc]
  right_inv A := by simp [mul_assoc]
  map_mul' A B := by simp [mul_assoc]
  map_add' A B := by simp [mul_add, add_mul]
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_assoc]

@[simp] theorem matrixConjAlgEquiv_apply {I : Type*} [Fintype I] [DecidableEq I]
    (W : (Matrix I I ℂ)ˣ) (A : Matrix I I ℂ) :
    matrixConjAlgEquiv W A = (W : Matrix I I ℂ) * A * (↑(W⁻¹) : Matrix I I ℂ) := rfl

/-- Skolem--Noether for a literal complex matrix algebra. -/
theorem matrixAlgEquiv_inner (f : Matrix D D ℂ ≃ₐ[ℂ] Matrix D D ℂ) :
    ∃ A : (Matrix D D ℂ)ˣ, ∀ B, f B = (A : Matrix D D ℂ) * B * (↑(A⁻¹) : Matrix D D ℂ) := by
  let e : Module.End ℂ (D → ℂ) ≃ₐ[ℂ] Module.End ℂ (D → ℂ) :=
    LinearMap.toMatrixAlgEquiv'.trans (f.trans Matrix.toLinAlgEquiv')
  obtain ⟨T, hT⟩ := e.eq_linearEquivConjAlgEquiv
  let A : (Matrix D D ℂ)ˣ :=
    Units.map (LinearMap.toMatrixAlgEquiv' : Module.End ℂ (D → ℂ) ≃ₐ[ℂ] Matrix D D ℂ).toMonoidHom
      (LinearMap.GeneralLinearGroup.ofLinearEquiv T)
  refine ⟨A, ?_⟩
  intro B
  have hh := congrArg (fun g : Module.End ℂ (D → ℂ) ≃ₐ[ℂ] Module.End ℂ (D → ℂ) =>
    LinearMap.toMatrixAlgEquiv' (g (Matrix.toLinAlgEquiv' B))) hT
  change f B = LinearMap.toMatrixAlgEquiv' (T : Module.End ℂ (D → ℂ)) * B *
    LinearMap.toMatrixAlgEquiv' (T.symm : Module.End ℂ (D → ℂ))
  simpa only [e, AlgEquiv.trans_apply, LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv',
    LinearEquiv.conjAlgEquiv_apply, LinearMap.toMatrixAlgEquiv'_comp, mul_assoc] using hh

variable [Nonempty D]

/-- The site embedding is an algebra equivalence onto its actual matrix range. -/
def siteAlgEquiv (i : S) : Matrix D D ℂ ≃ₐ[ℂ] siteAlgebra (D := D) i :=
  AlgEquiv.ofInjective (siteAlgHom i) (siteAlgHom_injective i)

@[simp] theorem siteAlgEquiv_apply (i : S) (A : Matrix D D ℂ) :
    (siteAlgEquiv i A : Matrix C C ℂ) = siteMatrix i A := rfl

/-- Membership equality for conjugating one actual site algebra to another. -/
def ConjugatesSite (W : (Matrix C C ℂ)ˣ) (i j : S) : Prop :=
  ∀ X : Matrix C C ℂ, X ∈ siteAlgebra i ↔ matrixConjAlgEquiv W X ∈ siteAlgebra j

/-- Restrict actual ambient conjugation to full matrix algebras of two sites. -/
def siteConjEquiv (W : (Matrix C C ℂ)ˣ) (i j : S) (h : ConjugatesSite W i j) :
    siteAlgebra (D := D) i ≃ₐ[ℂ] siteAlgebra (D := D) j where
  toFun X := ⟨matrixConjAlgEquiv W X, (h X).mp X.property⟩
  invFun X := ⟨(matrixConjAlgEquiv W).symm X, (h _).mpr (by simpa using X.property)⟩
  left_inv X := by apply Subtype.ext; exact (matrixConjAlgEquiv W).symm_apply_apply X
  right_inv X := by apply Subtype.ext; exact (matrixConjAlgEquiv W).apply_symm_apply X
  map_mul' X Y := by apply Subtype.ext; exact (matrixConjAlgEquiv W).map_mul X Y
  map_add' X Y := by apply Subtype.ext; exact (matrixConjAlgEquiv W).map_add X Y
  commutes' c := by apply Subtype.ext; exact (matrixConjAlgEquiv W).commutes c

/-- Every actual site-to-site conjugation has an internally constructed local
invertible implementer, with the exact ambient intertwining identity. -/
theorem conjugatesSite_local_implementer (W : (Matrix C C ℂ)ˣ) (i j : S)
    (h : ConjugatesSite W i j) :
    ∃ A : (Matrix D D ℂ)ˣ, ∀ B : Matrix D D ℂ,
      (W : Matrix C C ℂ) * siteMatrix i B * (↑(W⁻¹) : Matrix C C ℂ) =
        siteMatrix j ((A : Matrix D D ℂ) * B * (↑(A⁻¹) : Matrix D D ℂ)) := by
  let f := (siteAlgEquiv (D := D) i).trans ((siteConjEquiv W i j h).trans (siteAlgEquiv j).symm)
  obtain ⟨A,hA⟩ := matrixAlgEquiv_inner f
  refine ⟨A, fun B => ?_⟩
  have hh := congrArg (fun X : Matrix D D ℂ => siteMatrix j X) (hA B)
  change _ = siteMatrix j ((A : Matrix D D ℂ) * B * (↑(A⁻¹) : Matrix D D ℂ)) at hh
  rw [← hh]
  have he := (siteAlgEquiv (D := D) j).apply_symm_apply (siteConjEquiv W i j h (siteAlgEquiv i B))
  exact (congrArg (fun X : siteAlgebra (D := D) j => (X : Matrix C C ℂ)) he).symm

end
end AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizer
