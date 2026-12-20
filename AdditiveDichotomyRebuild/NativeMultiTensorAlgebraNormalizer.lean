import AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizerPermutation
import AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizerCentralizer

/-! An invertible permuting actual full single-site matrix algebras is an
actual tensor product followed by that site permutation. The local factors
are proved to exist internally, rather than supplied as hypotheses. -/
namespace AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizer
open NativePermutedTensorObstructionFinite
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {S D : Type*} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]
local notation "C" => Config (S := S) (D := D)

/-- A scalar can be absorbed into one actual local matrix factor. -/
theorem tensorFactors_single_smul (A : S → Matrix D D ℂ) (i : S) (c : ℂ) :
    tensorFactors (fun k => (if k = i then c else 1) • A k) = c • tensorFactors A := by
  ext x y
  simp only [tensorFactors, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Fintype.prod_ite_eq']

variable [Nonempty D]

/-- An invertible preserving every full site algebra is a scalar times the
actual tensor product of internally obtained local invertibles. -/
theorem fixesSites_tensor_scalar (W : (Matrix C C ℂ)ˣ)
    (h : ∀ i, ConjugatesSite W i i) :
    ∃ (c : ℂ) (A : S → (Matrix D D ℂ)ˣ),
      (W : Matrix C C ℂ) = c • tensorFactors (fun i => (A i : Matrix D D ℂ)) := by
  classical
  choose A hA using fun i => conjugatesSite_local_implementer W i i (h i)
  let T : (Matrix C C ℂ)ˣ := tensorUnits A
  let R : Matrix C C ℂ := (↑(T⁻¹) : Matrix C C ℂ) * (W : Matrix C C ℂ)
  have hT (i : S) (B : Matrix D D ℂ) :
      (W : Matrix C C ℂ) * siteMatrix i B * (↑(W⁻¹) : Matrix C C ℂ) =
        (T : Matrix C C ℂ) * siteMatrix i B * (↑(T⁻¹) : Matrix C C ℂ) := by
    rw [tensorUnits_conjugates_site]
    exact hA i B
  have hR (i : S) (B : Matrix D D ℂ) : R * siteMatrix i B = siteMatrix i B * R := by
    calc
      R * siteMatrix i B = (↑(T⁻¹) : Matrix C C ℂ) *
          ((W : Matrix C C ℂ) * siteMatrix i B * (↑(W⁻¹) : Matrix C C ℂ)) * W := by
        simp [R, mul_assoc]
      _ = (↑(T⁻¹) : Matrix C C ℂ) *
          ((T : Matrix C C ℂ) * siteMatrix i B * (↑(T⁻¹) : Matrix C C ℂ)) * W := by rw [hT]
      _ = siteMatrix i B * R := by simp [R, mul_assoc]
  obtain ⟨c,hc⟩ := siteMatrix_commutant_scalar R hR
  refine ⟨c,A, ?_⟩
  have hh := congrArg (fun X : Matrix C C ℂ => (T : Matrix C C ℂ) * X) hc
  have hh' : (W : Matrix C C ℂ) = c • (T : Matrix C C ℂ) := by
    simpa [R, ← mul_assoc] using hh
  exact hh'

/-- If sites are nonempty, preserving them individually gives an exact tensor
factorization; the central scalar is absorbed into one factor. -/
theorem fixesSites_tensor [Nonempty S] (W : (Matrix C C ℂ)ˣ)
    (h : ∀ i, ConjugatesSite W i i) :
    ∃ A : S → Matrix D D ℂ, (W : Matrix C C ℂ) = tensorFactors A := by
  obtain ⟨c,A,hA⟩ := fixesSites_tensor_scalar W h
  let i : S := Classical.choice inferInstance
  refine ⟨fun k => (if k = i then c else 1) • (A k : Matrix D D ℂ), ?_⟩
  rw [tensorFactors_single_smul]
  exact hA

/-- Full site-algebra normalization forces a literal permuted tensor matrix.
Only the actual ambient invertible and its induced permutation are assumed. -/
theorem permutesSites_tensor [Nonempty S] (W : (Matrix C C ℂ)ˣ) (σ : Equiv.Perm S)
    (h : ∀ i, ConjugatesSite W i (σ i)) :
    ∃ A : S → Matrix D D ℂ,
      (W : Matrix C C ℂ) = tensorFactors A * sitePermutation σ := by
  obtain ⟨A,hA⟩ := fixesSites_tensor (W * (sitePermutationUnit (D := D) σ)⁻¹)
    (remove_sitePermutation W σ h)
  refine ⟨A, ?_⟩
  have hh := congrArg (fun X : Matrix C C ℂ => X * (sitePermutationUnit (D := D) σ : Matrix C C ℂ)) hA
  have hh' : (W : Matrix C C ℂ) =
      tensorFactors A * (sitePermutationUnit (D := D) σ : Matrix C C ℂ) := by
    simpa [mul_assoc] using hh
  exact hh'

/-- Source adapter into the verified finite permuted-tensor obstruction. -/
theorem isPermutedTensor_of_permutesSites [Nonempty S] (W : (Matrix C C ℂ)ˣ)
    (σ : Equiv.Perm S) (h : ∀ i, ConjugatesSite W i (σ i)) :
    IsPermutedTensor (W : Matrix C C ℂ) := by
  obtain ⟨A,hA⟩ := permutesSites_tensor W σ h
  exact ⟨A,σ,hA⟩

/-- Equivalent formulation using the image of the actual local subalgebra. -/
theorem conjugatesSite_iff_map (W : (Matrix C C ℂ)ˣ) (i j : S) :
    ConjugatesSite W i j ↔
      (siteAlgebra (D := D) i).map (matrixConjAlgEquiv W).toAlgHom = siteAlgebra j := by
  constructor
  · intro h
    ext X
    rw [Subalgebra.mem_map]
    constructor
    · rintro ⟨Y,hY,rfl⟩
      exact (h Y).mp hY
    · intro hX
      refine ⟨(matrixConjAlgEquiv W).symm X, ?_, (matrixConjAlgEquiv W).apply_symm_apply X⟩
      apply (h _).mpr
      simpa only [AlgEquiv.apply_symm_apply] using hX
  · intro h X
    rw [← h, Subalgebra.mem_map]
    constructor
    · intro hX
      exact ⟨X,hX,rfl⟩
    · rintro ⟨Y,hY,hYX⟩
      have he : Y = X := (matrixConjAlgEquiv W).injective hYX
      simpa only [he] using hY

/-- Image-equality adapter for the literal tensor normalizer theorem. -/
theorem isPermutedTensor_of_siteAlgebra_map [Nonempty S] (W : (Matrix C C ℂ)ˣ)
    (σ : Equiv.Perm S)
    (h : ∀ i, (siteAlgebra (D := D) i).map (matrixConjAlgEquiv W).toAlgHom = siteAlgebra (σ i)) :
    IsPermutedTensor (W : Matrix C C ℂ) :=
  isPermutedTensor_of_permutesSites W σ (fun i => (conjugatesSite_iff_map W i (σ i)).mpr (h i))

/-- The central scalar is nonzero, so the exact tensor factors can all be
chosen invertible as well. -/
theorem fixesSites_tensorUnits [Nonempty S] (W : (Matrix C C ℂ)ˣ)
    (h : ∀ i, ConjugatesSite W i i) :
    ∃ A : S → (Matrix D D ℂ)ˣ, W = tensorUnits A := by
  obtain ⟨c,A,hA⟩ := fixesSites_tensor_scalar W h
  have hc : c ≠ 0 := by
    intro hc
    exact Units.ne_zero W (by simpa only [hc, zero_smul] using hA)
  let i : S := Classical.choice inferInstance
  let u : (Matrix D D ℂ)ˣ :=
    Units.map (algebraMap ℂ (Matrix D D ℂ)).toMonoidHom (Units.mk0 c hc)
  let A' : S → (Matrix D D ℂ)ˣ := fun k => if k = i then u * A k else A k
  refine ⟨A', ?_⟩
  apply Units.ext
  change (W : Matrix C C ℂ) = tensorFactors (fun k => (A' k : Matrix D D ℂ))
  have he : (fun k => (A' k : Matrix D D ℂ)) =
      fun k => (if k = i then c else 1) • (A k : Matrix D D ℂ) := by
    funext k
    by_cases hk : k = i
    · simp [A', hk, u, Algebra.algebraMap_eq_smul_one]
    · simp [A', hk]
  rw [he, tensorFactors_single_smul]
  exact hA

/-- Strong normalizer form: each factor is an actual invertible and the
identity is an identity of matrix units. -/
theorem permutesSites_tensorUnits [Nonempty S] (W : (Matrix C C ℂ)ˣ) (σ : Equiv.Perm S)
    (h : ∀ i, ConjugatesSite W i (σ i)) :
    ∃ A : S → (Matrix D D ℂ)ˣ, W = tensorUnits A * sitePermutationUnit σ := by
  obtain ⟨A,hA⟩ := fixesSites_tensorUnits (W * (sitePermutationUnit (D := D) σ)⁻¹)
    (remove_sitePermutation W σ h)
  refine ⟨A, ?_⟩
  have hh := congrArg (fun X : (Matrix C C ℂ)ˣ => X * sitePermutationUnit (D := D) σ) hA
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh

end
end AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizer
