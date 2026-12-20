import AdditiveDichotomyRebuild.NativePhysicalV4MomentAlternatives

/-! A surviving symmetric native Bell tensor produces the actual
orthogonal finite image, with the source projective matrix classes. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativeExtraspecialOperatorBasis
open NativeBellCharacterBridge NativeMultiplicityMoments
open MultiplicitySliceCompression DesignCommutantGenerators
open NativeBulkCoordinates ActualUnaryBulkExclusion
open TensorSquareReduction FormConventionBridge Filter Representation
open scoped BigOperators Matrix Kronecker

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

local instance v4SymmetricEuclideanInner (i : Type*) [Fintype i] :
    InnerProductSpace ℂ (EuclideanSpace ℂ i) := PiLp.innerProductSpace (fun _ : i => ℂ)

private theorem rect_mulVec_bellVec {i j : Type*} [Fintype i]
    (A : Matrix j i ℂ) (B : Mat i) :
    (A ⊗ₖ A).mulVec (vec B) = vec (A * B * A.transpose) := by
  funext p
  simp only [Matrix.mulVec,dotProduct,Matrix.kroneckerMap_apply,vec,Fintype.sum_prod_type,
    Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Tensor compression is a transpose-congruence, as opposed to a
similarity transformation. This keeps the bilinear-form convention. -/
theorem compressedBell_eq_congruence {n : ℕ} {ι : Type*} [Fintype ι]
    {G : GateLibrary} (B : NativeBellForm G) (J : Matrix (Bits n) ι ℂ) :
    compressedBell J (bellVector B n) =
      BellPauliVectorization.rootTwo⁻¹ ^ n •
        (J.conjTranspose * tensorPower B.frame.matrix n * J.conjTranspose.transpose) := by
  classical
  rw [bellVector_eq]
  ext i j
  change ((pairInclusion J).conjTranspose.mulVec
    (BellPauliVectorization.rootTwo⁻¹ ^ n • vec (tensorPower B.frame.matrix n))) (i,j) = _
  rw [Matrix.mulVec_smul,pairInclusion_adjoint]
  change (BellPauliVectorization.rootTwo⁻¹ ^ n •
    (J.conjTranspose ⊗ₖ J.conjTranspose).mulVec (vec (tensorPower B.frame.matrix n))) (i,j) = _
  rw [rect_mulVec_bellVec]
  rfl

theorem compressedBell_symmetric_of_tensorPower_symmetric {n : ℕ} {ι : Type*} [Fintype ι]
    {G : GateLibrary} (B : NativeBellForm G) (J : Matrix (Bits n) ι ℂ)
    (hB : (tensorPower B.frame.matrix n).transpose = tensorPower B.frame.matrix n) :
    (compressedBell J (bellVector B n)).transpose = compressedBell J (bellVector B n) := by
  rw [compressedBell_eq_congruence,Matrix.transpose_smul,
    Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hB,Matrix.mul_assoc]

/-- The joint projector is a real symmetric projection in the original
computational coordinates, because both X and Z are real symmetric. -/
theorem jointProjector_transpose {n : ℕ} (hn : Even n) (a b : Bit) :
    (jointProjector (n := n) a b).transpose = jointProjector a b := by
  have hX : (globalX n).transpose = globalX n := by
    have oneSite (u v : Bit) :
        OneSitePauliAlgebra.pauliX u v = OneSitePauliAlgebra.pauliX v u := by
      fin_cases u <;> fin_cases v <;> rfl
    ext u v
    change (∏ j : Fin n, OneSitePauliAlgebra.pauliX (v j) (u j)) =
      ∏ j : Fin n, OneSitePauliAlgebra.pauliX (u j) (v j)
    apply Finset.prod_congr rfl
    intro i _
    exact oneSite _ _
  have hZ : (globalZ n).transpose = globalZ n := by
    have oneSite (u v : Bit) :
        OneSitePauliAlgebra.pauliZ u v = OneSitePauliAlgebra.pauliZ v u := by
      fin_cases u <;> fin_cases v <;> rfl
    ext u v
    change (∏ j : Fin n, OneSitePauliAlgebra.pauliZ (v j) (u j)) =
      ∏ j : Fin n, OneSitePauliAlgebra.pauliZ (u j) (v j)
    apply Finset.prod_congr rfl
    intro i _
    exact oneSite _ _
  rw [jointProjector_expand]
  simp only [Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_mul,
    hX,hZ,(globalXZ_commute hn).eq.symm]

theorem jointSectorMatrix_projection {n : ℕ} {a b : Bit} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (hn : Even n)
    (D : OrthonormalBasis ι ℂ (jointSector n a b)) :
    subspaceMatrix (jointSector n a b) D * (subspaceMatrix (jointSector n a b) D).conjTranspose =
      jointProjector a b := by
  rw [subspaceMatrix_projection]
  let P : QubitMatrix n := jointProjector a b
  have hp : IsStarProjection (asOperator P) := by
    constructor
    · change asOperator P * asOperator P = asOperator P
      rw [← map_mul,jointProjector_idempotent hn]
    · change star (asOperator P) = asOperator P
      rw [← map_star,Matrix.star_eq_conjTranspose,jointProjector_hermitian hn]
  obtain ⟨_,he⟩ := isStarProjection_iff_eq_starProjection_range.mp hp
  change asOperator P = (jointSector n a b).starProjection at he
  have he' := congrArg ContinuousLinearMap.toLinearMap he
  change (asOperator P).toLinearMap = (jointSector n a b).starProjection.toLinearMap at he'
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] at he'
  rw [orthogonalProjectionMatrix,← he']
  exact Matrix.toEuclideanLin.symm_apply_apply _


end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
