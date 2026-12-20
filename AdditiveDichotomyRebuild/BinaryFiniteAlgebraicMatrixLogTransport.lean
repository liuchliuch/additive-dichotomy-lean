import AdditiveDichotomyRebuild.BinaryFixedAlgebraicMatrixLog
/-! Reindexing of the actual L2 matrix C*-algebra. The algebraic matrix
reindexing equivalence preserves star, hence is isometric; naturality of
continuous functional calculus transports the genuine principal log. -/
namespace AdditiveDichotomyRebuild.BinaryFiniteAlgebraicMatrixLog
open NativeLocalMatrixLog
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def reindexStarAlgEquiv (e : ι ≃ κ) : Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix κ κ ℂ where
  __ := Matrix.reindexAlgEquiv ℂ ℂ e
  map_star' A := by ext i j; rfl
  map_smul' _ _ := rfl

theorem operatorNorm_reindex (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    operatorNorm (reindexStarAlgEquiv e A) = operatorNorm A := by
  exact StarAlgEquiv.norm_map (reindexStarAlgEquiv e) A

theorem matrixLog_reindex (e : ι ≃ κ) (U : Matrix ι ι ℂ)
    (hleft : U.conjTranspose*U=1) (hright : U*U.conjTranspose=1)
    (hnear : operatorNorm (U-1)≤1/2) :
    reindexStarAlgEquiv e (matrixLog U) = matrixLog (reindexStarAlgEquiv e U) := by
  let := isStarNormal_of_mem_unitary (matrix_unitary U hleft hright)
  exact StarAlgHomClass.map_cfc (reindexStarAlgEquiv e) Complex.log U
    (continuousOn_log_spectrum U (lt_of_le_of_lt hnear (by norm_num)))
    (StarAlgEquiv.isometry (reindexStarAlgEquiv e)).continuous

end
end AdditiveDichotomyRebuild.BinaryFiniteAlgebraicMatrixLog
