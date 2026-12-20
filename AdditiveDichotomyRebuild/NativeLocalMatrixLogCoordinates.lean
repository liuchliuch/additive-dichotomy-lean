import AdditiveDichotomyRebuild.NativeLocalMatrixLogSeries

namespace AdditiveDichotomyRebuild.NativeLocalMatrixLog

noncomputable section
open scoped Matrix Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The genuine Hilbert-space operator represented by a finite matrix. -/
abbrev matrixOperator (U : Matrix ι ι ℂ) := Matrix.toEuclideanCLM (𝕜 := ℂ) U

/-- The Hilbert operator norm, explicitly distinguished from any entrywise norm. -/
def operatorNorm (U : Matrix ι ι ℂ) : ℝ := ‖matrixOperator U‖

/-- The principal local matrix logarithm in the L2 operator C*-algebra. -/
def matrixLog (U : Matrix ι ι ℂ) : Matrix ι ι ℂ := principalLog U

@[simp] theorem operatorNorm_eq (U : Matrix ι ι ℂ) : operatorNorm U = ‖U‖ := rfl

@[simp] theorem matrixOperator_one : matrixOperator (1 : Matrix ι ι ℂ) = 1 := map_one _
@[simp] theorem matrixOperator_mul (U V : Matrix ι ι ℂ) :
    matrixOperator (U * V) = matrixOperator U * matrixOperator V := map_mul _ _ _
@[simp] theorem matrixOperator_star (U : Matrix ι ι ℂ) :
    matrixOperator Uᴴ = star (matrixOperator U) := map_star _ _

/-- This equivalence is an isometry in the operator norm. -/
theorem matrixOperator_isometry : Isometry (matrixOperator (ι := ι)) := by
  exact StarAlgEquiv.isometry (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι))

theorem matrixOperator_exp (U : Matrix ι ι ℂ) :
    matrixOperator (NormedSpace.exp U) = NormedSpace.exp (matrixOperator U) := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι))
    (matrixOperator_isometry (ι := ι)).continuous U

/-- Principal logarithms agree under the actual matrix/operator equivalence. -/
theorem matrixOperator_log (U : Matrix ι ι ℂ) [IsStarNormal U]
    (hU : operatorNorm (U - 1) < 1) :
    matrixOperator (matrixLog U) = principalLog (matrixOperator U) := by
  exact StarAlgHomClass.map_cfc (Matrix.toEuclideanCLM (𝕜 := ℂ)) Complex.log U
    (continuousOn_log_spectrum U hU) matrixOperator_isometry.continuous

/-- Unitarity is checked as actual finite matrix multiplication identities. -/
theorem matrix_unitary (U : Matrix ι ι ℂ) (hleft : Uᴴ * U = 1)
    (hright : U * Uᴴ = 1) : U ∈ unitary (Matrix ι ι ℂ) := ⟨hleft, hright⟩

theorem matrixLog_skew (U : Matrix ι ι ℂ) (hleft : Uᴴ * U = 1)
    (hright : U * Uᴴ = 1) : (matrixLog U)ᴴ = -matrixLog U :=
  star_principalLog U (matrix_unitary U hleft hright)

theorem matrixLog_exp (U : Matrix ι ι ℂ) (hleft : Uᴴ * U = 1)
    (hright : U * Uᴴ = 1) (hsmall : operatorNorm (U - 1) < 1) :
    NormedSpace.exp (matrixLog U) = U := by
  let := isStarNormal_of_mem_unitary (matrix_unitary U hleft hright)
  exact exp_principalLog U hsmall

theorem matrixLog_eq_log (U : Matrix ι ι ℂ) (hleft : Uᴴ * U = 1)
    (hright : U * Uᴴ = 1) (hsmall : operatorNorm (U - 1) ≤ 1 / 2) :
    matrixLog U = NormedSpace.log U := by
  let := isStarNormal_of_mem_unitary (matrix_unitary U hleft hright)
  exact principalLog_eq_normedSpace_log U hsmall

/-- A complete fixed-radius local chart, with all witnesses given by explicit
functional calculus and all estimates in the actual Hilbert operator norm. -/
theorem matrix_local_log_chart (U : Matrix ι ι ℂ) (hleft : Uᴴ * U = 1)
    (hright : U * Uᴴ = 1) (hsmall : operatorNorm (U - 1) ≤ 1 / 2) :
    NormedSpace.exp (matrixLog U) = U ∧
    (matrixLog U)ᴴ = -matrixLog U ∧
    operatorNorm (matrixLog U) ≤ (3 / 2) * operatorNorm (U - 1) ∧
    operatorNorm (matrixLog U - (U - 1)) ≤ operatorNorm (U - 1) ^ 2 ∧
    operatorNorm (matrixLog U - ((U - 1) - (1 / 2 : ℂ) • (U - 1) ^ 2)) ≤
      (2 / 3) * operatorNorm (U - 1) ^ 3 ∧
    operatorNorm (matrixLog U - ((U - 1) - (1 / 2 : ℂ) • (U - 1) ^ 2 +
      (1 / 3 : ℂ) • (U - 1) ^ 3)) ≤ (1 / 2) * operatorNorm (U - 1) ^ 4 := by
  let := isStarNormal_of_mem_unitary (matrix_unitary U hleft hright)
  exact ⟨exp_principalLog U (lt_of_le_of_lt hsmall (by norm_num)),
    matrixLog_skew U hleft hright, norm_principalLog_le U hsmall,
    quadratic_error U hsmall, cubic_error U hsmall, quartic_error U hsmall⟩

theorem matrixLog_nonscalar (U : Matrix ι ι ℂ) (hleft : Uᴴ * U = 1)
    (hright : U * Uᴴ = 1) (hsmall : operatorNorm (U - 1) < 1)
    (hns : ¬∃ z : ℂ, U = z • (1 : Matrix ι ι ℂ)) :
    ¬∃ z : ℂ, matrixLog U = z • (1 : Matrix ι ι ℂ) := by
  let := isStarNormal_of_mem_unitary (matrix_unitary U hleft hright)
  exact principalLog_nonscalar U hsmall hns

/-- The actual matrix powers converge to the same canonical local logarithm. -/
theorem matrixLog_hasSum (U : Matrix ι ι ℂ) (hleft : Uᴴ * U = 1)
    (hright : U * Uᴴ = 1) (hsmall : operatorNorm (U - 1) ≤ 1 / 2) :
    HasSum (fun n : ℕ => ((-1) ^ (n + 1) / n : ℂ) • (U - 1) ^ n) (matrixLog U) := by
  let := isStarNormal_of_mem_unitary (matrix_unitary U hleft hright)
  exact hasSum_logTerms U hsmall

end
end AdditiveDichotomyRebuild.NativeLocalMatrixLog
