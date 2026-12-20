import AdditiveDichotomyRebuild.NativeAlgebraicPauliLineBlocks
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! The positive square root of an invertible algebraic unary matrix has
algebraic entries. In dimension two this follows from the determinant,
trace and Cayley--Hamilton identities, without choosing eigenvectors or
assuming algebraicity of a spectral basis. -/
namespace AdditiveDichotomyRebuild.NativeAlgebraicPauliLine
open GateSemantics CollectiveConservation NativeDeterminantNormalization
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

theorem unary_trace_square (H : UnaryMatrix) :
    (Matrix.trace H)^2 = Matrix.trace (H*H) + 2*Matrix.det H := by
  simp [Matrix.trace,Matrix.diag,Fin.sum_univ_succ,Matrix.mul_apply,Matrix.det_fin_two]
  ring

theorem unary_cayley (H : UnaryMatrix) :
    H*H + Matrix.det H • (1 : UnaryMatrix) = Matrix.trace H • H := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Matrix.det_fin_two,Matrix.trace,Matrix.diag,Fin.sum_univ_succ] <;> ring

theorem algebraic_one_matrix : AlgebraicMatrix (1 : UnaryMatrix) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.one_apply_eq] using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))
  · simpa only [Matrix.one_apply_ne hij] using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ))

/-- Positivity excludes the trace-zero family of nonalgebraic square
roots of an algebraic matrix. The original positive root is recovered. -/
theorem algebraic_unary_of_positive_square (H : UnaryMatrix) (hH : H.PosDef)
    (ha : AlgebraicMatrix (H*H)) : AlgebraicMatrix H := by
  have hd2 : IsAlgebraic ℚ (Matrix.det H ^ 2) := by
    simpa only [Matrix.det_mul,pow_two] using matrix_det_algebraic (H*H) ha
  have hda : IsAlgebraic ℚ (Matrix.det H) := IsAlgebraic.of_pow (n := 2) (by decide) hd2
  have htwo : IsAlgebraic ℚ (2 : ℂ) := by
    convert (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ)).add isAlgebraic_one using 1 <;> norm_num
  have ht2 : IsAlgebraic ℚ (Matrix.trace H ^ 2) := by
    rw [unary_trace_square]
    exact (algebraic_trace (H*H) ha).add (htwo.mul hda)
  have hta : IsAlgebraic ℚ (Matrix.trace H) := IsAlgebraic.of_pow (n := 2) (by decide) ht2
  have htn : Matrix.trace H ≠ 0 := ne_of_gt hH.trace_pos
  have he : H = (Matrix.trace H)⁻¹ • (H*H + Matrix.det H • (1 : UnaryMatrix)) := by
    rw [unary_cayley,smul_smul,inv_mul_cancel₀ htn,one_smul]
  intro i j
  rw [he]
  exact hta.inv.mul ((ha i j).add (hda.mul (algebraic_one_matrix i j)))

/-- Actual CFC square root, with no algebraic spectral basis hypothesis. -/
theorem positive_sqrt_algebraic (G : UnaryMatrix) (hG : G.PosDef)
    (hGa : AlgebraicMatrix G) : AlgebraicMatrix (CFC.sqrt G) := by
  have hn : 0 ≤ G := hG.posSemidef.nonneg
  have hs : (CFC.sqrt G).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hu : IsUnit (CFC.sqrt G) := (CFC.isUnit_sqrt_iff G hn).mpr hG.isUnit
  have hpos : (CFC.sqrt G).PosDef := hs.posDef_iff_isUnit.mpr hu
  apply algebraic_unary_of_positive_square (CFC.sqrt G) hpos
  rw [CFC.sqrt_mul_sqrt_self G hn]
  exact hGa

end
end AdditiveDichotomyRebuild.NativeAlgebraicPauliLine
