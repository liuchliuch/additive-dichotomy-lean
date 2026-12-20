import AdditiveDichotomyRebuild.NativeAlgebraicPauliLinePolarSqrt

/-! Homogeneous tensor powers preserve positivity and positive square
roots. Consequently an operator commuting with a tensor Gram matrix
commutes with its tensor positive square root. All tensor powers are the
literal physical entrywise products used by the original gate semantics. -/
namespace AdditiveDichotomyRebuild.NativeAlgebraicPauliLine
open GateSemantics TensorFrameReflection
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem tensorPower_posSemidef (G : UnaryMatrix) (hG : G.PosSemidef) (n : ℕ) :
    (tensorPower G n).PosSemidef := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.nonneg
  apply Matrix.nonneg_iff_posSemidef.mp
  apply CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr
  refine ⟨tensorPower B n,?_⟩
  change tensorPower G n=(tensorPower B n).conjTranspose*tensorPower B n
  rw [← tensorPower_conjTranspose,← tensorPower_mul]
  exact congrArg (fun A : UnaryMatrix => tensorPower A n) hB

theorem tensorPower_sqrt (G : UnaryMatrix) (hG : G.PosSemidef) (n : ℕ) :
    tensorPower (CFC.sqrt G) n = CFC.sqrt (tensorPower G n) := by
  have hsq : tensorPower (CFC.sqrt G) n*tensorPower (CFC.sqrt G) n=tensorPower G n := by
    rw [← tensorPower_mul,CFC.sqrt_mul_sqrt_self G hG.nonneg]
  have hs : (CFC.sqrt G).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  exact (CFC.sqrt_unique hsq (tensorPower_posSemidef _ hs n).nonneg).symm

/-- The commutation needed for polar unitary transport is a consequence
of actual Gram-matrix commutation, with no spectral-coordinate input. -/
theorem commuting_tensorPower_sqrt (G : UnaryMatrix) (hG : G.PosSemidef) (n : ℕ)
    (C : QubitMatrix n) (hcomm : Commute (tensorPower G n) C) :
    Commute (tensorPower (CFC.sqrt G) n) C := by
  rw [tensorPower_sqrt G hG n]
  exact hcomm.cfcₙ_nnreal NNReal.sqrt

end
end AdditiveDichotomyRebuild.NativeAlgebraicPauliLine
