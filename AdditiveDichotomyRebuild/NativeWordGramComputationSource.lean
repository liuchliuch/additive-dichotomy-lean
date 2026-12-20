import AdditiveDichotomyRebuild.NativeWordBracketComputation
import AdditiveDichotomyRebuild.NativeWordBracketCoordinatesGram

/-! The Gram matrix computed from indexed numerical brackets has the exact
original signed-word trace Gram matrix as its source. Reindexing preserves
trace, and scalar extension preserves its determinant and literal inverse. -/
namespace AdditiveDichotomyRebuild.NativeWordGramComputation
open GateSemantics PositiveWordSubstitution NativeLocalMatrixLog
open NativeWordBracketCoordinates NativeWordBracketComputation NativeWordLogComputation
open BinaryFiniteAlgebraicMatrixLog
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

def realGram {G : GateLibrary} {n r : ℕ} (u v : Fin r → SignedWord G n) :
    Matrix (Fin r) (Fin r) ℝ :=
  traceGram (fun i => wordLogBracket (u i) (v i))

def complexGram {G : GateLibrary} {n r : ℕ} (u v : Fin r → SignedWord G n) :
    Matrix (Fin r) (Fin r) ℂ := (realGram u v).map (algebraMap ℝ ℂ)

def indexedBracketFamily {G : GateLibrary} {n r : ℕ} (u v : Fin r → SignedWord G n) :
    Fin r → Matrix (Fin (Fintype.card (Bits n))) (Fin (Fintype.card (Bits n))) ℂ :=
  fun i => indexedMatrix (wordLogBracket (u i) (v i))

theorem trace_indexedMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Matrix.trace (indexedMatrix A) = Matrix.trace A := by
  change (∑ i : Fin (Fintype.card ι), A ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm i)) =
    ∑ i : ι, A i i
  exact Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => A i i)

theorem indexedMatrix_adjoint_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    (indexedMatrix A).conjTranspose*indexedMatrix B = indexedMatrix (A.conjTranspose*B) := by
  change star (indexEquiv ι A)*indexEquiv ι B = indexEquiv ι (star A*B)
  rw [map_mul,map_star]

theorem traceGram_indexed_eq {G : GateLibrary} {n r : ℕ} (u v : Fin r → SignedWord G n) :
    traceGram (indexedBracketFamily u v) = realGram u v := by
  ext i j
  change (Matrix.trace ((indexedMatrix (wordLogBracket (u i) (v i))).conjTranspose*
      indexedMatrix (wordLogBracket (u j) (v j)))).re =
    (Matrix.trace ((wordLogBracket (u i) (v i)).conjTranspose*wordLogBracket (u j) (v j))).re
  rw [indexedMatrix_adjoint_mul,trace_indexedMatrix]

theorem complexGram_eq_indexed {G : GateLibrary} {n r : ℕ} (u v : Fin r → SignedWord G n) :
    complexGram u v = (traceGram (indexedBracketFamily u v)).map (algebraMap ℝ ℂ) := by
  rw [traceGram_indexed_eq]
  rfl

theorem complexGram_apply {G : GateLibrary} {n r : ℕ} (u v : Fin r → SignedWord G n)
    (i j : Fin r) : complexGram u v i j =
      ((Matrix.trace ((indexedBracketFamily u v i).conjTranspose*indexedBracketFamily u v j)).re:ℂ) := by
  rw [complexGram_eq_indexed]
  rfl

theorem indexed_bracket_norm_le {G : GateLibrary} {n : ℕ} (u v : SignedWord G n)
    (hu : operatorNorm (evaluateSigned u-1) ≤ 1/2)
    (hv : operatorNorm (evaluateSigned v-1) ≤ 1/2) :
    ‖indexedMatrix (wordLogBracket u v)‖ ≤ 2 := by
  rw [indexed_wordLogBracket]
  have hU := indexedWordLog_norm_le u hu
  have hV := indexedWordLog_norm_le v hv
  calc
    _ ≤ ‖indexedWordLog u*indexedWordLog v‖+‖indexedWordLog v*indexedWordLog u‖ := norm_sub_le _ _
    _ ≤ ‖indexedWordLog u‖*‖indexedWordLog v‖+‖indexedWordLog v‖*‖indexedWordLog u‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ (3/4:ℝ)*(3/4)+(3/4:ℝ)*(3/4) := add_le_add
      (mul_le_mul hU hV (norm_nonneg _) (by norm_num))
      (mul_le_mul hV hU (norm_nonneg _) (by norm_num))
    _ ≤ _ := by norm_num

theorem complexGram_det_ne_zero {G : GateLibrary} {n r : ℕ} (u v : Fin r → SignedWord G n)
    (hdet : (realGram u v).det ≠ 0) : (complexGram u v).det ≠ 0 := by
  have he := (algebraMap ℝ ℂ).map_det (realGram u v)
  change algebraMap ℝ ℂ (realGram u v).det = (complexGram u v).det at he
  intro hzero
  apply hdet
  apply (algebraMap ℝ ℂ).injective
  simpa only [map_zero] using he.trans hzero

theorem complexGram_inverse {G : GateLibrary} {n r : ℕ} (u v : Fin r → SignedWord G n)
    (hdet : (realGram u v).det ≠ 0) :
    (complexGram u v)⁻¹ = ((realGram u v)⁻¹).map (algebraMap ℝ ℂ) := by
  apply Matrix.inv_eq_right_inv
  have hr := Matrix.mul_nonsing_inv (realGram u v) (isUnit_iff_ne_zero.mpr hdet)
  let f : Matrix (Fin r) (Fin r) ℝ →+* Matrix (Fin r) (Fin r) ℂ := (algebraMap ℝ ℂ).mapMatrix
  have hc := congrArg f hr
  simp only [map_mul,map_one] at hc
  exact hc

end
end AdditiveDichotomyRebuild.NativeWordGramComputation
