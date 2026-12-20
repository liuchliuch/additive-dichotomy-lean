import AdditiveDichotomyRebuild.NativeWordBracketCoordinatesGram

/-! Stability of the literal real trace Gram matrix in the Euclidean
operator norm. The fixed trace-functional bound is selected from the
actual finite-dimensional continuous linear map. -/
namespace AdditiveDichotomyRebuild.NativeFixedMatrixGramError
open NativeWordBracketCoordinates
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def traceCLM : Matrix ι ι ℂ →L[ℂ] ℂ :=
  (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap

def traceBound (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ :=
  1+‖traceCLM (ι := ι)‖

theorem traceBound_pos : 0 < traceBound ι := by unfold traceBound; positivity

theorem norm_trace_le (A : Matrix ι ι ℂ) :
    ‖Matrix.trace A‖ ≤ traceBound ι*‖A‖ := by
  have h := (traceCLM (ι := ι)).le_opNorm A
  change ‖Matrix.trace A‖ ≤ ‖traceCLM (ι := ι)‖*‖A‖ at h
  apply h.trans
  unfold traceBound
  nlinarith [norm_nonneg A]

theorem real_trace_inner_error (A B C D : Matrix ι ι ℂ) :
    |(Matrix.trace (A.conjTranspose*B)).re-(Matrix.trace (C.conjTranspose*D)).re| ≤
      traceBound ι*(‖A-C‖*‖B‖+‖C‖*‖B-D‖) := by
  have he : A.conjTranspose*B-C.conjTranspose*D =
      (A-C).conjTranspose*B+C.conjTranspose*(B-D) := by
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  have hn : ‖A.conjTranspose*B-C.conjTranspose*D‖ ≤ ‖A-C‖*‖B‖+‖C‖*‖B-D‖ := by
    rw [he]
    apply (norm_add_le _ _).trans
    have h := add_le_add (norm_mul_le (A-C).conjTranspose B)
      (norm_mul_le C.conjTranspose (B-D))
    simpa only [show ‖(A-C).conjTranspose‖=‖A-C‖ from norm_star _,
      show ‖C.conjTranspose‖=‖C‖ from norm_star _] using h
  calc
    _ = |(Matrix.trace (A.conjTranspose*B-C.conjTranspose*D)).re| := by
      rw [Matrix.trace_sub,Complex.sub_re]
    _ ≤ ‖Matrix.trace (A.conjTranspose*B-C.conjTranspose*D)‖ := Complex.abs_re_le_norm _
    _ ≤ traceBound ι*‖A.conjTranspose*B-C.conjTranspose*D‖ := norm_trace_le _
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (traceBound_pos.le)

theorem traceGram_entry_error {r : ℕ} (E F : Fin r → Matrix ι ι ℂ)
    (R S ε : ℝ) (_hR : 0≤R) (hS : 0≤S) (hε : 0≤ε)
    (hE : ∀ i, ‖E i‖≤R) (hF : ∀ i, ‖F i‖≤S)
    (hclose : ∀ i, ‖E i-F i‖≤ε) (i j : Fin r) :
    |traceGram E i j-traceGram F i j| ≤ traceBound ι*(R+S)*ε := by
  apply (real_trace_inner_error (E i) (E j) (F i) (F j)).trans
  have h₁ := mul_le_mul (hclose i) (hE j) (norm_nonneg _) hε
  have h₂ := mul_le_mul (hF i) (hclose j) (norm_nonneg _) hS
  have hsum := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (traceBound_pos (ι := ι)).le
  convert hsum using 1; ring

end
end AdditiveDichotomyRebuild.NativeFixedMatrixGramError
