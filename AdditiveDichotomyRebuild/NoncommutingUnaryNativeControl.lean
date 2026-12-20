import AdditiveDichotomyRebuild.NoncommutingUnaryGeneration
import AdditiveDichotomyRebuild.EncodedDualRailControls

/-! # All unary native mathematical controls from two noncommuting controls

Scalar Hermitian controls use the actual empty native word and one unit
comparison phase. The remaining controls use the proved real linear
coordinates and exactly the existing sum, scalar and bracket constructions.
The one-bit-function and literal two-coordinate matrix bases are explicitly
reindexed here. No effective classical compiler is asserted.
-/

namespace AdditiveDichotomyRebuild.NoncommutingUnaryNativeControl

open GateSemantics OneSitePauliAlgebra WeakCompressionBounds
  NativeFreshAncillaComposition NativePolynomialCleanControl EncodedNativeLieControls
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

/-- The scalar skew identity has its exact scalar exponential. -/
theorem scalar_identity_flow (n : ℕ) (t : ℝ) :
    NormedSpace.exp (t • skewOperator (1 : QubitMatrix n)) =
      Complex.exp ((t : ℂ) * Complex.I) • (1 : Operator (Bits n)) := by
  letI : NormedAlgebra ℚ (Operator (Bits n)) := .restrictScalars ℚ ℂ _
  have h := NormedSpace.map_exp (algebraMap ℂ (Operator (Bits n)))
    (continuous_algebraMap ℂ (Operator (Bits n))) ((t : ℂ) * Complex.I)
  simp only [Algebra.algebraMap_eq_smul_one, ← Complex.exp_eq_exp_ℂ] at h
  rw [skewOperator, map_smul, map_one]
  have ht : t • (Complex.I • (1 : Operator (Bits n))) =
      ((t : ℂ) * Complex.I) • (1 : Operator (Bits n)) := by
    rw [← smul_assoc, Complex.real_smul]
  rw [ht]
  exact h.symm

/-- A literal empty positive native word realizes the scalar flow up to its
unit comparison phase, with zero error, zero gates and zero auxiliaries. -/
theorem empty_scalar_identity_approximates (G : GateLibrary) (n : ℕ) (t : ℝ) :
    (NativeBlock.identity G n).Approximates
      (NormedSpace.exp (t • skewOperator (1 : QubitMatrix n))) 0 := by
  refine ⟨Complex.exp (-(t : ℂ) * Complex.I), ?_, ?_⟩
  · simpa only [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-t)
  · have hp : Complex.exp (-(t : ℂ) * Complex.I) *
        Complex.exp ((t : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
    rw [scalar_identity_flow, smul_smul, hp, one_smul,
      NativeBlock.operator, NativeBlock.block_identity, map_one, sub_self, norm_zero]

/-- Scalar identity is available over every native library without any
primitive simulation premise, even the empty library. -/
theorem identity_native (G : GateLibrary) (n : ℕ) :
    PolynomialNativeCleanGenerator G (skewOperator (1 : QubitMatrix n)) := by
  refine ⟨?_, ?_⟩
  · change star (skewOperator (1 : QubitMatrix n)) = -skewOperator (1 : QubitMatrix n)
    simp only [skewOperator, map_smul, map_one, star_smul, star_one,
      Complex.star_def, Complex.conj_I]
    exact neg_smul Complex.I (1 : Operator (Bits n))
  · intro T _
    refine ⟨0, 0, ?_⟩
    intro t _ k hk
    refine ⟨NativeBlock.identity G n, ?_, by simp [NativeBlock.length, NativeBlock.identity],
      by simp [NativeBlock.identity]⟩
    exact approximates_mono (empty_scalar_identity_approximates G n t) (by positivity)

/-- Includes scalar zero; the witness construction never invokes an
external scalar-control or phase-control family. -/
theorem scalar_hermitian_native (G : GateLibrary) (n : ℕ) (r : ℝ) :
    PolynomialNativeCleanGenerator G (skewOperator ((r : ℂ) • (1 : QubitMatrix n))) := by
  have he : (r : ℂ) • (1 : QubitMatrix n) = r • (1 : QubitMatrix n) := by
    ext y x
    simp [Complex.real_smul]
  rw [he, skewOperator_real_smul]
  exact (identity_native G n).smul r

theorem zero_native (G : GateLibrary) (n : ℕ) :
    PolynomialNativeCleanGenerator G (0 : Operator (Bits n)) := by
  simpa [skewOperator] using scalar_hermitian_native G n 0

/-- The literal computational one-qubit basis is identified internally. -/
def oneBitEquiv : Bits 1 ≃ Bit where
  toFun x := x 0
  invFun b := fun _ => b
  left_inv x := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  right_inv _ := rfl

/-- Actual star-algebra reindexing from a 2-by-2 unary matrix to Bits 1. -/
def unaryMatrixEquiv : OneSitePauliAlgebra.UnaryMatrix ≃⋆ₐ[ℂ] QubitMatrix 1 :=
  { Matrix.reindexAlgEquiv ℂ ℂ oneBitEquiv.symm with
    map_smul' c U := by ext y x; rfl
    map_star' U := (Matrix.conjTranspose_reindex oneBitEquiv.symm oneBitEquiv.symm U).symm }

@[simp] theorem unaryMatrixEquiv_apply (A : OneSitePauliAlgebra.UnaryMatrix) (y x : Bits 1) :
    unaryMatrixEquiv A y x = A (y 0) (x 0) := rfl

@[simp] theorem unaryMatrixEquiv_bracket (A B : OneSitePauliAlgebra.UnaryMatrix) :
    unaryMatrixEquiv (TransverseControlReduction.hermitianBracket A B) =
      DualRailHopping.bracket (unaryMatrixEquiv A) (unaryMatrixEquiv B) := by
  simp only [TransverseControlReduction.hermitianBracket, DualRailHopping.bracket,
    map_smul, map_sub, map_mul]

/-- Full unary control in the literal unary matrix coordinates. The scalar
term is synthesized by the empty-word construction above. -/
theorem noncommuting_unary_native_control {G : GateLibrary} {A B : OneSitePauliAlgebra.UnaryMatrix}
    (hA : Hermitian A) (hB : Hermitian B) (hcomm : A * B ≠ B * A)
    (hAn : PolynomialNativeCleanGenerator G (skewOperator (unaryMatrixEquiv A)))
    (hBn : PolynomialNativeCleanGenerator G (skewOperator (unaryMatrixEquiv B)))
    (C : OneSitePauliAlgebra.UnaryMatrix) (hC : Hermitian C) :
    PolynomialNativeCleanGenerator G (skewOperator (unaryMatrixEquiv C)) := by
  obtain ⟨s, a, b, c, h⟩ :=
    NoncommutingUnaryGeneration.noncommuting_hermitian_generate hA hB hcomm C hC
  have hm := congrArg unaryMatrixEquiv h
  simp only [map_add, map_smul, map_one, unaryMatrixEquiv_bracket] at hm
  rw [hm, skewOperator_add, skewOperator_add, skewOperator_add]
  have hscale (r : ℝ) (M : QubitMatrix 1) :
      skewOperator ((r : ℂ) • M) = r • skewOperator M := by
    have he : (r : ℂ) • M = r • M := by
      ext y x
      simp [Complex.real_smul]
    rw [he, skewOperator_real_smul]
  rw [hscale a, hscale b, hscale c, skewOperator_bracket]
  exact (((scalar_hermitian_native G 1 s).add (hAn.smul a)).add (hBn.smul b)).add
    ((hAn.bracket hBn).smul c)

/-- Physical one-qubit endpoint: all inputs and the conclusion use the
same actual Bits 1 matrix space as native clean simulation. -/
theorem noncommuting_one_qubit_native_control {G : GateLibrary} {A B : QubitMatrix 1}
    (hA : A.conjTranspose = A) (hB : B.conjTranspose = B) (hcomm : A * B ≠ B * A)
    (hAn : PolynomialNativeCleanGenerator G (skewOperator A))
    (hBn : PolynomialNativeCleanGenerator G (skewOperator B))
    (C : QubitMatrix 1) (hC : C.conjTranspose = C) :
    PolynomialNativeCleanGenerator G (skewOperator C) := by
  let A' := unaryMatrixEquiv.symm A
  let B' := unaryMatrixEquiv.symm B
  let C' := unaryMatrixEquiv.symm C
  have hermitian_preimage (M : QubitMatrix 1) (hM : M.conjTranspose = M) :
      Hermitian (unaryMatrixEquiv.symm M) := by
    change star (unaryMatrixEquiv.symm M) = unaryMatrixEquiv.symm M
    rw [← map_star]
    exact congrArg unaryMatrixEquiv.symm hM
  have hcomm' : A' * B' ≠ B' * A' := by
    intro h
    apply hcomm
    have he := congrArg unaryMatrixEquiv h
    simpa [A', B', map_mul] using he
  have hAn' : PolynomialNativeCleanGenerator G (skewOperator (unaryMatrixEquiv A')) := by
    simpa [A'] using hAn
  have hBn' : PolynomialNativeCleanGenerator G (skewOperator (unaryMatrixEquiv B')) := by
    simpa [B'] using hBn
  simpa [C'] using noncommuting_unary_native_control
    (hermitian_preimage A hA) (hermitian_preimage B hB) hcomm'
    hAn' hBn' C' (hermitian_preimage C hC)

end
end AdditiveDichotomyRebuild.NoncommutingUnaryNativeControl
