import AdditiveDichotomyRebuild.NativeParityNativeZConjugates
import AdditiveDichotomyRebuild.NativeTetrahedralNormalizer
import AdditiveDichotomyRebuild.EquatorialYCoordinates

/-! A common one-site Pauli frame containing the physical Z axis can
be oriented to fix Z exactly, with all tensor Pauli signs retained. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics CommonUnaryFrame GlobalCommonDiagonal OneSiteOverlapRigidity
open LocalPauliLineClassification PortTensorFactorization PauliSamplingCoordinates
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open MainDichotomySpecification StandardQuantumGateInverse StandardUnaryFlow
open EquatorialYCoordinates TensorFrameReflection
open scoped BigOperators Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def lineIndex : LineLabel → Fin 4
  | .identity => 0
  | .first => 3
  | .second => 1
  | .third => 2

private def lineSign : LineLabel → ℝ
  | .third => -1
  | _ => 1

private theorem lineSign_sq (l : LineLabel) : lineSign l ^ 2 = 1 := by
  cases l <;> norm_num [lineSign]

private theorem standardLineGenerator_eq_pauli (l : LineLabel) :
    standardLineGenerator l = (lineSign l : ℂ) • unaryPauli (lineIndex l) := by
  cases l <;> simp [standardLineGenerator, lineSign, lineIndex, unaryPauli]

private theorem tensor_signed_pauli {n : ℕ} (r : Fin n → ℝ) (q : Label n) :
    tensorFactors (fun i => (r i : ℂ) • unaryPauli (q i)) =
      ((∏ i, r i : ℝ) : ℂ) • pauli q := by
  ext y x
  simp [tensorFactors, pauli, tensor, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

private theorem cast_sign_sq (r : ℝ) (h : r = 1 ∨ r = -1) : r ^ 2 = 1 := by
  rcases h with rfl | rfl <;> norm_num

private theorem signed_prod {ι : Type*} [Fintype ι] (r : ι → ℝ) (h : ∀ i, r i ^ 2 = 1) :
    (∏ i, r i) ^ 2 = 1 := by
  rw [← Finset.prod_pow]
  simp [h]

private theorem signed_pauli_of_line_tensor {n : ℕ} (l : Fin n → LineLabel) :
    ∃ q : Label n, ∃ r : ℝ, r ^ 2 = 1 ∧
      tensorFactors (fun i => standardLineGenerator (l i)) = (r : ℂ) • pauli q := by
  refine ⟨fun i => lineIndex (l i), ∏ i, lineSign (l i), signed_prod _ (fun i => lineSign_sq (l i)), ?_⟩
  simp_rw [standardLineGenerator_eq_pauli]
  exact tensor_signed_pauli _ _

private theorem inFrame_composeFrame {n : ℕ} (V W : UnaryFrame) (A : QubitMatrix n) :
    inFrame (composeFrame V W) A = inFrame W (inFrame V A) := by
  simp [inFrame, composeFrame, tensorPower_mul, Matrix.conjTranspose_mul, mul_assoc]

private theorem unaryConj_neg (V : UnaryFrame) (A : UnaryMatrix) :
    unaryConj V (-A) = -unaryConj V A := by
  simp [unaryConj]

private def PreservesSignedUnaryPaulis (V : UnaryFrame) : Prop :=
  ∀ j : Fin 4, ∃ k : Fin 4, ∃ r : ℝ, r ^ 2 = 1 ∧
    unaryConj V (unaryPauli j) = (r : ℂ) • unaryPauli k

private theorem preserves_identity : PreservesSignedUnaryPaulis identityFrame := by
  intro j
  exact ⟨j, 1, by norm_num, by simp⟩

private theorem preserves_compose {V W : UnaryFrame} (hV : PreservesSignedUnaryPaulis V)
    (hW : PreservesSignedUnaryPaulis W) : PreservesSignedUnaryPaulis (composeFrame V W) := by
  intro j
  obtain ⟨k, r, hr, hj⟩ := hV j
  obtain ⟨l, t, ht, hk⟩ := hW k
  refine ⟨l, r*t, by rw [mul_pow, hr, ht, mul_one], ?_⟩
  rw [unaryConj_compose, hj, unaryConj_smul, hk, smul_smul]
  push_cast
  rfl

private def HFrame : UnaryFrame := ⟨unaryH, unaryH_isUnitary⟩

private theorem HFrame_Z : unaryConj HFrame pauliZ = pauliX := by
  simpa [HFrame, unaryConj, unaryAd, unaryH_adjoint] using hadamard_pauliZ

private theorem HFrame_X : unaryConj HFrame pauliX = pauliZ := by
  simpa [HFrame, unaryConj, unaryAd, unaryH_adjoint] using hadamard_pauliX

private theorem HFrame_Y : unaryConj HFrame pauliY = -pauliY := by
  simpa [HFrame, unaryConj, unaryAd, unaryH_adjoint] using NativeTetrahedral.hadamard_pauliY

private theorem preserves_HFrame : PreservesSignedUnaryPaulis HFrame := by
  intro j
  fin_cases j
  · exact ⟨0, 1, by norm_num, by simp [unaryPauli]⟩
  · exact ⟨3, 1, by norm_num, by simp [unaryPauli, HFrame_X]⟩
  · exact ⟨2, -1, by norm_num, by simp [unaryPauli, HFrame_Y]⟩
  · exact ⟨1, 1, by norm_num, by simp [unaryPauli, HFrame_Z]⟩

private theorem phaseToX_X : unaryConj phaseToX pauliX = -pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unaryConj, phaseToX, phaseFrame, phaseCorrection, pauliX, pauliY,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private theorem preserves_phaseToX : PreservesSignedUnaryPaulis phaseToX := by
  intro j
  fin_cases j
  · exact ⟨0, 1, by norm_num, by simp [unaryPauli]⟩
  · exact ⟨2, -1, by norm_num, by simp [unaryPauli, phaseToX_X]⟩
  · exact ⟨1, 1, by norm_num, by simp [unaryPauli, phaseToX_Y]⟩
  · exact ⟨3, 1, by norm_num, by simp [unaryPauli, phaseToX, phaseFrame_fixes_Z]⟩

private def XFrame : UnaryFrame where
  matrix := pauliX
  unitary := by
    have h := unaryPauli_square (1 : Fin 4)
    have h' := unaryPauli_hermitian (1 : Fin 4)
    change pauliX * pauliX = 1 at h
    change pauliX.conjTranspose = pauliX at h'
    exact ⟨by rw [h', h], by rw [h', h]⟩

private theorem XFrame_X : unaryConj XFrame pauliX = pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [XFrame, unaryConj, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private theorem XFrame_Y : unaryConj XFrame pauliY = -pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [XFrame, unaryConj, pauliX, pauliY, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]

private theorem XFrame_Z : unaryConj XFrame pauliZ = -pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [XFrame, unaryConj, pauliX, pauliZ, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]

private theorem preserves_XFrame : PreservesSignedUnaryPaulis XFrame := by
  intro j
  fin_cases j
  · exact ⟨0, 1, by norm_num, by simp [unaryPauli]⟩
  · exact ⟨1, 1, by norm_num, by simp [unaryPauli, XFrame_X]⟩
  · exact ⟨2, -1, by norm_num, by simp [unaryPauli, XFrame_Y]⟩
  · exact ⟨3, -1, by norm_num, by simp [unaryPauli, XFrame_Z]⟩

private theorem correction_frame (j : Fin 4) (hj : j ≠ 0) (r : ℝ) (hr : r ^ 2 = 1) :
    ∃ W : UnaryFrame, PreservesSignedUnaryPaulis W ∧
      unaryConj W ((r : ℂ) • unaryPauli j) = pauliZ := by
  have hex : ∃ W : UnaryFrame, PreservesSignedUnaryPaulis W ∧
      unaryConj W (unaryPauli j) = pauliZ := by
    fin_cases j
    · exact False.elim (hj rfl)
    · exact ⟨HFrame, preserves_HFrame, HFrame_X⟩
    · exact ⟨composeFrame phaseToX HFrame, preserves_compose preserves_phaseToX preserves_HFrame,
        by rw [unaryConj_compose]; simp [unaryPauli, phaseToX_Y, HFrame_X]⟩
    · exact ⟨identityFrame, preserves_identity, unaryConj_identity _⟩
  obtain ⟨W, hW, he⟩ := hex
  rcases sq_eq_one_iff.mp hr with rfl | rfl
  · exact ⟨W, hW, by simpa using he⟩
  · exact ⟨composeFrame W XFrame, preserves_compose hW preserves_XFrame, by
      rw [unaryConj_compose, unaryConj_smul, he, unaryConj_smul, XFrame_Z]
      simp⟩

private theorem inFrame_signed_pauli {V : UnaryFrame} (hV : PreservesSignedUnaryPaulis V)
    {n : ℕ} (q : Label n) : ∃ p : Label n, ∃ r : ℝ, r ^ 2 = 1 ∧
      inFrame V (pauli q) = (r : ℂ) • pauli p := by
  choose p r hr he using fun i : Fin n => hV (q i)
  refine ⟨p, ∏ i, r i, signed_prod r hr, ?_⟩
  change inFrame V (tensorFactors (fun i => unaryPauli (q i))) = _
  rw [inFrame_tensorFactors]
  simp_rw [he]
  exact tensor_signed_pauli r p

theorem inFrame_zPauli_of_unary_Z (V : UnaryFrame) (hV : unaryConj V pauliZ = pauliZ)
    {n : ℕ} (j : Fin n) : inFrame V (zPauli j) = zPauli j := by
  rw [← siteOperator_pauliZ, inFrame_siteOperator, hV]

theorem diagonal_of_unary_Z_fixed (V : UnaryFrame) (hV : unaryConj V pauliZ = pauliZ) :
    CommonUnaryFrame.IsDiagonal V.matrix := by
  have hc : pauliZ * V.matrix = V.matrix * pauliZ := by
    have he := congrArg (fun M : UnaryMatrix => V.matrix * M) hV
    rw [unaryConj, ← mul_assoc, ← mul_assoc, V.unitary.2, one_mul] at he
    exact he
  intro i j hij
  have he := congrArg (fun M : UnaryMatrix => M i j) hc
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · change V.matrix 0 1 = 0
    norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two] at he
    linear_combination he / 2
  · change V.matrix 1 0 = 0
    norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two] at he
    linear_combination -he / 2
  · exact (hij rfl).elim

private theorem native_zero_Z_axis (G : GateLibrary) (V : UnaryFrame) (p : Label 1) (r : ℝ)
    (he : inFrame V (nativeZMatrix G none) = (r : ℂ) • pauli p) :
    unaryConj V pauliZ = (r : ℂ) • unaryPauli (p 0) := by
  change inFrame V (zPauli (0 : Fin 1)) = _ at he
  rw [← siteOperator_pauliZ, inFrame_siteOperator] at he
  ext b c
  have h := congrArg (fun M : QubitMatrix 1 => M (fun _ => b) (fun _ => c)) he
  simpa [siteOperator, siteFactors, tensorFactors, pauli, tensor, Matrix.smul_apply] using h

/-- From any common signed Pauli frame for the original Z conjugates,
choose one diagonal unary frame fixing the physical Z axis. -/
theorem exists_Z_aligned_nativePauli_frame (G : GateLibrary)
    (h : HasCommonSignedPauliTensorFrame (nativeZWidth G) (nativeZMatrix G)) :
    ∃ V : UnaryFrame, CommonUnaryFrame.IsDiagonal V.matrix ∧ unaryConj V pauliZ = pauliZ ∧
      ∀ t : NativeZIndex G, ∃ q : Label (nativeZWidth G t), ∃ c : ℝ,
        (c = 1 ∨ c = -1) ∧ inFrame V (nativeZMatrix G t) = (c : ℂ) • pauli q := by
  obtain ⟨V, hV⟩ := h
  have hx (t : NativeZIndex G) : ∃ q : Label (nativeZWidth G t), ∃ r : ℝ, r ^ 2 = 1 ∧
      inFrame V (nativeZMatrix G t) = (r : ℂ) • pauli q := by
    obtain ⟨l, r, hr, hl⟩ := hV t
    obtain ⟨q, a, ha, he⟩ := signed_pauli_of_line_tensor l
    refine ⟨q, r*a, by rw [mul_pow, cast_sign_sq r hr, ha, one_mul], ?_⟩
    rw [hl, he, smul_smul]
    push_cast
    rfl
  obtain ⟨q, r, hr, hq⟩ := hx none
  have ha := native_zero_Z_axis G V q r hq
  have hq0 : q (0 : Fin 1) ≠ 0 := by
    intro h0
    rw [h0, show unaryPauli (0 : Fin 4) = 1 from rfl] at ha
    have ht (A : UnaryMatrix) : Matrix.trace (unaryConj V A) = Matrix.trace A := by
      rw [unaryConj, Matrix.trace_mul_comm, ← mul_assoc, V.unitary.2, one_mul]
    have htr := congrArg Matrix.trace ha
    rw [ht] at htr
    have hr0 : r = 0 := by
      norm_num [Matrix.trace, Fin.sum_univ_two, pauliZ, Matrix.smul_apply] at htr
      linarith
    rw [hr0] at hr
    norm_num at hr
  obtain ⟨W, hW, hWZ⟩ := correction_frame (q (0 : Fin 1)) hq0 r hr
  have hfix : unaryConj (composeFrame V W) pauliZ = pauliZ := by
    rw [unaryConj_compose, ha, hWZ]
  refine ⟨composeFrame V W, diagonal_of_unary_Z_fixed _ hfix, hfix, ?_⟩
  intro t
  obtain ⟨p, a, ha, hp⟩ := hx t
  obtain ⟨j, b, hb, hj⟩ := inFrame_signed_pauli hW p
  refine ⟨j, a*b, sq_eq_one_iff.mp (by rw [mul_pow, ha, hb, mul_one]), ?_⟩
  rw [inFrame_composeFrame, hp, CommonUnaryFrame.inFrame_smul, hj, smul_smul]
  push_cast
  rfl

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
