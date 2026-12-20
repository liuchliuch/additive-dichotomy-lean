import AdditiveDichotomyRebuild.HomogeneousPowerActivationComponentTerminal
import AdditiveDichotomyRebuild.HomogeneousPowerActivationSliceBridge
import AdditiveDichotomyRebuild.ProductProjectorTomography

/-! The fixed diagonal phase taking X to Y, with literal computational-pin
and local-projection transport. No coordinate-change operation is postulated
as an available control. The transport identities expose the actual Y
brackets and computational pins used by the eventual finite recipes. -/
namespace AdditiveDichotomyRebuild.EquatorialYCoordinates
open GateSemantics CommonUnaryFrame GlobalCommonDiagonal PortTensorFactorization
open OneSitePauliAlgebra hiding UnaryMatrix
open HomogeneousPowerActivation ComputationalSlicing
open TransverseControlReduction (hermitianBracket)
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def phaseToY : UnaryFrame := phaseFrame Complex.I (by simp)
def phaseToX : UnaryFrame := phaseFrame (-Complex.I) (by simp)

theorem phaseToY_X : unaryConj phaseToY pauliX = pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unaryConj, phaseToY, phaseFrame, phaseCorrection, pauliX, pauliY,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

theorem phaseToY_Y : unaryConj phaseToY pauliY = -pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unaryConj, phaseToY, phaseFrame, phaseCorrection, pauliX, pauliY,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

theorem phaseToX_Y : unaryConj phaseToX pauliY = pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unaryConj, phaseToX, phaseFrame, phaseCorrection, pauliX, pauliY,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

@[simp] theorem phaseToY_Z : unaryConj phaseToY pauliZ = pauliZ := by
  exact phaseFrame_fixes_Z _ _

def frameLinear (V : UnaryFrame) (n : ℕ) : QubitMatrix n →ₗ[ℂ] QubitMatrix n where
  toFun := inFrame V
  map_add' A B := by simp [inFrame, mul_add, add_mul]
  map_smul' c A := by simp [inFrame, mul_smul_comm, smul_mul_assoc]

@[simp] theorem inFrame_add (V : UnaryFrame) {n : ℕ} (A B : QubitMatrix n) :
    inFrame V (A+B) = inFrame V A + inFrame V B := (frameLinear V n).map_add A B
@[simp] theorem inFrame_sub (V : UnaryFrame) {n : ℕ} (A B : QubitMatrix n) :
    inFrame V (A-B) = inFrame V A - inFrame V B := (frameLinear V n).map_sub A B
@[simp] theorem inFrame_zero (V : UnaryFrame) (n : ℕ) :
    inFrame V (0 : QubitMatrix n) = 0 := (frameLinear V n).map_zero

theorem inFrame_hermitian (V : UnaryFrame) {n : ℕ} {A : QubitMatrix n}
    (hA : A.conjTranspose = A) : (inFrame V A).conjTranspose = inFrame V A := by
  simp [inFrame, Matrix.conjTranspose_mul, hA, mul_assoc]

theorem phase_frames_adjoint : phaseToX.matrix = phaseToY.matrix.conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseToX, phaseToY, phaseFrame, phaseCorrection, Matrix.conjTranspose_apply]

theorem tensor_phase_adjoint (n : ℕ) :
    tensorPower phaseToX.matrix n = (tensorPower phaseToY.matrix n).conjTranspose := by
  change tensorFactors (fun _ : Fin n => phaseToX.matrix) =
    (tensorFactors (fun _ : Fin n => phaseToY.matrix)).conjTranspose
  rw [tensorFactors_conjTranspose]
  simp_rw [phase_frames_adjoint]

theorem inFrame_phase_inverse {n : ℕ} (A : QubitMatrix n) :
    inFrame phaseToY (inFrame phaseToX A) = A := by
  have hV := TensorFrameReflection.tensorPower_isUnitary phaseToY.unitary n
  simp only [inFrame, tensor_phase_adjoint, Matrix.conjTranspose_conjTranspose]
  calc
    _ = ((tensorPower phaseToY.matrix n).conjTranspose * tensorPower phaseToY.matrix n) *
        A * ((tensorPower phaseToY.matrix n).conjTranspose * tensorPower phaseToY.matrix n) := by
      simp only [mul_assoc]
    _ = A := by rw [hV.1]; simp

def bitPhase (b : Bit) : ℂ := if b = 0 then 1 else -Complex.I

theorem phaseToY_diagonal : phaseToY.matrix = Matrix.diagonal bitPhase := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseToY, phaseFrame, phaseCorrection, Matrix.diagonal, bitPhase]

theorem tensor_phase_diagonal (n : ℕ) :
    tensorPower phaseToY.matrix n = Matrix.diagonal (fun x : Bits n => ∏ j, bitPhase (x j)) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [tensorPower, phaseToY_diagonal, Matrix.diagonal]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    rw [Matrix.diagonal_apply_ne _ h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [phaseToY_diagonal, Matrix.diagonal, hi]

theorem inFrame_phase_apply {n : ℕ} (A : QubitMatrix n) (y x : Bits n) :
    inFrame phaseToY A y x = (star (∏ j, bitPhase (y j))) * A y x *
      (∏ j, bitPhase (x j)) := by
  simp [inFrame, tensor_phase_diagonal, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal, apply_ite]

/-- The diagonal change of coordinates commutes with each literal pin and
identity reinsertion. Thus no noncomputational endpoint is hidden here. -/
theorem inFrame_phase_wirePin {n : ℕ} (i : Fin n) (b : Bit) (A : QubitMatrix n) :
    inFrame phaseToY (wirePin i b A) = wirePin i b (inFrame phaseToY A) := by
  classical
  ext y x
  simp only [inFrame_phase_apply, wirePin]
  by_cases h : y i = x i
  · simp only [h, ite_true]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ (fun j => bitPhase (x j)) (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ (fun j => bitPhase (Function.update y i b j)) (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ (fun j => bitPhase (Function.update x i b j)) (Finset.mem_univ i)]
    have hup (v : Bits n) :
        (∏ j ∈ Finset.univ.erase i, bitPhase (Function.update v i b j)) =
        ∏ j ∈ Finset.univ.erase i, bitPhase (v j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hup, hup]
    simp only [Function.update_self, h, star_mul]
    generalize x i = a
    fin_cases a <;> fin_cases b <;> simp [bitPhase] <;> ring_nf <;> simp [Complex.I_sq]
  · simp [h]

theorem inFrame_phase_wireProjectI {n : ℕ} (i : Fin n) (A : QubitMatrix n) :
    inFrame phaseToY (wireProjectI i A) = wireProjectI i (inFrame phaseToY A) := by
  rw [wireProjectI_eq_pins, inFrame_smul, inFrame_add,
    inFrame_phase_wirePin, inFrame_phase_wirePin, wireProjectI_eq_pins]

theorem inFrame_bracket (V : UnaryFrame) {n : ℕ} (A B : QubitMatrix n) :
    inFrame V (hermitianBracket A B) = hermitianBracket (inFrame V A) (inFrame V B) := by
  simp only [hermitianBracket, inFrame_smul, inFrame_sub, inFrame_mul]

/-- The old Y coefficient slice becomes an actual Y bracket and a
computational pin in the physical Y-axis coordinates. -/
theorem inFrame_phase_wireSliceY {n : ℕ} (i : Fin n) (A : QubitMatrix n) :
    inFrame phaseToY (wireSlice i 2 A) = (1 / 2 : ℂ) •
      wirePin i 0 (hermitianBracket (inFrame phaseToY A) (siteOperator i pauliY)) := by
  have he : wireSlice i 2 A = (1 / 2 : ℂ) •
      wirePin i 0 (hermitianBracket A (siteOperator i pauliX)) := by
    rw [wirePin_bracket_siteX, smul_smul]
    norm_num
  rw [he, inFrame_smul, inFrame_phase_wirePin, inFrame_bracket,
    inFrame_siteOperator, phaseToY_X]

theorem inFrame_phase_wireSliceZ {n : ℕ} (i : Fin n) (A : QubitMatrix n) :
    inFrame phaseToY (wireSlice i 3 A) = (1 / 2 : ℂ) •
      (wirePin i 0 (inFrame phaseToY A) - wirePin i 1 (inFrame phaseToY A)) := by
  rw [wireSlice_Z_eq_pins, inFrame_smul, inFrame_sub,
    inFrame_phase_wirePin, inFrame_phase_wirePin]

end
end AdditiveDichotomyRebuild.EquatorialYCoordinates
