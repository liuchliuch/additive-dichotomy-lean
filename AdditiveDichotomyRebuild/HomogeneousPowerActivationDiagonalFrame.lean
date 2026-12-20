import AdditiveDichotomyRebuild.HomogeneousPowerActivationControlClosure
import AdditiveDichotomyRebuild.SeededControlRecipe

/-! Arbitrary complex diagonal coordinate frames preserve the actual
computational endpoint operations. No algebraicity premise occurs here. -/
namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics CommonUnaryFrame TensorFrameReflection ComputationalSlicing
open OneSitePauliAlgebra hiding UnaryMatrix
open scoped BigOperators Matrix
noncomputable section

def IsDiagonalFrame (V : UnaryFrame) : Prop := ∀ i j : Bit, i ≠ j → V.matrix i j = 0

def adjointFrame (V : UnaryFrame) : UnaryFrame :=
  ⟨V.matrix.conjTranspose, conjTranspose_isUnitary V.unitary⟩

theorem adjointFrame_diagonal {V : UnaryFrame} (hV : IsDiagonalFrame V) :
    IsDiagonalFrame (adjointFrame V) := by
  intro i j hij
  simp [adjointFrame, Matrix.conjTranspose_apply, hV j i hij.symm]

theorem inFrame_adjoint_inverse (V : UnaryFrame) {n : ℕ} (A : QubitMatrix n) :
    inFrame (adjointFrame V) (inFrame V A) = A := by
  have hU := (tensorPower_isUnitary V.unitary n).2
  change (tensorPower V.matrix.conjTranspose n).conjTranspose *
    ((tensorPower V.matrix n).conjTranspose * A * tensorPower V.matrix n) *
      tensorPower V.matrix.conjTranspose n = A
  rw [tensorPower_conjTranspose, Matrix.conjTranspose_conjTranspose]
  calc
    _ = (tensorPower V.matrix n * (tensorPower V.matrix n).conjTranspose) * A *
      (tensorPower V.matrix n * (tensorPower V.matrix n).conjTranspose) := by simp [mul_assoc]
    _ = A := by rw [hU]; simp

theorem inFrame_inverse_adjoint (V : UnaryFrame) {n : ℕ} (A : QubitMatrix n) :
    inFrame V (inFrame (adjointFrame V) A) = A := by
  have h := inFrame_adjoint_inverse (adjointFrame V) A
  simpa [adjointFrame] using h

theorem inFrame_compose (V W : UnaryFrame) {n : ℕ} (A : QubitMatrix n) :
    inFrame (composeFrame V W) A = inFrame W (inFrame V A) := by
  simp [inFrame, composeFrame, tensorPower_mul, Matrix.conjTranspose_mul, mul_assoc]

theorem inFrame_add (V : UnaryFrame) {n : ℕ} (A B : QubitMatrix n) :
    inFrame V (A+B) = inFrame V A + inFrame V B := by
  simp [inFrame, mul_add, add_mul]

theorem inFrame_bracket (V : UnaryFrame) {n : ℕ} (A B : QubitMatrix n) :
    inFrame V (TransverseControlReduction.hermitianBracket A B) =
      TransverseControlReduction.hermitianBracket (inFrame V A) (inFrame V B) := by
  simp only [TransverseControlReduction.hermitianBracket, inFrame_smul]
  change Complex.I • inFrame V (A*B-B*A) = _
  have hsub (M N : QubitMatrix n) : inFrame V (M-N)=inFrame V M-inFrame V N := by
    simp [inFrame, mul_sub, sub_mul]
  rw [hsub, GlobalCommonDiagonal.inFrame_mul, GlobalCommonDiagonal.inFrame_mul]

theorem diagonalFrame_modulus {V : UnaryFrame} (hV : IsDiagonalFrame V) (b : Bit) :
    star (V.matrix b b) * V.matrix b b = 1 := by
  have h := congrArg (fun M : UnaryMatrix => M b b) V.unitary.1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  fin_cases b <;> simpa [Fin.sum_univ_two, hV 0 1 (by decide), hV 1 0 (by decide)] using h

theorem diagonalFrame_tensor {V : UnaryFrame} (hV : IsDiagonalFrame V) (n : ℕ) :
    tensorPower V.matrix n = Matrix.diagonal (fun x : Bits n => ∏ i, V.matrix (x i) (x i)) := by
  ext y x
  by_cases hyx : y = x
  · subst y
    simp [tensorPower]
  · have hi : ∃ i, y i ≠ x i := by simpa [funext_iff] using hyx
    obtain ⟨i,hi⟩ := hi
    simp only [Matrix.diagonal_apply_ne _ hyx, tensorPower]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hV _ _ hi)

theorem inFrame_diagonal_apply {V : UnaryFrame} (hV : IsDiagonalFrame V)
    {n : ℕ} (A : QubitMatrix n) (y x : Bits n) :
    inFrame V A y x =
      (∏ i, star (V.matrix (y i) (y i)) * V.matrix (x i) (x i)) * A y x := by
  rw [inFrame, diagonalFrame_tensor hV]
  simp [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Finset.prod_mul_distrib, map_prod, mul_comm, mul_left_comm]

/-- The common off-wire phase cancels because both endpoint strings pin
exactly the same complete computational bits. -/
theorem diagonalFrame_ratio_fill {V : UnaryFrame} (hV : IsDiagonalFrame V)
    {k n : ℕ} (p : Placement k n) (z : Bits n) (y x : Bits k) :
    (∏ w, star (V.matrix (fillPlacement p z y w) (fillPlacement p z y w)) *
      V.matrix (fillPlacement p z x w) (fillPlacement p z x w)) =
    ∏ i, star (V.matrix (y i) (y i)) * V.matrix (x i) (x i) := by
  symm
  apply Fintype.prod_of_injective p p.injective
  · intro w hw
    rw [fillPlacement_agreeOff p z y w hw, fillPlacement_agreeOff p z x w hw]
    exact diagonalFrame_modulus hV (z w)
  · intro i
    have hy := congrFun (restrict_fillPlacement p z y) i
    have hx := congrFun (restrict_fillPlacement p z x) i
    change fillPlacement p z y (p i) = y i at hy
    change fillPlacement p z x (p i) = x i at hx
    rw [hy,hx]

theorem inFrame_orderedCompression {V : UnaryFrame} (hV : IsDiagonalFrame V)
    {k n : ℕ} (p : Placement k n) (z : Bits n) (A : QubitMatrix n) :
    inFrame V (orderedCompression p z A) = orderedCompression p z (inFrame V A) := by
  ext y x
  simp only [inFrame_diagonal_apply hV, orderedCompression, Matrix.submatrix_apply]
  rw [diagonalFrame_ratio_fill hV]

theorem inFrame_hopping {V : UnaryFrame} (hV : IsDiagonalFrame V) :
    inFrame V DualRailHopping.hopping = DualRailHopping.hopping := by
  ext y x
  rw [inFrame_diagonal_apply hV]
  have h0 := diagonalFrame_modulus hV 0
  have h1 := diagonalFrame_modulus hV 1
  have h01 : (star (V.matrix 0 0) * V.matrix 1 1) *
      (star (V.matrix 1 1) * V.matrix 0 0) = 1 := by
    calc
      _ = (star (V.matrix 0 0) * V.matrix 0 0) *
        (star (V.matrix 1 1) * V.matrix 1 1) := by ring
      _ = 1 := by rw [h0,h1]; simp
  have h10 : (star (V.matrix 1 1) * V.matrix 0 0) *
      (star (V.matrix 0 0) * V.matrix 1 1) = 1 := by simpa [mul_comm] using h01
  simp only [DualRailHopping.hopping, DualRailHopping.pair, PauliSamplingCoordinates.tensor,
    Matrix.sub_apply, Fin.prod_univ_two]
  generalize y 0 = a
  generalize y 1 = b
  generalize x 0 = c
  generalize x 1 = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pauliX,pauliY]
  · exact h01
  · change (star (V.matrix 1 1) * V.matrix 0 0) *
      (star (V.matrix 0 0) * V.matrix 1 1) * _ = _
    rw [h10, one_mul]

/-- An actual diagonal unitary carries every unit equatorial axis to X. -/
theorem equatorial_diagonal_frame {P : UnaryMatrix}
    (hP : TransverseControlReduction.IsEquatorialAxis P) :
    ∃ V : UnaryFrame, IsDiagonalFrame V ∧ unaryConj V P = pauliX := by
  have ha : pauliZ*P+P*pauliZ=0 := by
    obtain ⟨a,b,h⟩ := hP.2
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliX,pauliY,pauliZ,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  obtain ⟨h00,h11,h10,hc⟩ := off_diagonal_unit_phase hP.1.1 hP.1.2.2 ha
  refine ⟨phaseFrame (P 0 1) hc, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [phaseFrame,phaseCorrection]
  · exact unaryConj_eq_of_intertwines _ (phaseCorrection_intertwines h00 h11 h10 hc)

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
