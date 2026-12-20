import AdditiveDichotomyRebuild.NativeAlgebraicCliffordFramePolynomialDescent

/-! An actual common invertible unary tensor intertwiner for algebraic
matrix families descends to an algebraic intertwiner. Four variables are
the unary matrix entries; a fifth records the inverse determinant. All
equations are literal polynomial entries of U W^tensor = W^tensor C. -/
namespace AdditiveDichotomyRebuild.NativeAlgebraicCliffordFrameTensorIntertwiner
open GateSemantics CollectiveConservation
open NativeAlgebraicCliffordFramePolynomialDescent
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

abbrev Variable := Option (Bit × Bit)
abbrev Poly := MvPolynomial Variable ComplexAlgebraic

def unaryPolynomial (i j : Bit) : Poly := MvPolynomial.X (some (i,j))
def determinantPolynomial : Poly :=
  unaryPolynomial 0 0*unaryPolynomial 1 1-unaryPolynomial 0 1*unaryPolynomial 1 0
def tensorPolynomial (n : ℕ) (y x : Bits n) : Poly :=
  ∏ i, unaryPolynomial (y i) (x i)
def matrixOfPoint (x : Variable → ℂ) : UnaryMatrix := fun i j => x (some (i,j))

theorem determinantPolynomial_eval (x : Variable → ℂ) :
    MvPolynomial.aeval x determinantPolynomial = (matrixOfPoint x).det := by
  simp [determinantPolynomial,unaryPolynomial,Matrix.det_fin_two,matrixOfPoint]

theorem tensorPolynomial_eval (x : Variable → ℂ) (n : ℕ) (y z : Bits n) :
    MvPolynomial.aeval x (tensorPolynomial n y z) = tensorPower (matrixOfPoint x) n y z := by
  simp [tensorPolynomial,unaryPolynomial,tensorPower,matrixOfPoint]

def algebraicEntry {n : ℕ} (U : QubitMatrix n) (hU : AlgebraicMatrix U)
    (y x : Bits n) : ComplexAlgebraic :=
  ⟨U y x,mem_algebraicClosure_iff.mpr (hU y x)⟩

def entryEquation {n : ℕ} (U C : QubitMatrix n)
    (hU : AlgebraicMatrix U) (hC : AlgebraicMatrix C) (y x : Bits n) : Poly :=
  (∑ z, MvPolynomial.C (algebraicEntry U hU y z)*tensorPolynomial n z x)-
    (∑ z, tensorPolynomial n y z*MvPolynomial.C (algebraicEntry C hC z x))

theorem entryEquation_eval {n : ℕ} (U C : QubitMatrix n)
    (hU : AlgebraicMatrix U) (hC : AlgebraicMatrix C)
    (x : Variable → ℂ) (y z : Bits n) :
    MvPolynomial.aeval x (entryEquation U C hU hC y z) =
      (U*tensorPower (matrixOfPoint x) n) y z-
        (tensorPower (matrixOfPoint x) n*C) y z := by
  simp [entryEquation,tensorPolynomial_eval,algebraicEntry,Matrix.mul_apply,
    IntermediateField.algebraMap_apply]

def inverseDeterminantEquation : Poly :=
  determinantPolynomial*MvPolynomial.X none-1

theorem inverseDeterminantEquation_eval (x : Variable → ℂ) :
    MvPolynomial.aeval x inverseDeterminantEquation = (matrixOfPoint x).det*x none-1 := by
  simp [inverseDeterminantEquation,determinantPolynomial_eval]

variable {I : Type*} (arity : I → ℕ)
variable (U C : ∀ i, QubitMatrix (arity i))
variable (hU : ∀ i, AlgebraicMatrix (U i)) (hC : ∀ i, AlgebraicMatrix (C i))

abbrev Equation := Option (Σ i : I, Bits (arity i) × Bits (arity i))

def equations : Equation arity → Poly
  | none => inverseDeterminantEquation
  | some ⟨i,y,x⟩ => entryEquation (U i) (C i) (hU i) (hC i) y x

include hU hC

/-- The determinant inverse variable keeps the actual unary intertwiner
invertible after descending the whole family of equations at once. The
family index itself need not be finite. -/
theorem exists_algebraic_tensor_intertwiner (W : UnaryMatrix) (hW : IsUnit W)
    (hintertwine : ∀ i, U i*tensorPower W (arity i)=tensorPower W (arity i)*C i) :
    ∃ A : UnaryMatrix, AlgebraicMatrix A ∧ IsUnit A ∧
      ∀ i, U i*tensorPower A (arity i)=tensorPower A (arity i)*C i := by
  have hdet : W.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det W).mp hW |>.ne_zero
  let x : Variable → ℂ := fun v => match v with
    | none => W.det⁻¹
    | some (i,j) => W i j
  have hx : matrixOfPoint x = W := rfl
  have heq (e : Equation arity) : MvPolynomial.aeval x (equations arity U C hU hC e)=0 := by
    rcases e with _ | ⟨i,y,z⟩
    · rw [equations,inverseDeterminantEquation_eval,hx]
      change W.det*W.det⁻¹-1=0
      rw [mul_inv_cancel₀ hdet,sub_self]
    · rw [equations,entryEquation_eval,hx,hintertwine i,sub_self]
  obtain ⟨y,hya,hy⟩ := complex_algebraic_point (equations arity U C hU hC) x heq
  have hinv : (matrixOfPoint y).det*y none-1=0 := by
    simpa only [equations,inverseDeterminantEquation_eval] using hy none
  have hdetA : (matrixOfPoint y).det ≠ 0 := by
    intro hz
    rw [hz,zero_mul,zero_sub] at hinv
    exact neg_ne_zero.mpr (one_ne_zero : (1:ℂ)≠0) hinv
  refine ⟨matrixOfPoint y,fun i j => hya (some (i,j)),?_,?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetA)
  · intro i
    ext z w
    apply sub_eq_zero.mp
    simpa only [equations,entryEquation_eval] using hy (some ⟨i,z,w⟩)

end
end AdditiveDichotomyRebuild.NativeAlgebraicCliffordFrameTensorIntertwiner
