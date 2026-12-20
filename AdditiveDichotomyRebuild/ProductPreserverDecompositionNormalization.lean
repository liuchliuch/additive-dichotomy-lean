import AdditiveDichotomyRebuild.ProductPreserverDecompositionResidual
import AdditiveDichotomyRebuild.TensorProductReflection
import AdditiveDichotomyRebuild.NativeDeterminantNormalization

/-! Explicit unary frames normalize the image of the physical vacuum.
Every frame and every global phase is constructed from the original
normalized product-state witness. -/
namespace AdditiveDichotomyRebuild.ProductPreserverDecomposition

open GateSemantics PortTensorFactorization LocalAdjointProductRigidity
open TensorProductReflection NativeDeterminantNormalization
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

def basisState {n : ℕ} (x : Bits n) : State n := fun y => if y=x then 1 else 0

theorem basisState_tensor {n : ℕ} (x : Bits n) :
    basisState x = tensorState (fun i b => if b=x i then 1 else 0) := by
  classical
  funext y
  simp only [basisState,tensorState,Fintype.prod_ite_zero,Finset.prod_const_one]
  simp only [← funext_iff]

theorem basisState_pure {n : ℕ} (x : Bits n) : IsPureProductState (basisState x) := by
  rw [basisState_tensor]
  apply isPureProductState_tensorState
  intro i
  rcases (by decide : ∀ b : Bit, b=0 ∨ b=1) (x i) with hx | hx <;>
    simp [UnaryNormalized,hx,Fin.sum_univ_two]

theorem applyMatrix_basisState {n : ℕ} (U : QubitMatrix n) (x : Bits n) :
    applyMatrix U (basisState x) = fun y => U y x := by
  classical
  funext y
  simp [applyMatrix,basisState]

/-- The second column is the explicit orthogonal conjugate of the first. -/
def unaryStateMatrix (v : UnaryState) : UnaryMatrix :=
  !![v 0,-star (v 1);v 1,star (v 0)]

theorem unaryStateMatrix_unitary (v : UnaryState) (hv : UnaryNormalized v) :
    IsUnitary (unaryStateMatrix v) := by
  have hn : star (v 0) * v 0 + star (v 1) * v 1 = 1 := by
    rw [star_mul_eq_norm_sq,star_mul_eq_norm_sq,← Complex.ofReal_add]
    have hh : ‖v 0‖^2 + ‖v 1‖^2 = 1 := by simpa [UnaryNormalized,Fin.sum_univ_two] using hv
    rw [hh]
    rfl
  change (starRingEnd ℂ) (v 0) * v 0 + (starRingEnd ℂ) (v 1) * v 1 = 1 at hn
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [unaryStateMatrix,Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | linear_combination hn | ring

def unaryStateFrame (v : UnaryState) (hv : UnaryNormalized v) : UnaryFrame :=
  ⟨unaryStateMatrix v,unaryStateMatrix_unitary v hv⟩

theorem unaryStateFrame_zero (v : UnaryState) (hv : UnaryNormalized v) (b : Bit) :
    (unaryStateFrame v hv).matrix b 0 = v b := by
  fin_cases b <;> rfl

theorem phase_tensor_preserves {n : ℕ} (c : ℂ) (hc : ‖c‖=1)
    (V : Fin n → UnaryFrame) :
    PreservesPureProducts (c • tensorFactors (fun i => (V i).matrix)) := by
  have he : c • tensorFactors (fun i => (V i).matrix) =
      (c • (1 : QubitMatrix n)) * tensorFactors (fun i => (V i).matrix) := by simp
  rw [he]
  exact (phase_preservesPureProducts c hc).mul
    (tensorFactors_preservesPureProducts _ (fun i => (V i).unitary))

/-- Normalize only the vacuum image using actual unary unitaries. The
residual is still an actual unitary product preserver. -/
theorem exists_vacuum_normalization {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U) (hprod : PreservesPureProducts U) :
    ∃ (c : ℂ) (V : Fin n → UnaryFrame) (R : QubitMatrix n),
      ‖c‖=1 ∧ IsUnitary R ∧ PreservesPureProducts R ∧
      (∀ y, R y (vacuum n) = (1 : QubitMatrix n) y (vacuum n)) ∧
      U = (c • tensorFactors (fun i => (V i).matrix)) * R := by
  classical
  obtain ⟨v,c,hv,hc,hcol⟩ := hprod _ (basisState_pure (vacuum n))
  rw [applyMatrix_basisState] at hcol
  let V : Fin n → UnaryFrame := fun i => unaryStateFrame (v i) (hv i)
  let C : QubitMatrix n := c • tensorFactors (fun i => (V i).matrix)
  let R : QubitMatrix n := Cᴴ * U
  have hC : IsUnitary C := unitary_smul_of_norm_one
    (tensorFactors_isUnitary _ (fun i => (V i).unitary)) hc
  have hCi : IsUnitary Cᴴ := TensorFrameReflection.conjTranspose_isUnitary hC
  have hCp : PreservesPureProducts Cᴴ := by
    change PreservesPureProducts (c • tensorFactors (fun i => (V i).matrix))ᴴ
    rw [Matrix.conjTranspose_smul,tensorFactors_conjTranspose]
    exact phase_tensor_preserves (star c) (by simpa using hc)
      (fun i => ⟨(V i).matrixᴴ,TensorFrameReflection.conjTranspose_isUnitary (V i).unitary⟩)
  have hCv (y : Bits n) : C y (vacuum n) = U y (vacuum n) := by
    rw [congrFun hcol y]
    change c * (∏ i, (V i).matrix (y i) 0) = c * (∏ i, v i (y i))
    simp only [V,unaryStateFrame_zero]
  refine ⟨c,V,R,hc,hCi.mul hU,hCp.mul hprod,?_,?_⟩
  · intro y
    change (Cᴴ * U) y (vacuum n) = _
    rw [Matrix.mul_apply]
    simp_rw [← hCv]
    exact congrFun (congrFun hC.1 y) (vacuum n)
  · change U = C * (Cᴴ * U)
    rw [← mul_assoc,hC.2,one_mul]

end
end AdditiveDichotomyRebuild.ProductPreserverDecomposition
