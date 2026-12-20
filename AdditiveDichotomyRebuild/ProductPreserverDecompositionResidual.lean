import AdditiveDichotomyRebuild.ProductPreserverDecompositionCoordinates

/-! A unitary product preserver fixing the vacuum and every single flip is
the identity. A concrete invertible tensor shear supplies a complete basis
of product vectors in the nonzero-vacuum coordinate chart. -/
namespace AdditiveDichotomyRebuild.ProductPreserverDecomposition

open GateSemantics PortTensorFactorization
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

def tensorShear : UnaryMatrix := !![1,1;0,1]
def tensorShearInverse : UnaryMatrix := !![1,-1;0,1]

theorem tensorShear_mul_inverse : tensorShear * tensorShearInverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [tensorShear,tensorShearInverse,Matrix.mul_apply,Fin.sum_univ_two]

theorem tensorShear_zero (b : Bit) : tensorShear 0 b = 1 := by
  fin_cases b <;> rfl

theorem row_eq_of_unitary_column {n : ℕ} {U : QubitMatrix n} (hU : IsUnitary U)
    (b : Bits n) (hcol : ∀ y, U y b = (1 : QubitMatrix n) y b) :
    ∀ x, U b x = (1 : QubitMatrix n) b x := by
  classical
  intro x
  have hm := congrFun (congrFun hU.1 b) x
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,hcol,Matrix.one_apply,
    apply_ite,star_one,star_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] using hm

theorem row_mul_of_unitary_column {n : ℕ} {U : QubitMatrix n} (hU : IsUnitary U)
    (b : Bits n) (hcol : ∀ y, U y b = (1 : QubitMatrix n) y b)
    (W : QubitMatrix n) (x : Bits n) : (U*W) b x = W b x := by
  classical
  have hr := row_eq_of_unitary_column hU b hcol
  simp only [Matrix.mul_apply,hr,Matrix.one_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- This rigidity lemma needs only forward preservation of product vectors;
no surjectivity on the product variety or inverse preservation is assumed. -/
theorem unitary_eq_one_of_product_columns {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U)
    (hprod : ∀ v : Fin n → UnaryState, ∃ (c : ℂ) (w : Fin n → UnaryState),
      applyMatrix U (tensorState v) = c • tensorState w)
    (hzero : ∀ y, U y (vacuum n) = (1 : QubitMatrix n) y (vacuum n))
    (hsingle : ∀ i y, U y (single i) = (1 : QubitMatrix n) y (single i)) : U = 1 := by
  classical
  let W : QubitMatrix n := tensorFactors (fun _ => tensorShear)
  let W' : QubitMatrix n := tensorFactors (fun _ => tensorShearInverse)
  have hW : W*W' = 1 := by
    rw [← tensorFactors_mul]
    simp only [tensorShear_mul_inverse,tensorFactors_identity]
  have hWzero (x : Bits n) : W (vacuum n) x = 1 := by
    simp only [W,tensorFactors,vacuum,tensorShear_zero,Finset.prod_const_one]
  have heq : U * W = W := by
    ext y x
    have hcol : (fun z => (U * W) z x) = fun z => W z x := by
      apply product_eq_of_vacuum_single
      · exact hprod (fun i b => tensorShear b (x i))
      · exact ⟨1,fun i b => tensorShear b (x i), by ext z; simp [W,tensorState]⟩
      · rw [row_mul_of_unitary_column hU (vacuum n) hzero,hWzero]
        exact one_ne_zero
      · exact row_mul_of_unitary_column hU (vacuum n) hzero W x
      · intro i
        exact row_mul_of_unitary_column hU (single i) (hsingle i) W x
    exact congrFun hcol y
  calc
    U = (U*W)*W' := by rw [mul_assoc,hW,mul_one]
    _ = 1 := by rw [heq,hW]

end
end AdditiveDichotomyRebuild.ProductPreserverDecomposition
