import AdditiveDichotomyRebuild.NativeCanonicalWeilTypesPerfect
import AdditiveDichotomyRebuild.BellPauliVectorization

/-! The concrete tensor spin antiunitary and its action on Hermitian Pauli matrices. -/

namespace AdditiveDichotomyRebuild.NativeCanonicalWeilTypes

open GateSemantics TensorFrameReflection BellPauliVectorization Matrix
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped BigOperators Matrix

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- The real matrix (iY) of the unary spin antiunitary. -/
def spinMatrix : GateSemantics.UnaryMatrix := !![0, 1; -1, 0]

theorem spinMatrix_eq_iY : spinMatrix = Complex.I • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinMatrix, pauliY, Matrix.smul_apply, smul_eq_mul]

theorem spinMatrix_star : spinMatrix.map (starRingEnd ℂ) = spinMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [spinMatrix]

theorem spinMatrix_sq : spinMatrix * spinMatrix = -(1 : GateSemantics.UnaryMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem spinMatrix_unitary : GateSemantics.IsUnitary spinMatrix := by
  have hs : spinMatrix.conjTranspose = -spinMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [spinMatrix, Matrix.conjTranspose_apply]
  constructor <;> simp [hs, spinMatrix_sq]

/-- The unary spin antiunitary commutes with every determinant-one unitary. -/
theorem spinMatrix_commutes (D : GateSemantics.UnaryMatrix) (hU : GateSemantics.IsUnitary D)
    (hD : D.det = 1) : spinMatrix * D.map (starRingEnd ℂ) = D * spinMatrix := by
  have hadj : D.conjTranspose = D.adjugate := by
    calc
      D.conjTranspose = D.conjTranspose * 1 := (mul_one _).symm
      _ = (D.conjTranspose * D) * D.adjugate := by
        rw [mul_assoc, Matrix.mul_adjugate, hD, one_smul]
      _ = _ := by rw [hU.1, one_mul]
  have hstar : D.map (starRingEnd ℂ) = D.adjugate.transpose := by
    ext i j
    exact congrArg (fun M : GateSemantics.UnaryMatrix => M j i) hadj
  rw [hstar, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]

/-- The sign of a Pauli string under spin conjugation. -/
def pauliSpinSign {n : ℕ} (p : Label n) : ℂ :=
  ∏ i, if p i = 0 then 1 else -1

private theorem unary_spin_pauli (p : Fin 4) :
    spinMatrix * (unaryPauli p).map (starRingEnd ℂ) * spinMatrix.conjTranspose =
      (if p = 0 then (1 : ℂ) else -1) • unaryPauli p := by
  ext i j
  fin_cases p <;> fin_cases i <;> fin_cases j <;>
    norm_num [spinMatrix, unaryPauli, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.vecMul, dotProduct, Matrix.map_apply, Complex.conj_I]

/-- On actual Hermitian Pauli matrices (J_n) acts by the tensor support-parity sign. -/
theorem spin_pauli {n : ℕ} (p : Label n) :
    tensorPower spinMatrix n * (pauli p).map (starRingEnd ℂ) *
      (tensorPower spinMatrix n).conjTranspose =
        pauliSpinSign p • pauli p := by
  have hmap : (pauli p).map (starRingEnd ℂ) =
      tensor (fun i => (unaryPauli (p i)).map (starRingEnd ℂ)) := by
    ext y x
    exact map_prod (starRingEnd ℂ) _ _
  rw [hmap, ← tensorPower_conjTranspose]
  change tensor (fun _ => spinMatrix) *
    tensor (fun i => (unaryPauli (p i)).map (starRingEnd ℂ)) *
    tensor (fun _ => spinMatrix.conjTranspose) = _
  rw [← tensor_mul, ← tensor_mul]
  simp_rw [unary_spin_pauli]
  ext y x
  simp only [tensor, Matrix.smul_apply, smul_eq_mul, pauliSpinSign, pauli]
  exact Finset.prod_mul_distrib

/-- Coordinate conjugation followed by the actual tensor spin matrix. -/
def spinAction (n : ℕ) : (GateSemantics.Bits n → ℂ) →ₛₗ[starRingEnd ℂ] (GateSemantics.Bits n → ℂ) where
  toFun x := tensorPower spinMatrix n *ᵥ fun i => star (x i)
  map_add' x y := by
    simp only [Pi.add_apply, star_add]
    exact Matrix.mulVec_add _ _ _
  map_smul' c x := by
    change tensorPower spinMatrix n *ᵥ (fun i => star (c * x i)) =
      star c • (tensorPower spinMatrix n *ᵥ (fun i => star (x i)))
    simp only [star_mul']
    exact Matrix.mulVec_smul _ (star c) _

theorem spinAction_sq (n : ℕ) (x : GateSemantics.Bits n → ℂ) :
    spinAction n (spinAction n x) = (-1 : ℂ) ^ n • x := by
  have ht : (tensorPower spinMatrix n).map (starRingEnd ℂ) = tensorPower spinMatrix n := by
    ext y z
    change (starRingEnd ℂ) (∏ i : Fin n, spinMatrix (y i) (z i)) =
      ∏ i : Fin n, spinMatrix (y i) (z i)
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ =>
      congrArg (fun M : GateSemantics.UnaryMatrix => M (y i) (z i)) spinMatrix_star
  have hm (M : GateSemantics.QubitMatrix n) (v : GateSemantics.Bits n → ℂ) :
      (fun i => star ((M *ᵥ v) i)) = M.map (starRingEnd ℂ) *ᵥ (fun i => star (v i)) := by
    ext i
    change (starRingEnd ℂ) (∑ j, M i j * v j) =
      ∑ j, (starRingEnd ℂ) (M i j) * (starRingEnd ℂ) (v j)
    simp only [map_sum, map_mul]
  change tensorPower spinMatrix n *ᵥ
    (fun i => star ((tensorPower spinMatrix n *ᵥ (fun j => star (x j))) i)) = _
  rw [hm, ht]
  simp only [star_star, Matrix.mulVec_mulVec, ← tensorPower_mul, spinMatrix_sq]
  have he : tensorPower (-(1 : GateSemantics.UnaryMatrix)) n =
      ((-1 : ℂ) ^ n) • (1 : GateSemantics.QubitMatrix n) := by
    calc
      _ = ((-1 : ℂ) ^ n) • tensorPower 1 n := by
        ext y z
        change (∏ i : Fin n, -((1 : GateSemantics.UnaryMatrix) (y i) (z i))) =
          (-1 : ℂ)^n * ∏ i : Fin n, (1 : GateSemantics.UnaryMatrix) (y i) (z i)
        calc
          _ = ∏ i : Fin n, (-1 : ℂ) * (1 : GateSemantics.UnaryMatrix) (y i) (z i) :=
            Finset.prod_congr rfl fun i _ => (neg_one_mul _).symm
          _ = _ := by
            simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = _ := by rw [tensorPower_one]
  rw [he, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem spinAction_involutive {n : ℕ} (hn : Even n) :
    Function.Involutive (spinAction n) := by
  intro x
  rw [spinAction_sq, hn.neg_one_pow, one_smul]

end

end AdditiveDichotomyRebuild.NativeCanonicalWeilTypes
