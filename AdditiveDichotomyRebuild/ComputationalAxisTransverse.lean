import AdditiveDichotomyRebuild.ComputationalAxisDephasing
import AdditiveDichotomyRebuild.HomogeneousPowerActivationComponentProjection

namespace AdditiveDichotomyRebuild.ComputationalAxisControl
open GateSemantics OneSitePauliAlgebra GlobalCommonDiagonal PauliSamplingCoordinates
open TransverseControlReduction
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 800000

def zBracketVector (v : Bit → ℝ) : Bit → ℝ := ![2*v 1,-2*v 0]

theorem zBracket_equatorial (v : Bit → ℝ) :
    hermitianBracket pauliZ (equatorialVector v) = equatorialVector (zBracketVector v) := by
  rw [equatorialVector_formula, equatorialVector_formula]
  ext y x
  fin_cases y <;> fin_cases x <;> apply Complex.ext <;>
    simp [hermitianBracket, zBracketVector, pauliZ, pauliX, pauliY,
      ] <;> ring

theorem zBracketVector_nonzero {v : Bit → ℝ} (hv : v ≠ 0) : zBracketVector v ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [zBracketVector] at h0 h1
  apply hv
  funext b
  fin_cases b <;> simp_all

theorem zBracketVector_det_nonzero {v : Bit → ℝ} (hv : v ≠ 0) :
    binaryDet (zBracketVector v) v ≠ 0 := by
  intro h
  have he : (v 0)^2 + (v 1)^2 = 0 := by
    simp only [binaryDet, zBracketVector, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    nlinarith
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  apply hv
  funext b
  fin_cases b <;> simp_all

theorem tensor_update_apply {n : ℕ} (F : Fin n → GateSemantics.UnaryMatrix)
    (i : Fin n) (M : GateSemantics.UnaryMatrix) (y x : Bits n) :
    tensor (Function.update F i M) y x =
      (∏ j ∈ Finset.univ.erase i, F j (y j) (x j)) * M (y i) (x i) := by
  classical
  rw [HomogeneousPowerActivation.tensor_split_entries (Function.update F i M) i y x]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem bracket_site_tensor {n : ℕ} (i : Fin n) (P : GateSemantics.UnaryMatrix)
    (F : Fin n → GateSemantics.UnaryMatrix) :
    hermitianBracket (siteOperator i P) (tensor F) =
      tensor (Function.update F i (hermitianBracket P (F i))) := by
  classical
  have hl : siteOperator i P * tensor F = tensor (Function.update F i (P*F i)) := by
    change tensor (siteFactors i P) * tensor F = _
    rw [← tensor_mul]
    congr 1
    funext j
    by_cases h : j=i <;> simp [siteFactors,h]
  have hr : tensor F * siteOperator i P = tensor (Function.update F i (F i*P)) := by
    change tensor F * tensor (siteFactors i P) = _
    rw [← tensor_mul]
    congr 1
    funext j
    by_cases h : j=i <;> simp [siteFactors,h]
  unfold hermitianBracket
  rw [hl,hr]
  ext y x
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, tensor_update_apply]
  ring

theorem bracket_site_smul_tensor {n : ℕ} (i : Fin n) (P : GateSemantics.UnaryMatrix)
    (c : ℝ) (F : Fin n → GateSemantics.UnaryMatrix) :
    hermitianBracket (siteOperator i P) ((c:ℂ) • tensor F) =
      (c:ℂ) • tensor (Function.update F i (hermitianBracket P (F i))) := by
  rw [← bracket_site_tensor]
  simp only [hermitianBracket, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul]
  simp [mul_comm]

theorem equatorial_tensor_transverse {n : ℕ} (v : Fin n → Bit → ℝ) :
    ComputationalSlicing.IsTransverse (tensor (fun i => equatorialVector (v i))) := by
  intro y x h
  obtain ⟨i,hi⟩ := h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  change equatorialVector (v i) (y i) (x i) = 0
  rw [equatorialVector_formula,hi]
  generalize x i = b
  fin_cases b <;> simp [pauliX,pauliY]

theorem scaled_equatorial_tensor_transverse {n : ℕ} (c : ℂ) (v : Fin n → Bit → ℝ) :
    ComputationalSlicing.IsTransverse (c • tensor (fun i => equatorialVector (v i))) := by
  intro y x h
  simp only [Matrix.smul_apply, equatorial_tensor_transverse v y x h, smul_zero]

/-- A real equatorial tensor gets a genuinely different factor by one
actual local Z bracket; adding its exchanged copy is then nonsimple. -/
theorem homogeneous_Z_bracket_nonsimple {n : ℕ} (c : ℝ) (hc : c ≠ 0)
    (P : GateSemantics.UnaryMatrix) (hP : IsEquatorialAxis P) :
    let A := (c:ℂ) • tensor (fun _ : Fin (n+2) => P)
    let B := hermitianBracket (siteOperator (0:Fin (n+2)) pauliZ) A
    ComputationalSlicing.IsTransverse B ∧ B.conjTranspose = B ∧
      ¬ IsSimpleRealTensor (realXYCoefficient (B+exchangePorts B 0 1)) := by
  obtain ⟨a,b,hp⟩ := hP.2
  let v : Bit → ℝ := ![a,b]
  have hev : P = equatorialVector v := by rw [equatorialVector_formula]; exact hp
  have hv : v ≠ 0 := by
    intro hz
    have hp0 : P = 0 := by rw [hev,equatorialVector_formula]; simp [hz]
    have hs := hP.1.2.2
    rw [hp0,zero_mul] at hs
    exact zero_ne_one hs
  let w : Fin (n+2) → Bit → ℝ := Function.update (fun _ => v) 0 (zBracketVector v)
  have hw (i : Fin (n+2)) : w i ≠ 0 := by
    by_cases h : i=0
    · simpa [w,h] using zBracketVector_nonzero hv
    · simpa [w,h] using hv
  have hB : hermitianBracket (siteOperator (0:Fin (n+2)) pauliZ)
      ((c:ℂ) • tensor (fun _ : Fin (n+2) => P)) =
      (c:ℂ) • tensor (fun i => equatorialVector (w i)) := by
    rw [bracket_site_smul_tensor,hev,zBracket_equatorial]
    congr 2
    funext i
    by_cases h : i=0 <;> simp [w,h]
  dsimp only
  rw [hB]
  refine ⟨scaled_equatorial_tensor_transverse _ _, ?_, ?_⟩
  · have hh : (tensor (fun i => equatorialVector (w i))).conjTranspose =
        tensor (fun i => equatorialVector (w i)) := by
      apply PortTensorFactorization.tensorFactors_hermitian
      intro i
      rw [equatorialVector_eq_axis]
      exact matrix_hermitian _ _
    simp only [Matrix.conjTranspose_smul, hh, Complex.star_def, Complex.conj_ofReal]
  · rw [realXYCoefficient_swap_sum]
    apply heterogeneous_swap_sum_not_simple hc w hw 0 1
    simpa [w] using zBracketVector_det_nonzero hv

end
end AdditiveDichotomyRebuild.ComputationalAxisControl
