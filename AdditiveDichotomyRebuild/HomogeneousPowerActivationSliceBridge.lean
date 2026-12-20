import AdditiveDichotomyRebuild.HomogeneousPowerActivationFreshPlacement
import AdditiveDichotomyRebuild.HomogeneousPowerActivationComponentSlicing

namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics OneSitePauliAlgebra GlobalCommonDiagonal PortLocalAxisGeometry
open TensorMonomialReflection PauliNormalForm
open TransverseControlReduction (hermitianBracket)
open scoped BigOperators Matrix
noncomputable section

private theorem siteX_symmetric {n : ℕ} (i : Fin n) (y x : Bits n) :
    siteOperator i pauliX y x = siteOperator i pauliX x y := by
  rw [siteOperator_apply, siteOperator_apply]
  by_cases h : (fun k : OtherPort i => y k.val) = (fun k : OtherPort i => x k.val)
  · rw [ite_eq_left h, ite_eq_left h.symm]
    generalize y i = a
    generalize x i = b
    fin_cases a <;> fin_cases b <;> simp [pauliX]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

private theorem siteX_zero_column {n : ℕ} (i : Fin n) (x z : Bits n) :
    siteOperator i pauliX z (Function.update x i 0) =
      if z = Function.update x i 1 then 1 else 0 := by
  classical
  rw [siteOperator_apply]
  by_cases ht : (fun k : OtherPort i => z k.val) =
      (fun k : OtherPort i => Function.update x i 0 k.val)
  · rw [ite_eq_left ht]
    have he : z = Function.update x i 1 ↔ z i = 1 := by
      constructor
      · intro h
        simp [h]
      · intro h
        funext j
        by_cases hji : j=i
        · subst j
          simpa using h
        · have hh := congrFun ht ⟨j,hji⟩
          simpa [Function.update_of_ne hji] using hh
    simp only [he]
    simp only [Function.update_self]
    generalize z i = b
    fin_cases b <;> simp [pauliX]
  · rw [ite_eq_right ht]
    have he : z ≠ Function.update x i 1 := by
      intro h
      apply ht
      subst z
      funext j
      simp [Function.update_of_ne j.property]
    simp [he]

theorem bracket_siteX_zero_pin_entries {n : ℕ} (i : Fin n) (A : QubitMatrix n)
    (y x : Bits n) :
    hermitianBracket A (siteOperator i pauliX)
      (Function.update y i 0) (Function.update x i 0) =
      Complex.I * (A (Function.update y i 0) (Function.update x i 1) -
        A (Function.update y i 1) (Function.update x i 0)) := by
  simp only [hermitianBracket, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply]
  simp_rw [siteX_zero_column i x, siteX_symmetric i (Function.update y i 0),
    siteX_zero_column i y]
  simp

/-- The complete zero-pin of the actual X bracket extracts exactly twice
the identity-reinserted local Y coefficient. -/
theorem wirePin_bracket_siteX {n : ℕ} (i : Fin n) (A : QubitMatrix n) :
    wirePin i 0 (hermitianBracket A (siteOperator i pauliX)) =
      (2 : ℂ) • wireSlice i 2 A := by
  ext y x
  simp only [wirePin, bracket_siteX_zero_pin_entries, Matrix.smul_apply,
    smul_eq_mul, wireSlice_Y_apply]
  split_ifs <;> ring

theorem wireSlice_Z_eq_pins {n : ℕ} (i : Fin n) (A : QubitMatrix n) :
    wireSlice i 3 A = (1 / 2 : ℂ) • (wirePin i 0 A - wirePin i 1 A) := by
  ext y x
  simp only [wireSlice_Z_apply, wirePin, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  split_ifs <;> ring

theorem leftBlock_update {n r : ℕ} (i : Fin n) (b : Bit) (x : Bits (n+r)) :
    leftBlock (Function.update x (leftIndex i) b) = Function.update (leftBlock x) i b := by
  classical
  funext j
  by_cases hji : j=i
  · subst j
    simp [leftBlock, splitBits]
  · have hh : (leftIndex j : Fin (n+r)) ≠ leftIndex i := by
      intro h
      exact hji (Fin.ext (congrArg (fun w : Fin (n+r) => w.val) h))
    simp [leftBlock, splitBits, Function.update_of_ne hji, Function.update_of_ne hh]

theorem rightBlock_update_left {n r : ℕ} (i : Fin n) (b : Bit) (x : Bits (n+r)) :
    rightBlock (Function.update x (leftIndex i) b) = rightBlock x := by
  classical
  funext j
  have hh : (rightIndex j : Fin (n+r)) ≠ leftIndex i := by
    intro h
    have he := congrArg (fun w : Fin (n+r) => w.val) h
    change n+j.val=i.val at he
    have := i.isLt
    omega
  simp [rightBlock, splitBits, Function.update_of_ne hh]

theorem wirePin_blockTensor {n r : ℕ} (i : Fin n) (b : Bit)
    (A : QubitMatrix n) (B : QubitMatrix r) :
    wirePin (leftIndex i) b (blockTensor A B) = blockTensor (wirePin i b A) B := by
  ext y x
  simp only [wirePin, blockTensor, leftBlock_update, rightBlock_update_left]
  change (if y (leftIndex i) = x (leftIndex i) then _ else _) =
    (if y (leftIndex i) = x (leftIndex i) then _ else _) * _
  split_ifs <;> simp

/-- Literal bracket followed by a zero-pin on the original selected wire. -/
theorem fresh_bracket_Y_pin {n r : ℕ} (i : Fin n) (A : QubitMatrix n)
    (B : QubitMatrix r) :
    wirePin (leftIndex i) 0
      (hermitianBracket (place (originalBlockPlacement n r) A)
        (blockTensor (siteOperator i pauliX) B)) =
      (2 : ℂ) • blockTensor (wireSlice i 2 A) B := by
  rw [originalBlock_place, blockTensor_bracket_original, wirePin_blockTensor,
    wirePin_bracket_siteX]
  ext y x
  simp [blockTensor, mul_assoc]

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
