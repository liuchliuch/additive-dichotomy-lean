import AdditiveDichotomyRebuild.HomogeneousPowerActivationSliceBridge

/-! Literal block-coordinate reassociation for the fresh X registers. -/
namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics PauliNormalForm PauliSamplingCoordinates TensorMonomialReflection
open TensorFrameReflection
open scoped BigOperators
noncomputable section

/-- Extracting an original wire leaves every tail factor in place. -/
theorem wireSlice_blockTensor {n r : ℕ} (i : Fin n) (a : Fin 4)
    (A : QubitMatrix n) (B : QubitMatrix r) :
    wireSlice (leftIndex i) a (blockTensor A B) = blockTensor (wireSlice i a A) B := by
  ext y x
  simp only [wireSlice, blockTensor, leftBlock_update, rightBlock_update_left]
  change (if y (leftIndex i) = x (leftIndex i) then _ else _) =
    (if y (leftIndex i) = x (leftIndex i) then _ else _) * _
  split_ifs
  · simp only [Fin.sum_univ_succ]
    ring
  · simp

def paddingAssocPlacement (n r s : ℕ) : Placement ((n+r)+s) (n+(r+s)) :=
  (finCongr (Nat.add_assoc n r s)).toEmbedding

theorem paddingAssoc_agreeOff {n r s : ℕ} (y x : Bits (n+(r+s))) :
    AgreeOff (paddingAssocPlacement n r s) y x := by
  intro w hw
  exact False.elim (hw ⟨(finCongr (Nat.add_assoc n r s)).symm w,
    (finCongr (Nat.add_assoc n r s)).apply_symm_apply w⟩)

/-- Associativity is an actual full ordered placement, not an untracked
identification of matrices at different register widths. -/
theorem blockTensor_assoc_placement {n r s : ℕ}
    (A : QubitMatrix n) (B : QubitMatrix r) (C : QubitMatrix s) :
    place (paddingAssocPlacement n r s) (blockTensor (blockTensor A B) C) =
      blockTensor A (blockTensor B C) := by
  ext y x
  rw [place, ite_eq_left (paddingAssoc_agreeOff y x)]
  simp [blockTensor, leftBlock, rightBlock, splitBits, restrict, paddingAssocPlacement,
    leftIndex, rightIndex, mul_assoc, Nat.add_assoc]

theorem xPower_add (r s : ℕ) : blockTensor (xPower r) (xPower s) = xPower (r+s) := by
  ext y x
  simp only [blockTensor, xPower, tensor]
  rw [prod_fin_blocks]
  rfl

/-- All fresh X factors are retained after regrouping; there is no
compression that would erroneously erase an X tensor factor. -/
theorem padded_power_assoc_placement {n r s : ℕ} (A : QubitMatrix n) :
    place (paddingAssocPlacement n r s) (blockTensor (blockTensor A (xPower r)) (xPower s)) =
      blockTensor A (xPower (r+s)) := by
  rw [blockTensor_assoc_placement, xPower_add]

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
