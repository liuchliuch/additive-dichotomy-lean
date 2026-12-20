import AdditiveDichotomyRebuild.HomogeneousPowerActivationRecipeWire
import AdditiveDichotomyRebuild.HomogeneousPowerActivationSliceBridge
import AdditiveDichotomyRebuild.HomogeneousPowerActivationPaddingCoordinates

namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics PauliNormalForm GlobalCommonDiagonal OneSitePauliAlgebra
open TensorMonomialReflection
noncomputable section

/-- A finite actual control recipe with an explicitly quantified homogeneous
X ancilla block. The width of that block may grow along the finite slicing chain. -/
def PaddedRecipe (G : GateLibrary) (m : ℕ) {n : ℕ} (A : QubitMatrix n) : Prop :=
  ∃ r : ℕ, Nonempty (FiniteControlRecipe G m (blockTensor A (xPower r)))

theorem recipe_padded {G : GateLibrary} {m n : ℕ} {A : QubitMatrix n}
    (rA : FiniteControlRecipe G m A) : PaddedRecipe G m A := by
  have hzero : xPower 0 = (1 : QubitMatrix 0) := by
    ext y x
    simp [xPower, PauliSamplingCoordinates.tensor, Matrix.one_apply, Subsingleton.elim y x]
  refine ⟨0, ⟨(rA.place (originalBlockPlacement n 0)).cast ?_⟩⟩
  rw [originalBlock_place, hzero]

theorem recipe_wireSliceZ {G : GateLibrary} {m n : ℕ} {A : QubitMatrix n}
    (rA : FiniteControlRecipe G m A) (i : Fin n) :
    Nonempty (FiniteControlRecipe G m (wireSlice i 3 A)) := by
  refine ⟨(FiniteControlRecipe.scale (1 / 2) ((rA.wirePin i 0).sub
    (rA.wirePin i 1))).cast ?_⟩
  simpa using (wireSlice_Z_eq_pins i A).symm

/-- Every Y extraction uses one placed copy of the original homogeneous
power and one complete computational zero-pin. -/
theorem recipe_wireSliceY_padded {G : GateLibrary} {m n : ℕ} (hm : 2 ≤ m)
    {A : QubitMatrix n} (rA : FiniteControlRecipe G m A) (i : Fin n) :
    Nonempty (FiniteControlRecipe G m (blockTensor (wireSlice i 2 A) (xPower (m - 1)))) := by
  obtain ⟨p,hp⟩ := freshPower_place_of_ge_two i hm
  have rQ : FiniteControlRecipe G m
      (blockTensor (siteOperator i pauliX) (xPower (m - 1))) :=
    (FiniteControlRecipe.power.place p).cast hp
  have rB := (rA.place (originalBlockPlacement n (m - 1))).bracket rQ
  have rP := rB.wirePin (leftIndex i) 0
  refine ⟨(FiniteControlRecipe.scale (1 / 2) rP).cast ?_⟩
  rw [fresh_bracket_Y_pin, smul_smul]
  norm_num

theorem paddedRecipe_wireSliceZ {G : GateLibrary} {m n : ℕ} {A : QubitMatrix n}
    (hA : PaddedRecipe G m A) (i : Fin n) : PaddedRecipe G m (wireSlice i 3 A) := by
  obtain ⟨r,⟨rA⟩⟩ := hA
  obtain ⟨rZ⟩ := recipe_wireSliceZ rA (leftIndex i)
  exact ⟨r, ⟨rZ.cast (wireSlice_blockTensor i 3 A (xPower r))⟩⟩

theorem paddedRecipe_wireSliceY {G : GateLibrary} {m n : ℕ} (hm : 2 ≤ m)
    {A : QubitMatrix n} (hA : PaddedRecipe G m A) (i : Fin n) :
    PaddedRecipe G m (wireSlice i 2 A) := by
  obtain ⟨r,⟨rA⟩⟩ := hA
  obtain ⟨rY⟩ := recipe_wireSliceY_padded hm rA (leftIndex i)
  have rY' : FiniteControlRecipe G m
      (blockTensor (blockTensor (wireSlice i 2 A) (xPower r)) (xPower (m-1))) :=
    rY.cast (by rw [wireSlice_blockTensor])
  exact ⟨r+(m-1), ⟨(rY'.place (paddingAssocPlacement n r (m-1))).cast
    (padded_power_assoc_placement (wireSlice i 2 A))⟩⟩

/-- The finite computational Y/Z extraction chain is realized solely by
the original homogeneous control recipes, with all appended X wires explicit. -/
theorem recipe_wireSliceChain {G : GateLibrary} {m n : ℕ} (hm : 2 ≤ m)
    {A B : QubitMatrix n} (chain : WireSliceChain A B)
    (hA : PaddedRecipe G m A) : PaddedRecipe G m B := by
  induction chain with
  | refl A => exact hA
  | y i A chain ih => exact ih (paddedRecipe_wireSliceY hm hA i)
  | z i A chain ih => exact ih (paddedRecipe_wireSliceZ hA i)

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
