import AdditiveDichotomyRebuild.HomogeneousPowerActivationRecipe
import AdditiveDichotomyRebuild.HomogeneousPowerActivationPlacement
import AdditiveDichotomyRebuild.HomogeneousPowerActivationTerminal

/-! Complete computational pinning for the two-factor removal construction. -/
namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics TensorMonomialReflection
open TransverseControlReduction (hermitianBracket)
noncomputable section

/-- Keep the axis wire and the original surviving X wires, in that order. -/
def removalRetainedPorts (a r : ℕ) : Placement (1 + a) (3 + (a + r)) where
  toFun i := if h : i.val = 0 then ⟨0, by omega⟩ else ⟨i.val + 2, by omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
      simp only [hi, hj, dite_true, dite_false] at hv <;> omega

def removalEndpoint (a r : ℕ) (u v : Bit) (z : Bits r) : Bits (3 + (a + r)) :=
  (pairRemovalCoordinates a r).symm (((0,u),v),((fun _ => 0),z))

def removalCompletion (a r : ℕ) (u v : Bit) (z : Bits r)
    (y : Bits (1 + a)) : Bits (3 + (a + r)) :=
  (pairRemovalCoordinates a r).symm
    ((((axisPowerCoordinates a y).1,u),v),((axisPowerCoordinates a y).2,z))

theorem removalCompletion_restrict (a r : ℕ) (u v : Bit) (z : Bits r)
    (y : Bits (1 + a)) :
    restrict (removalRetainedPorts a r) (removalCompletion a r u v z y) = y := by
  funext i
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi0]
    simp [restrict, removalCompletion, removalRetainedPorts, pairRemovalCoordinates,
      axisPowerCoordinates, bitsBlockEquiv, headThreeEquiv, headOneEquiv,
      joinBits, splitBits, leftIndex, rightIndex]
  · have hi0 : i ≠ 0 := by simpa using hi
    have hi1 : 1 ≤ i.val := by omega
    have hi2 : i.val - 1 < a := by omega
    simp [restrict, removalCompletion, removalRetainedPorts, hi0, hi2,
      pairRemovalCoordinates, axisPowerCoordinates, bitsBlockEquiv,
      headThreeEquiv, headOneEquiv, joinBits, splitBits, leftIndex, rightIndex,
      show ¬ i.val + 2 < 3 by omega]
    apply congrArg y
    apply Fin.ext
    change 1 + (i.val - 1) = i.val
    omega

theorem removalCompletion_agreeOff (a r : ℕ) (u v : Bit) (z : Bits r)
    (y : Bits (1 + a)) :
    AgreeOff (removalRetainedPorts a r) (removalCompletion a r u v z y)
      (removalEndpoint a r u v z) := by
  intro w hw
  have hw0 : w.val ≠ 0 := by
    intro h
    apply hw
    refine ⟨⟨0, by omega⟩, ?_⟩
    apply Fin.ext
    simp [removalRetainedPorts, h]
  have hwa : ¬ (3 ≤ w.val ∧ w.val < 3 + a) := by
    intro h
    apply hw
    refine ⟨⟨w.val - 2, by omega⟩, ?_⟩
    apply Fin.ext
    simp [removalRetainedPorts, show w.val - 2 ≠ 0 by omega]
    omega
  by_cases hw3 : w.val < 3
  · have hw12 : w.val = 1 ∨ w.val = 2 := by omega
    rcases hw12 with h | h
    · have hw : w = ⟨1, by omega⟩ := Fin.ext h
      rw [hw]
      simp [removalCompletion, removalEndpoint, pairRemovalCoordinates, bitsBlockEquiv,
        headThreeEquiv, joinBits]
    · have hw : w = ⟨2, by omega⟩ := Fin.ext h
      rw [hw]
      simp [removalCompletion, removalEndpoint, pairRemovalCoordinates, bitsBlockEquiv,
        headThreeEquiv, joinBits]
  · have hwa' : ¬ w.val - 3 < a := by omega
    simp [removalCompletion, removalEndpoint, pairRemovalCoordinates, bitsBlockEquiv,
      headThreeEquiv, joinBits, hw3, hwa']

theorem removalCompletion_eq_fill (a r : ℕ) (u v : Bit) (z : Bits r)
    (y : Bits (1 + a)) :
    removalCompletion a r u v z y =
      fillPlacement (removalRetainedPorts a r) (removalEndpoint a r u v z) y := by
  have h := fillPlacement_restrict (removalRetainedPorts a r)
    (removalEndpoint a r u v z) (removalCompletion a r u v z y)
    (removalCompletion_agreeOff a r u v z y)
  rw [removalCompletion_restrict] at h
  exact h.symm

/-- The endpoint operation in the pair-removal identity fixes every discarded
bit and keeps an actual ordered list of qubit ports. -/
theorem pinQubitRemoval_eq_orderedCompression (a r : ℕ)
    (A : QubitMatrix (3 + (a + r))) (u v : Bit) (z : Bits r) :
    pinQubitRemoval a r A u v z =
      orderedCompression (removalRetainedPorts a r) (removalEndpoint a r u v z) A := by
  ext y x
  change A (removalCompletion a r u v z y) (removalCompletion a r u v z x) = _
  rw [removalCompletion_eq_fill, removalCompletion_eq_fill]
  rfl

/-- One literal two-factor removal in the finite control syntax. Both bracket
controls are ordered placements of the original homogeneous power. -/
theorem remove_two_recipe {G : GateLibrary} {m : ℕ} (hm : 2 ≤ m)
    (a : ℕ) (α β : ℝ)
    (r : FiniteControlRecipe G m (axisPower (a + 2) (yzAxis α β))) :
    Nonempty (FiniteControlRecipe G m (axisPower a (yzAxis α β))) := by
  obtain ⟨p₁,hp₁⟩ := first_are_placements a m hm
  obtain ⟨p₂,hp₂⟩ := second_are_placements a m hm
  obtain ⟨pF,hpF⟩ := source_are_placement a m (yzAxis α β)
  have r₁ : FiniteControlRecipe G m (qubitRemovalFirst a m) :=
    (FiniteControlRecipe.power.place p₁).cast hp₁.symm
  have r₂ : FiniteControlRecipe G m (qubitRemovalSecond a m) :=
    (FiniteControlRecipe.power.place p₂).cast hp₂.symm
  have rF : FiniteControlRecipe G m (qubitRemovalSource a m (yzAxis α β)) :=
    (r.place pF).cast hpF.symm
  have rB := r₂.bracket (r₁.bracket rF)
  have rP := rB.orderedCompress (removalRetainedPorts a (m - 2))
    (removalEndpoint a (m - 2) 0 0 (fun _ => 0))
  refine ⟨(FiniteControlRecipe.scale (-1 / 4) rP).cast ?_⟩
  rw [← pinQubitRemoval_eq_orderedCompression]
  simpa using qubit_pair_removal a m α β 0 0 (fun _ => 0)

/-- Repeated pair removal terminates at a nonscalar unary control or the
actual hopping matrix. There is no terminal-oracle assumption. -/
theorem axisPower_recipe_activation {G : GateLibrary} {m : ℕ} (hm : 2 ≤ m)
    (α β : ℝ) (hV : yzAxis α β ≠ 0) (a : ℕ)
    (r : Nonempty (FiniteControlRecipe G m (axisPower a (yzAxis α β)))) :
    ActivationEndpoint G m := by
  induction a using Nat.twoStepInduction with
  | zero => exact Or.inl ⟨_, yz_unary_nonscalar α β hV, r⟩
  | one => exact terminal_axisPower_recipe α β hV r.some
  | more a ih₀ ih₁ =>
      exact ih₀ (remove_two_recipe hm a α β r.some)

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
