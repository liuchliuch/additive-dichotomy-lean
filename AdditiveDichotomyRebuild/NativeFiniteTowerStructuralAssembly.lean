import AdditiveDichotomyRebuild.NativeUnaryProjectiveRayAction
import AdditiveDichotomyRebuild.NativeUnaryRotationGroupList
import AdditiveDichotomyRebuild.FiniteUnarySymmetry
import AdditiveDichotomyRebuild.FiniteTowerPreparation

/-! Actual finite-tower assembly through the six residual unary groups. -/
namespace AdditiveDichotomyRebuild.NativeFiniteTowerStructuralAssembly

open GateSemantics ProjectiveTower TensorSquareReduction HomogeneousRayReflection
open UnarySymmetryGroups FiniteUnarySymmetry
open NativeUnaryProjectiveRayAction NativeUnaryRotationOrbitCount

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The six possible exact groups come from the action of the original
unary subgroup on the projective line. -/
theorem residual_exact_unary_group_models (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (horder : ∀ g : K G, orderOf g ≤ 3) :
    Nat.card (K G) = 1 ∨
    Nonempty (K G ≃* Multiplicative (ZMod 2)) ∨
    Nonempty (K G ≃* Multiplicative (ZMod 3)) ∨
    Nonempty (K G ≃* Multiplicative (ZMod 2 × ZMod 2)) ∨
    Nonempty (K G ≃* Equiv.Perm (Fin 3)) ∨
    Nonempty (K G ≃* alternatingGroup (Fin 4)) := by
  let : Finite (K G) := residual_K_finite hf hm
  have hfix (g : K G) (hg : g ≠ 1) : Nat.card (MulAction.fixedBy UnaryRay g) = 2 := by
    change Nat.card (MulAction.fixedBy UnaryRay (g : PU2)) = 2
    exact card_fixedBy_unaryRay g (fun h => hg (Subtype.ext h))
  have hModel := rotation_group_models (K G) UnaryRay hfix (unaryRay_stabilizer_isCyclic (K G)) horder
  rcases hModel with hTrivial | hModel
  · obtain ⟨E⟩ := hTrivial
    left
    calc
      Nat.card (K G) = Nat.card (Multiplicative (ZMod 1)) := Nat.card_congr E.toEquiv
      _ = 1 := by simp
  · exact Or.inr hModel

/-- Assemble the finite implication once the two exact residual
invariants and the six structural branches are supplied. The square
reduction constructs the exact-character hypothesis and reflects the
same structural predicates to the original library. -/
theorem finite_tower_rigidity_of_residual_branches
    (hResidual : ∀ G : GateLibrary, AllWidthsProjectivelyFinite G →
      HasExactUnaryCharacters G → ¬ SatisfiesProductCondition G → ¬ SatisfiesMonomialCondition G →
      homogeneousRaySet G = ∅ ∧ (∀ g : K G, orderOf g ≤ 3))
    (hTrivial : ∀ G : GateLibrary, AllWidthsProjectivelyFinite G → HasExactUnaryCharacters G →
      ¬ SatisfiesProductCondition G → ¬ SatisfiesMonomialCondition G →
      homogeneousRaySet G = ∅ → Nat.card (K G) = 1 → SatisfiesCliffordCondition G)
    (hOneAxis : ∀ G : GateLibrary, AllWidthsProjectivelyFinite G → HasExactUnaryCharacters G →
      ¬ SatisfiesProductCondition G → ¬ SatisfiesMonomialCondition G →
      homogeneousRaySet G = ∅ → (K G ≃* Multiplicative (ZMod 2)) → SatisfiesCliffordCondition G)
    (hCyclic : ∀ G : GateLibrary, AllWidthsProjectivelyFinite G → HasExactUnaryCharacters G →
      ¬ SatisfiesProductCondition G → ¬ SatisfiesMonomialCondition G →
      homogeneousRaySet G = ∅ → (K G ≃* Multiplicative (ZMod 3)) → SatisfiesCliffordCondition G)
    (hTwoAxes : ∀ G : GateLibrary, AllWidthsProjectivelyFinite G → HasExactUnaryCharacters G →
      ¬ SatisfiesProductCondition G → ¬ SatisfiesMonomialCondition G →
      homogeneousRaySet G = ∅ → (K G ≃* Multiplicative (ZMod 2 × ZMod 2)) →
      SatisfiesCliffordCondition G)
    (hDihedral : ∀ G : GateLibrary, AllWidthsProjectivelyFinite G → HasExactUnaryCharacters G →
      ¬ SatisfiesProductCondition G → ¬ SatisfiesMonomialCondition G →
      homogeneousRaySet G = ∅ → (K G ≃* Equiv.Perm (Fin 3)) → False)
    (hTetrahedral : ∀ G : GateLibrary, AllWidthsProjectivelyFinite G → HasExactUnaryCharacters G →
      ¬ SatisfiesProductCondition G → ¬ SatisfiesMonomialCondition G →
      homogeneousRaySet G = ∅ → (K G ≃* alternatingGroup (Fin 4)) → SatisfiesCliffordCondition G) :
    FiniteTowerRigidityTarget := by
  apply finiteTowerRigidityTarget_iff_exactCharacterTarget.mpr
  intro G hF hExact
  by_cases hProd : SatisfiesProductCondition G
  · exact Or.inl hProd
  by_cases hMon : SatisfiesMonomialCondition G
  · exact Or.inr (Or.inl hMon)
  obtain ⟨hno, horder⟩ := hResidual G hF hExact hProd hMon
  refine Or.inr (Or.inr ?_)
  rcases residual_exact_unary_group_models G hF hMon horder with he | he | he | he | he | he
  · exact hTrivial G hF hExact hProd hMon hno he
  · exact he.elim fun e => hOneAxis G hF hExact hProd hMon hno e
  · exact he.elim fun e => hCyclic G hF hExact hProd hMon hno e
  · exact he.elim fun e => hTwoAxes G hF hExact hProd hMon hno e
  · exact he.elim fun e => (hDihedral G hF hExact hProd hMon hno e).elim
  · exact he.elim fun e => hTetrahedral G hF hExact hProd hMon hno e

end
end AdditiveDichotomyRebuild.NativeFiniteTowerStructuralAssembly
