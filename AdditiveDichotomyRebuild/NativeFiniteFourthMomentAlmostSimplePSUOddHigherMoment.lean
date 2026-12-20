import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherOriginal
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherArithmetic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormFixedIrreducible
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpLongRootBound

/-! Converting the actual unitary root orbit into the fourth-moment contradiction. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open NativeClassTwoOperatorSystemRepresentatives NativePauliMomentOrbits
open NativeExtraspecialOperatorBasis Representation Module Matrix
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {G ι Z I : Type*} [Group G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable [Group Z] [Fintype Z] [Nonempty Z] [Fintype I]
variable (ρ : G →* Matrix.unitaryGroup ι ℂ)

def representedRootAverage (β : Z →* G) : Mat ι :=
  (Fintype.card Z : ℂ)⁻¹ • ∑ z : Z, (ρ (β z)).val

theorem representedRootAverage_formAdjoint (β : Z →* G) (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι)) :
    formAdjoint B (representedRootAverage ρ β) = representedRootAverage ρ β := by
  let u := matrixUnitHom ρ
  have h (z : Z) : formAdjoint B (ρ (β z)).val = (ρ (β z⁻¹)).val := by
    change formAdjoint B (u (β z) : Mat ι) = (u (β z⁻¹) : Mat ι)
    rw [formAdjoint_representation u B hB,← map_inv β]
  simp only [representedRootAverage,map_smul,map_sum,h]
  exact congrArg ((Fintype.card Z : ℂ)⁻¹ • ·)
    ((Equiv.inv Z).bijective.sum_comp (fun z : Z => (ρ (β z)).val))

theorem representedRootAverage_conjugation (β β' : Z →* G) (g : G)
    (e : Equiv.Perm Z) (he : ∀ z, g*β z*g⁻¹ = β' (e z)) :
    conjugationRepresentation (matrixUnitHom ρ) g (representedRootAverage ρ β) =
      representedRootAverage ρ β' := by
  let a := matrixUnitHom ρ
  have h (z : Z) : conjugationRepresentation (matrixUnitHom ρ) g (ρ (β z)).val =
      (ρ (β' (e z))).val := by
    change (a g : Mat ι) * (a (β z) : Mat ι) * (↑(a g)⁻¹ : Mat ι) = _
    rw [← Units.val_mul,← Units.val_mul,← map_inv,← map_mul,← map_mul,he]
    rfl
  simp only [representedRootAverage,map_smul,map_sum,h]
  exact congrArg ((Fintype.card Z : ℂ)⁻¹ • ·)
    (e.bijective.sum_comp (fun z : Z => (ρ (β' z)).val))

/-- Any irreducible component containing these actual root averages has
dimension at most the number of conjugate root labels. -/
theorem finrank_le_card_of_root_averages
    (β : I → Z →* G) (i₀ : I)
    (hmove : ∀ g : G, ∃ i : I, ∃ e : Equiv.Perm Z,
      ∀ z, g*β i₀ z*g⁻¹ = β i (e z))
    (hn : ∀ c : ℂ, representedRootAverage ρ (β i₀) ≠ c • 1)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation]
    (hW : ∀ i, (traceFree (representedRootAverage ρ (β i))).val ∈ W.toSubmodule) :
    finrank ℂ W.toSubmodule ≤ Fintype.card I := by
  classical
  let v (i : I) : W.toSubmodule := ⟨(traceFree (representedRootAverage ρ (β i))).val,hW i⟩
  have hv : v i₀ ≠ 0 := by
    intro he
    have he₀ : (traceFree (representedRootAverage ρ (β i₀))).val = 0 :=
      congrArg Subtype.val he
    exact hn _ (sub_eq_zero.mp he₀)
  have hV : ∀ g, W.toRepresentation g (v i₀) ∈ Set.range v := by
    intro g
    obtain ⟨i,e,he⟩ := hmove g
    refine ⟨i,Subtype.ext ?_⟩
    change (traceFree (representedRootAverage ρ (β i))).val =
      conjugationRepresentation (matrixUnitHom ρ) g
        (traceFree (representedRootAverage ρ (β i₀))).val
    rw [traceFree_conjugation,representedRootAverage_conjugation ρ (β i₀) (β i) g e he]
  have ht := span_eq_top_of_irreducible_orbit W.toRepresentation hv v hV
  have hsurj : Function.Surjective (Fintype.linearCombination ℂ v) := by
    rw [← LinearMap.range_eq_top,Fintype.range_linearCombination,ht]
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  rwa [Module.finrank_fintype_fun_eq_card] at hle

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
