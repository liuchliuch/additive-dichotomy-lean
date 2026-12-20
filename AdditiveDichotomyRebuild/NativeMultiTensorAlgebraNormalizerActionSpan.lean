import AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizer
import AdditiveDichotomyRebuild.MutualCommutantMultiplicity

/-! The full site matrix algebras are the actual spans of irreducible
factor actions. Schur's lemma and the existing Jacobson density theorem
give this internally; ambient conjugation of the factor actions therefore
supplies exactly the hypotheses of the tensor normalizer. -/
namespace AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizer
open Representation FiniteMomentCommutant MutualCommutantMultiplicity
open NativePermutedTensorObstructionFinite
open scoped MonoidAlgebra
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {G H V : Type*} [Group G] [Group H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem irreducible_actionSpan_eq_top (ρ : Representation ℂ G V) [IsIrreducible ρ] :
    actionSpan ρ = ⊤ := by
  apply top_unique
  intro T _
  apply mem_actionSpan_of_commutes_commutant ρ T
  intro F hF
  let f : IntertwiningMap ρ ρ := ⟨F,(mem_commutant_iff ρ F).mp hF⟩
  obtain ⟨c,hc⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.surjective f
  have he := congrArg IntertwiningMap.toLinearMap hc
  change c • (1 : Module.End ℂ V) = F at he
  rw [← he]
  change T.comp (c • LinearMap.id) = (c • LinearMap.id).comp T
  simp only [LinearMap.comp_smul,LinearMap.smul_comp,LinearMap.comp_id,LinearMap.id_comp]

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem irreducible_matrix_span_eq_top (τ : G →* (Matrix I I ℂ)ˣ)
    [IsIrreducible (matrixRepresentation τ)] :
    Submodule.span ℂ (Set.range (matrixValue τ)) = ⊤ := by
  have he : (Submodule.span ℂ (Set.range (matrixValue τ))).map
      Matrix.toLinAlgEquiv'.toLinearMap = actionSpan (matrixRepresentation τ) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  apply top_unique
  intro A _
  have hm : Matrix.toLin' A ∈ actionSpan (matrixRepresentation τ) := by
    rw [irreducible_actionSpan_eq_top]; trivial
  rw [← he] at hm
  obtain ⟨B,hB,hBA⟩ := hm
  have hBA' : B = A := Matrix.toLin'.injective hBA
  exact hBA' ▸ hB

variable {S D : Type*} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]
local notation "C" => Config (S := S) (D := D)

theorem irreducible_site_span (i : S) (τ : G →* (Matrix D D ℂ)ˣ)
    [IsIrreducible (matrixRepresentation τ)] :
    Submodule.span ℂ (Set.range (fun g => siteMatrix i (matrixValue τ g))) =
      (siteAlgebra (D := D) i).toSubmodule := by
  have he : (Submodule.span ℂ (Set.range (matrixValue τ))).map
      (siteAlgHom (D := D) i).toLinearMap = (siteAlgebra (D := D) i).toSubmodule := by
    rw [irreducible_matrix_span_eq_top,Submodule.map_top]
    rfl
  rw [Submodule.map_span, ← Set.range_comp] at he
  exact he

variable [Nonempty D]

/-- A literal conjugacy of the actual action sets suffices. The caller
does not supply full matrix-algebra normalization as a certificate. -/
theorem conjugatesSite_of_action_range (W : (Matrix C C ℂ)ˣ) (i j : S)
    (τ : G →* (Matrix D D ℂ)ˣ) (υ : H →* (Matrix D D ℂ)ˣ)
    [IsIrreducible (matrixRepresentation τ)] [IsIrreducible (matrixRepresentation υ)]
    (h : Set.range (fun g => matrixConjAlgEquiv W (siteMatrix i (matrixValue τ g))) =
      Set.range (fun g => siteMatrix j (matrixValue υ g))) :
    ConjugatesSite W i j := by
  apply (conjugatesSite_iff_map W i j).mpr
  apply Subalgebra.toSubmodule_injective
  change ((siteAlgebra (D := D) i).toSubmodule).map
    (matrixConjAlgEquiv W).toLinearMap = (siteAlgebra (D := D) j).toSubmodule
  rw [← irreducible_site_span i τ,Submodule.map_span,← Set.range_comp]
  change Submodule.span ℂ (Set.range (fun g =>
    matrixConjAlgEquiv W (siteMatrix i (matrixValue τ g)))) = _
  rw [h,irreducible_site_span j υ]

end
end AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizer
