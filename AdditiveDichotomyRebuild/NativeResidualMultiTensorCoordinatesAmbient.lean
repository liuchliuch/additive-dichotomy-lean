import AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizerActionSpan
import AdditiveDichotomyRebuild.NativeResidualTensorFactorsPermutation
import AdditiveDichotomyRebuild.NativeNormalPRestrictionCoordinates

/-! The original ambient group permutes the actual derived simple lifts.
In the common tensor coordinates, their irreducible action spans are the
full site algebras, so every ambient matrix is a permuted tensor product. -/
namespace AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesAmbient
open Representation FiniteMomentCommutant NativeNormalPRestrictionCoordinates
open NativeSocleSimpleFactorsProduct NativeResidualTensorFactorsLifts
open NativePrimitiveNormalRestrictionPreimage NativeResidualTensorFactorsPermutation
open NativeMultiTensorAlgebraNormalizer NativePermutedTensorObstructionFinite
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (T : Subgroup (G ⧸ Subgroup.center G)) [T.Normal]
variable {d : ℕ} [NeZero d]
variable (b : Module.Basis (Factor T → Fin d) ℂ V)
variable (τ : ∀ i : Factor T, factorLift (preimageProjection T) i →*
  (Matrix (Fin d) (Fin d) ℂ)ˣ)
variable (hrest : ∀ (i : Factor T) (p : factorLift (preimageProjection T) i),
  (coordinateMatrices ρ b p.val.val).val = siteMatrix i (τ i p).val)

include hrest

theorem ambient_conjugates_factor_matrix (g : G) (i : Factor T)
    (p : factorLift (preimageProjection T) i) :
    matrixConjAlgEquiv (coordinateMatrices ρ b g) (siteMatrix i (τ i p).val) =
      siteMatrix (ambientFactorPermutation T g i)
        (τ (ambientFactorPermutation T g i)
          (factorLiftEquiv (preimageProjection T)
            (MulAut.conjNormal (H := fullPreimage T) g)
            (MulAut.conjNormal (H := T) (QuotientGroup.mk' (Subgroup.center G) g))
            (ambient_projection_intertwines T g) i p)).val := by
  rw [← hrest, ← hrest]
  change (coordinateMatrices ρ b g).val * (coordinateMatrices ρ b p.val.val).val *
    (↑((coordinateMatrices ρ b g)⁻¹) : Matrix (Factor T → Fin d) (Factor T → Fin d) ℂ) =
      (coordinateMatrices ρ b (g*p.val.val*g⁻¹)).val
  simp only [map_mul,map_inv,Units.val_mul]

theorem ambient_factor_action_range (g : G) (i : Factor T) :
    Set.range (fun p : factorLift (preimageProjection T) i =>
      matrixConjAlgEquiv (coordinateMatrices ρ b g) (siteMatrix i (matrixValue (τ i) p))) =
    Set.range (fun p : factorLift (preimageProjection T) (ambientFactorPermutation T g i) =>
      siteMatrix (ambientFactorPermutation T g i) (matrixValue (τ (ambientFactorPermutation T g i)) p)) := by
  let a : factorLift (preimageProjection T) i ≃*
      factorLift (preimageProjection T) (ambientFactorPermutation T g i) :=
    factorLiftEquiv (preimageProjection T)
    (MulAut.conjNormal (H := fullPreimage T) g)
    (MulAut.conjNormal (H := T) (QuotientGroup.mk' (Subgroup.center G) g))
    (ambient_projection_intertwines T g) i
  ext X
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨a p,(ambient_conjugates_factor_matrix ρ T b τ hrest g i p).symm⟩
  · rintro ⟨q,rfl⟩
    refine ⟨a.symm q,?_⟩
    have he := ambient_conjugates_factor_matrix ρ T b τ hrest g i (a.symm q)
    change matrixConjAlgEquiv (coordinateMatrices ρ b g)
      (siteMatrix i (matrixValue (τ i) (a.symm q))) =
      siteMatrix (ambientFactorPermutation T g i)
        (matrixValue (τ (ambientFactorPermutation T g i)) (a (a.symm q))) at he
    rw [a.apply_symm_apply] at he
    exact he

/-- The actual original ambient matrices normalize the full local matrix
algebras. Neither algebra normalization nor tensor factors are assumptions. -/
theorem ambient_conjugates_sites
    (hτ : ∀ i, IsIrreducible (matrixRepresentation (τ i))) (g : G) (i : Factor T) :
    ConjugatesSite (coordinateMatrices ρ b g) i (ambientFactorPermutation T g i) := by
  haveI := hτ i
  haveI := hτ (ambientFactorPermutation T g i)
  exact conjugatesSite_of_action_range (coordinateMatrices ρ b g) i
    (ambientFactorPermutation T g i) (τ i) (τ (ambientFactorPermutation T g i))
    (ambient_factor_action_range ρ T b τ hrest g i)

/-- Every element of the original group, including elements outside the
normal subgroup, is a literal permuted tensor matrix in the common basis. -/
theorem ambient_isPermutedTensor [Nonempty (Factor T)]
    (hτ : ∀ i, IsIrreducible (matrixRepresentation (τ i))) (g : G) :
    IsPermutedTensor (coordinateMatrices ρ b g).val :=
  isPermutedTensor_of_permutesSites (coordinateMatrices ρ b g) (ambientFactorPermutation T g)
    (ambient_conjugates_sites ρ T b τ hrest hτ g)

end
end AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesAmbient
