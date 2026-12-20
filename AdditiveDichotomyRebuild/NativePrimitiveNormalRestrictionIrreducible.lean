import AdditiveDichotomyRebuild.NativePrimitiveNormalRestriction
import AdditiveDichotomyRebuild.NativeTensorAlgebraNormalizer
import AdditiveDichotomyRebuild.NativeNormalPRestrictionCoordinates
import AdditiveDichotomyRebuild.NativeNormalPRestrictionDimension
import AdditiveDichotomyRebuild.NativeDesignGLTensorIndecomposabilityCoordinates

/-! # Irreducible restrictions to actual nonabelian normal subgroups

The source fourth moment supplies a faithful simple constituent and its actual
isotypic evaluation equivalence. Normality then makes every ambient matrix a
tensor product in the resulting coordinates. The fourth-moment obstruction
forces the multiplicity to be one, so the original restriction is irreducible.
-/
namespace AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionIrreducible
open Representation NativeNormalPRestrictionIsotypic
open NativePrimitiveNormalRestriction
open NativeNormalPRestrictionCoordinates NativeNormalPRestrictionDimension
open NativeTensorAlgebraNormalizer NativeDesignGLTensorIndecomposability
open FiniteMomentCommutant
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- Moment two forces the actual restriction to any nonabelian normal
subgroup to be irreducible; no restriction-irreducibility premise is used. -/
theorem moment_two_nonabelian_normal_restriction_irreducible
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (P : Subgroup G) [P.Normal]
    (hn : ¬ IsMulCommutative P) : IsIrreducible (restriction ρ P) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S, hS, hfS, ⟨E⟩⟩ := NativePrimitiveNormalRestriction.moment_two_exists_faithful_tensor ρ hf hd hm P
  let : IsIrreducible S.toRepresentation := hS
  have hs := faithful_irreducible_finrank_ge_two S.toRepresentation hfS hn
  have hp := multiplicity_pos_of_tensor_equiv S.toRepresentation (restriction ρ P) E
  have hmult : Module.finrank ℂ (IntertwiningMap S.toRepresentation (restriction ρ P)) = 1 := by
    by_contra h
    have hj : 2 ≤ Module.finrank ℂ (IntertwiningMap S.toRepresentation (restriction ρ P)) := by omega
    let : Nontrivial (Index S.toSubmodule) := Fin.nontrivial_iff_two_le.mpr hs
    let : Nontrivial (Index (IntertwiningMap S.toRepresentation (restriction ρ P))) :=
      Fin.nontrivial_iff_two_le.mpr hj
    let : IsIrreducible (matrixRepresentation (simpleMatrices S.toRepresentation)) :=
      simpleMatrices_irreducible S.toRepresentation
    exact moment_two_tensor_indecomposable_of_equiv ρ
      (ambientMatrices (MultiplicityBellForms.representation ρ) S.toRepresentation E)
      (ambientCoordinateEquiv (MultiplicityBellForms.representation ρ) S.toRepresentation E) hm
      (normal_subgroup_tensor_factors P _ (simpleMatrices S.toRepresentation)
        (restriction_matrix (MultiplicityBellForms.representation ρ) S.toRepresentation E))
  exact irreducible_of_tensor_equiv_multiplicity_one S.toRepresentation (restriction ρ P) E hmult

/-- The form-preserving moment-three branch gives the same actual
irreducibility, with both the constituent and its tensor coordinates internal. -/
theorem moment_three_nonabelian_normal_restriction_irreducible
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal]
    (hn : ¬ IsMulCommutative P) : IsIrreducible (restriction ρ P) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S, hS, hfS, ⟨E⟩⟩ := NativePrimitiveNormalRestriction.moment_three_exists_faithful_tensor ρ hf hd B hBn hB hm P
  let : IsIrreducible S.toRepresentation := hS
  have hs := faithful_irreducible_finrank_ge_two S.toRepresentation hfS hn
  have hp := multiplicity_pos_of_tensor_equiv S.toRepresentation (restriction ρ P) E
  have hmult : Module.finrank ℂ (IntertwiningMap S.toRepresentation (restriction ρ P)) = 1 := by
    by_contra h
    have hj : 2 ≤ Module.finrank ℂ (IntertwiningMap S.toRepresentation (restriction ρ P)) := by omega
    let : Nontrivial (Index S.toSubmodule) := Fin.nontrivial_iff_two_le.mpr hs
    let : Nontrivial (Index (IntertwiningMap S.toRepresentation (restriction ρ P))) :=
      Fin.nontrivial_iff_two_le.mpr hj
    let : IsIrreducible (matrixRepresentation (simpleMatrices S.toRepresentation)) :=
      simpleMatrices_irreducible S.toRepresentation
    exact moment_three_tensor_indecomposable_of_equiv ρ
      (ambientMatrices (MultiplicityBellForms.representation ρ) S.toRepresentation E)
      (ambientCoordinateEquiv (MultiplicityBellForms.representation ρ) S.toRepresentation E)
      B hBn hB hm
      (normal_subgroup_tensor_factors P _ (simpleMatrices S.toRepresentation)
        (restriction_matrix (MultiplicityBellForms.representation ρ) S.toRepresentation E))
  exact irreducible_of_tensor_equiv_multiplicity_one S.toRepresentation (restriction ρ P) E hmult

end
end AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionIrreducible
