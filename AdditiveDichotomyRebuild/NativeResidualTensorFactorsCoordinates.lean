import AdditiveDichotomyRebuild.NativeResidualTensorFactorsDimension
import AdditiveDichotomyRebuild.NativeResidualTensorFactorsLifts
import AdditiveDichotomyRebuild.NativeTensorAlgebraNormalizer

/-! Actual two-factor ordinary coordinates of the irreducible central
extension, internally constructed from each of its derived simple lifts. -/
namespace AdditiveDichotomyRebuild.NativeResidualTensorFactorsCoordinates
open Representation NativeResidualTensorFactorsIsotypic
open NativeResidualTensorFactorsDimension NativeResidualTensorFactorsLifts
open NativeNormalPRestrictionCoordinates NativeNormalPRestrictionDimension
open NativeTensorAlgebraNormalizer FiniteMomentCommutant
open NativeSocleSimpleFactorsProduct
open scoped Kronecker MonoidAlgebra
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {M N V : Type*} [Group M] [Group N]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- An actual chosen basis and simple factor matrices, including the
literal subgroup action and product form of the entire extension action.
The final clause records that a second nonabelian commuting factor makes
the second coordinate dimension nontrivial. This is an output predicate. -/
def HasFactorCoordinates (ρ : Representation ℂ M V) (P : Subgroup M) : Prop :=
  ∃ d e : ℕ, 2 ≤ d ∧ 0 < e ∧
    ∃ b : Module.Basis (Fin d × Fin e) ℂ V,
    ∃ τ : P →* (Matrix (Fin d) (Fin d) ℂ)ˣ,
      IsIrreducible (matrixRepresentation τ) ∧
      (∀ p : P, (coordinateMatrices ρ b p.val).val =
        (τ p).val ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) ∧
      (∀ g : M, ∃ A : Matrix (Fin d) (Fin d) ℂ, ∃ B : Matrix (Fin e) (Fin e) ℂ,
        (coordinateMatrices ρ b g).val = A ⊗ₖ B) ∧
      ((∃ Q : Subgroup M, Q ≤ Subgroup.centralizer (P : Set M) ∧ ¬ IsMulCommutative Q)
        → 2 ≤ e)

/-- Faithfulness and irreducibility of the actual central product supply
every coordinate object, simple factor, intertwining equation and
nontriviality bound internally. -/
theorem central_product_has_factor_coordinates
    (ρ : Representation ℂ M V) [IsIrreducible ρ] (hf : Function.Injective ρ)
    (P : Subgroup M) [P.Normal] [Fintype P]
    (hgen : P ⊔ Subgroup.centralizer (P : Set M) = ⊤)
    (hn : ¬ IsMulCommutative P) : HasFactorCoordinates ρ P := by
  classical
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[M] ρ.asModule
  have : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨S,hS,hfS,⟨E⟩⟩ := central_product_exists_faithful_tensor P ρ hgen hf
  have := hS
  have hs := faithful_irreducible_finrank_ge_two S.toRepresentation hfS hn
  have he := multiplicity_pos_of_tensor_equiv S.toRepresentation (ρ.comp P.subtype) E
  have : Nonempty (Index S.toSubmodule) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nonempty (Index (IntertwiningMap S.toRepresentation (ρ.comp P.subtype))) :=
    Fin.pos_iff_nonempty.mp he
  have : IsIrreducible (matrixRepresentation (simpleMatrices S.toRepresentation)) :=
    simpleMatrices_irreducible S.toRepresentation
  refine ⟨_,_,hs,he,ambientBasis ρ S.toRepresentation E,simpleMatrices S.toRepresentation,
    inferInstance,restriction_matrix ρ S.toRepresentation E,?_,?_⟩
  · exact normal_subgroup_tensor_factors P (ambientMatrices ρ S.toRepresentation E)
      (simpleMatrices S.toRepresentation) (restriction_matrix ρ S.toRepresentation E)
  · rintro ⟨Q,hQ,hnQ⟩
    exact multiplicity_ge_two_of_nonabelian_centralizer ρ hf P Q hQ hnQ
      S.toRepresentation E

/-- Each literal derived simple lift in a central extension has actual
tensor coordinates. No factor-normality in an outer group is assumed. -/
theorem factor_has_coordinates [Fintype M] [Finite N] [Nontrivial N]
    (hchar : ∀ S : Subgroup N, S.Characteristic → S = ⊥ ∨ S = ⊤)
    (hz : Subgroup.center N = ⊥)
    (f : M →* N) (hf : Function.Surjective f) (hk : f.ker ≤ Subgroup.center M)
    (ρ : Representation ℂ M V) [IsIrreducible ρ] (hρ : Function.Injective ρ)
    (i : Factor N) : HasFactorCoordinates ρ (factorLift f i) := by
  classical
  have := i.property.1
  exact central_product_has_factor_coordinates ρ hρ (factorLift f i)
    (factor_sup_centralizer_eq_top hchar hz f hf hk i)
    (factorLift_nonabelian hchar hz f hf hk i)

/-- A distinct actual simple lift supplies the nonabelian commuting
subgroup used in the second-dimension bound; it is not an extra premise. -/
theorem other_factor_nonabelian_centralizer [Finite N] [Nontrivial N]
    (hchar : ∀ S : Subgroup N, S.Characteristic → S = ⊥ ∨ S = ⊤)
    (hz : Subgroup.center N = ⊥)
    (f : M →* N) (hf : Function.Surjective f) (hk : f.ker ≤ Subgroup.center M)
    (i j : Factor N) (hne : j ≠ i) :
    ∃ Q : Subgroup M, Q ≤ Subgroup.centralizer (factorLift f i : Set M) ∧
      ¬ IsMulCommutative Q :=
  ⟨factorLift f j,factorLifts_centralize f hf hk j i hne,
    factorLift_nonabelian hchar hz f hf hk j⟩

end
end AdditiveDichotomyRebuild.NativeResidualTensorFactorsCoordinates
