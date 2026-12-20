import AdditiveDichotomyRebuild.NativeResidualTensorUniformityOrbit
import AdditiveDichotomyRebuild.NativeResidualTensorUniformityDimension
import AdditiveDichotomyRebuild.NativeResidualTensorFactorsCoordinates

/-! Uniform degrees in the actual ambient conjugation orbit.  The change
of tensor coordinates is the original ambient representation matrix. -/
namespace AdditiveDichotomyRebuild.NativeResidualTensorUniformity
open Representation FiniteMomentCommutant
open NativeNormalPRestrictionCoordinates NativeResidualTensorFactorsCoordinates
open NativeResidualTensorFactorsLifts NativeResidualTensorFactorsPermutation
open NativePrimitiveNormalRestrictionPreimage NativeSocleSimpleFactorsProduct
open NativeCentralFittingResidualSocle
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

section Pullback
variable {P Q W : Type*} [Group P] [Group Q] [AddCommGroup W] [Module ℂ W]

/-- A group equivalence preserves irreducibility, including between
different subgroup types. -/
theorem irreducible_comp_equiv (σ : Representation ℂ Q W)
    [IsIrreducible σ] (a : P ≃* Q) : IsIrreducible (σ.comp a.toMonoidHom) := by
  let E : Subrepresentation (σ.comp a.toMonoidHom) ≃o Subrepresentation σ :=
    { toFun S :=
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule q w hw := by
            simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
              MulEquiv.apply_symm_apply] using S.apply_mem_toSubmodule (a.symm q) hw }
      invFun S :=
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule p w hw := S.apply_mem_toSubmodule (a p) hw }
      left_inv S := by ext w; rfl
      right_inv S := by ext w; rfl
      map_rel_iff' := by rfl }
  exact E.isSimpleOrder
end Pullback

section Coordinates
variable {M V : Type*} [Group M] [AddCommGroup V] [Module ℂ V]

/-- Chosen simple tensor coordinates are actual output data. -/
structure FactorCoordinateData (ρ : Representation ℂ M V) (P : Subgroup M) where
  dimension : ℕ
  multiplicity : ℕ
  dimension_ge_two : 2 ≤ dimension
  multiplicity_pos : 0 < multiplicity
  basis : Module.Basis (Fin dimension × Fin multiplicity) ℂ V
  matrices : P →* (Matrix (Fin dimension) (Fin dimension) ℂ)ˣ
  irreducible : IsIrreducible (matrixRepresentation matrices)
  restriction : ∀ p : P, (coordinateMatrices ρ basis p.val).val =
    (matrices p).val ⊗ₖ (1 : Matrix (Fin multiplicity) (Fin multiplicity) ℂ)

theorem factorCoordinateData_nonempty (ρ : Representation ℂ M V) (P : Subgroup M)
    (h : HasFactorCoordinates ρ P) : Nonempty (FactorCoordinateData ρ P) := by
  obtain ⟨d,e,hd,he,b,τ,hτ,hrest,_⟩ := h
  exact ⟨⟨d,e,hd,he,b,τ,hτ,hrest⟩⟩

/-- The same genuine coordinates with a prescribed common local index. -/
structure FixedFactorCoordinateData (ρ : Representation ℂ M V) (P : Subgroup M)
    (d : ℕ) where
  multiplicity : ℕ
  multiplicity_pos : 0 < multiplicity
  basis : Module.Basis (Fin d × Fin multiplicity) ℂ V
  matrices : P →* (Matrix (Fin d) (Fin d) ℂ)ˣ
  irreducible : IsIrreducible (matrixRepresentation matrices)
  restriction : ∀ p : P, (coordinateMatrices ρ basis p.val).val =
    (matrices p).val ⊗ₖ (1 : Matrix (Fin multiplicity) (Fin multiplicity) ℂ)

/-- Equality of the degrees reindexes the actual basis and all subgroup
matrices together; it does not discard the restriction equation. -/
def FactorCoordinateData.fixed {ρ : Representation ℂ M V} {P : Subgroup M}
    (C : FactorCoordinateData ρ P) (d : ℕ) (h : C.dimension = d) :
    FixedFactorCoordinateData ρ P d := by
  subst d
  exact ⟨C.multiplicity,C.multiplicity_pos,C.basis,C.matrices,C.irreducible,C.restriction⟩

end Coordinates

section Conjugate
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [Nontrivial V]
variable (ρ : Representation ℂ G V) (M : Subgroup G)

/-- Ambient conjugation, expressed in the two independently chosen
ordinary bases, is a nonzero rectangular tensor intertwiner. -/
theorem conjugate_factor_degree_eq (P Q : Subgroup M)
    (C : FactorCoordinateData (ρ.comp M.subtype) P)
    (D : FactorCoordinateData (ρ.comp M.subtype) Q)
    (g : G) (a : P ≃* Q)
    (ha : ∀ p : P, (a p).val.val = g * p.val.val * g⁻¹) :
    C.dimension = D.dimension := by
  classical
  let σ := D.matrices.comp a.toMonoidHom
  have hσ : IsIrreducible (matrixRepresentation σ) := by
    have := D.irreducible
    exact irreducible_comp_equiv (matrixRepresentation D.matrices) a
  have := C.irreducible
  let U := LinearMap.toMatrix C.basis D.basis (ρ g)
  have hU : U ≠ 0 := by
    intro hz
    have hg : ρ g = 0 := (LinearMap.toMatrix C.basis D.basis).injective (by simpa [U] using hz)
    have h1 : (1 : Module.End ℂ V) = 0 := by
      have h := map_mul ρ g⁻¹ g
      simpa [hg] using h.symm
    exact one_ne_zero h1
  apply tensor_intertwiner_factor_dim_eq C.matrices σ U hU
  intro p
  change U * ((C.matrices p).val ⊗ₖ (1 : Matrix (Fin C.multiplicity) (Fin C.multiplicity) ℂ)) =
    ((D.matrices (a p)).val ⊗ₖ (1 : Matrix (Fin D.multiplicity) (Fin D.multiplicity) ℂ)) * U
  rw [← C.restriction p, ← D.restriction (a p)]
  change LinearMap.toMatrix C.basis D.basis (ρ g) *
      LinearMap.toMatrix C.basis C.basis (ρ p.val.val) =
    LinearMap.toMatrix D.basis D.basis (ρ (a p).val.val) *
      LinearMap.toMatrix C.basis D.basis (ρ g)
  rw [← LinearMap.toMatrix_comp C.basis C.basis D.basis,
    ← LinearMap.toMatrix_comp C.basis D.basis D.basis]
  congr 1
  change ρ g * ρ p.val.val = ρ (a p).val.val * ρ g
  rw [← map_mul, ← map_mul, ha]
  congr 1
  group

end Conjugate

section Ambient
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [Nontrivial V]
  (ρ : Representation ℂ G V)
  (T : Subgroup (G ⧸ Subgroup.center G)) [T.Normal]

/-- All independently constructed degrees agree because the conjugator
comes from G, whose original representation supplies the intertwiner. -/
theorem ambient_factor_degrees_eq (hT : MinimalNormal T)
    (hz : Subgroup.center T = ⊥)
    (C : ∀ i : Factor T, FactorCoordinateData (ρ.comp (fullPreimage T).subtype)
      (factorLift (preimageProjection T) i)) (i j : Factor T) :
    (C i).dimension = (C j).dimension := by
  obtain ⟨g,hg⟩ := ambientFactorPermutation_transitive T hT hz i j
  let a := factorLiftEquiv (preimageProjection T)
    (MulAut.conjNormal (H := fullPreimage T) g)
    (MulAut.conjNormal (H := T) (QuotientGroup.mk' (Subgroup.center G) g))
    (ambient_projection_intertwines T g) i
  have h : (C i).dimension = (C (ambientFactorPermutation T g i)).dimension := by
    apply conjugate_factor_degree_eq ρ (fullPreimage T) _ _ (C i)
      (C (ambientFactorPermutation T g i)) g a
    intro p
    rfl
  exact h.trans (congrArg (fun k => (C k).dimension) hg)

/-- Uniform Fin d coordinates are an output, for any internally produced
family of simple-factor coordinates. -/
theorem ambient_uniform_factor_coordinates [Finite T]
    (hT : MinimalNormal T) (hz : Subgroup.center T = ⊥)
    (hC : ∀ i : Factor T, HasFactorCoordinates (ρ.comp (fullPreimage T).subtype)
      (factorLift (preimageProjection T) i)) :
    ∃ d : ℕ, 2 ≤ d ∧
      Nonempty (∀ i : Factor T,
        FixedFactorCoordinateData (ρ.comp (fullPreimage T).subtype)
          (factorLift (preimageProjection T) i) d) := by
  classical
  have : Nontrivial T := (Subgroup.nontrivial_iff_ne_bot T).mpr hT.2.1
  let C (i : Factor T) := Classical.choice
    (factorCoordinateData_nonempty _ _ (hC i))
  let i₀ : Factor T := Classical.choice inferInstance
  refine ⟨(C i₀).dimension,(C i₀).dimension_ge_two,⟨?_⟩⟩
  intro i
  exact (C i).fixed (C i₀).dimension (ambient_factor_degrees_eq ρ T hT hz C i i₀)

end Ambient
end
end AdditiveDichotomyRebuild.NativeResidualTensorUniformity
