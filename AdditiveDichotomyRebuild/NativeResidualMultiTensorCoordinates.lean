import AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesLiftProduct
import AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesUniform

/-! One common ordinary tensor basis for every actual derived simple lift.
All simple actions, all local dimensions and the common ambient basis are
constructed from the original residual representation. -/
namespace AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinates
open Representation GateSemantics FiniteMomentCommutant
open NativeResidualMultiTensorCoordinatesLiftProduct
open NativeResidualMultiTensorCoordinatesFinite NativeResidualMultiTensorCoordinatesSites
open NativeResidualMultiTensorCoordinatesUniform NativeResidualTensorUniformity
open NativeResidualTensorFactors NativeResidualTensorFactorsLifts
open NativeSocleSimpleFactors NativeSocleSimpleFactorsProduct
open NativePrimitiveNormalRestrictionPreimage NativePrimitiveNormalRestrictionResidual
open NativeNormalPRestrictionIsotypic NativeNormalPRestrictionDimension
open NativeNormalPRestrictionCoordinates
open NativeCentralFittingResidualSocle
open scoped BigOperators MonoidAlgebra
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Actual internally selected simultaneous coordinates. Each original
lift acts on its own full site in the single displayed ambient basis. -/
structure CommonFactorCoordinateData (ρ : Representation ℂ G V)
    (T : Subgroup (G ⧸ Subgroup.center G)) where
  dimension : ℕ
  dimension_ge_two : 2 ≤ dimension
  basis : Module.Basis (Factor T → Fin dimension) ℂ V
  matrices : ∀ i : Factor T, factorLift (preimageProjection T) i →*
    (Matrix (Fin dimension) (Fin dimension) ℂ)ˣ
  irreducible : ∀ i, IsIrreducible (matrixRepresentation (matrices i))
  restriction : ∀ i (p : factorLift (preimageProjection T) i),
    (coordinateMatrices ρ basis p.val.val).val =
      NativeMultiTensorAlgebraNormalizer.siteMatrix i (matrices i p).val

/-- The finite product recursion, faithfulness of the actual lift actions,
and the actual ambient factor orbit construct the common equal-degree
coordinates. No supplied tensor decomposition or irreducible lift
restriction appears among the hypotheses. -/
theorem preimage_common_factor_coordinates
    (ρ : Representation ℂ G V) (hf : Function.Injective ρ)
    (T : Subgroup (G ⧸ Subgroup.center G)) (hT : MinimalNormal T)
    (hz : Subgroup.center T = ⊥)
    [IsIrreducible (ρ.comp (fullPreimage T).subtype)] :
    Nonempty (CommonFactorCoordinateData ρ T) := by
  classical
  have := hT.1
  have : Nontrivial T := (Subgroup.nontrivial_iff_ne_bot T).mpr hT.2.1
  let Q (i : Factor T) := factorLift (preimageProjection T) i
  let a := factorProduct (preimageProjection T) (preimageProjection_surjective T)
    (preimageProjection_ker_central T)
  let σ : Representation ℂ (fullPreimage T) V := ρ.comp (fullPreimage T).subtype
  have : IsIrreducible σ := inferInstance
  have : Nontrivial σ.asModule := IsSimpleModule.nontrivial ℂ[fullPreimage T] σ.asModule
  have : Nontrivial V := σ.asModuleEquiv.symm.toEquiv.nontrivial
  have hchar : ∀ S : Subgroup T, S.Characteristic → S = ⊥ ∨ S = ⊤ := by
    intro S hS
    have := hS
    exact minimal_normal_characteristic_simple T hT S
  have hσ : Function.Injective σ := hf.comp Subtype.val_injective
  have hprod : IsIrreducible (σ.comp a) :=
    factorProduct_irreducible (preimageProjection T) (preimageProjection_surjective T)
      (preimageProjection_ker_central T) hchar hz σ
  have := hprod
  obtain ⟨d,hd,b,τ,hτ,hm₀⟩ := exists_finite_tensor_coordinates (fun i => Q i) (σ.comp a)
  have hm : ∀ g x y, LinearMap.toMatrix b b ((σ.comp a) g) x y =
      ∏ i, (τ i (g i)).val (x i) (y i) := by
    simpa only [LinearMap.toMatrix_apply] using hm₀
  have ha : ∀ i (p : Q i), a (Pi.mulSingle i p) = p.val := by
    intro i p
    exact factorProduct_single (preimageProjection T) (preimageProjection_surjective T)
      (preimageProjection_ker_central T) i p
  have hfi (i : Factor T) : Function.Injective (τ i) := by
    apply local_matrices_injective d (σ.comp a) b τ hm i
    exact factorProduct_single_injective (preimageProjection T)
      (preimageProjection_surjective T) (preimageProjection_ker_central T) σ hσ i
  have hdim (i : Factor T) : 2 ≤ d i := by
    have := hτ i
    have hi : Function.Injective (matrixRepresentation (τ i)) := by
      intro x y he
      apply hfi i
      apply Units.ext
      exact Matrix.toLin'.injective he
    have h := faithful_irreducible_finrank_ge_two (matrixRepresentation (τ i)) hi
      (NativeResidualTensorFactorsLifts.factorLift_nonabelian hchar hz
        (preimageProjection T) (preimageProjection_surjective T) (preimageProjection_ker_central T) i)
    simpa using h
  let C (i : Factor T) : FactorCoordinateData σ (Q i) :=
    commonFactorCoordinateData d Q a ha σ b τ hm hd hdim hτ i
  let i₀ : Factor T := Classical.choice inferInstance
  have heq : ∀ i, d i = d i₀ := by
    intro i
    exact ambient_factor_degrees_eq ρ T hT hz C i i₀
  obtain ⟨b',τ',hτ',hm',hr⟩ :=
    uniformize_actual_coordinates Q a ha σ d (d i₀) heq b τ hτ hm
  exact ⟨⟨d i₀,hdim i₀,b',τ',hτ',hr⟩⟩

variable {n : ℕ}

/-- The residual source now carries a single actual common tensor basis
for all simple factors, rather than separate binary bases. -/
def ResidualCommonTensorCoordinates (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) : Prop :=
  SocleResidual (G := G) ∧
  ∃ T : Subgroup (G ⧸ Subgroup.center G), MinimalNormal T ∧ Factorization T ∧
    ¬ IsMulCommutative T ∧
    Nonempty (CommonFactorCoordinateData (MultiplicityBellForms.representation ρ) T)

/-- Every object in the common tensor coordinates is produced internally
from the actual residual source and its actual full-preimage restriction. -/
theorem residual_common_tensor_coordinates
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hR : ResidualRestriction ρ) : ResidualCommonTensorCoordinates ρ := by
  classical
  obtain ⟨hR,T,hT,hfactor,hn,hi,hquot⟩ := hR
  have := hT.1
  have hi' : IsIrreducible ((MultiplicityBellForms.representation ρ).comp
      (fullPreimage T).subtype) := by
    have he : (MultiplicityBellForms.representation ρ).comp (fullPreimage T).subtype =
        restriction ρ (fullPreimage T) := by ext p; rfl
    rw [he]
    exact hi
  have := hi'
  have hz : Subgroup.center T = ⊥ := minimal_normal_center_eq_bot hR.1.2.2.2.1 T hT
  refine ⟨hR,T,hT,hfactor,hn,?_⟩
  apply preimage_common_factor_coordinates (MultiplicityBellForms.representation ρ) ?_ T hT hz
  intro x y he
  apply hf
  apply Subtype.ext
  exact Matrix.toLin'.injective he

/-- Original fourth moment two supplies the common tensor basis or the
actual Clifford frame, with no tensor data among its source hypotheses. -/
theorem moment_two_common_tensor_coordinates_or_clifford
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    ResidualCommonTensorCoordinates ρ ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  rcases moment_two_residual_restriction_or_clifford ρ hf hd hm with hR | hC
  · exact Or.inl (residual_common_tensor_coordinates ρ hf hR)
  · exact Or.inr hC

/-- The preserved-form fourth moment three source constructs the same
common tensor coordinates internally. -/
theorem moment_three_common_tensor_coordinates_or_clifford
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card (Bits n)) (B : QubitMatrix n) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    ResidualCommonTensorCoordinates ρ ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  rcases moment_three_residual_restriction_or_clifford ρ hf hd B hBn hB hm with hR | hC
  · exact Or.inl (residual_common_tensor_coordinates ρ hf hR)
  · exact Or.inr hC
end
end AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinates
