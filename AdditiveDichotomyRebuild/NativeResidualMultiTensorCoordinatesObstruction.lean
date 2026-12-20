import AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinates
import AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesAmbient
import AdditiveDichotomyRebuild.NativePermutedTensorObstructionFiniteCoordinates

/-! The original moment conditions exclude more than one simple factor.
The common coordinates, ambient site permutation and extra commutant
operator have all been constructed from the original representation. -/
namespace AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesObstruction
open GateSemantics Representation FiniteMomentCommutant
open NativeNormalPRestrictionCoordinates NativeCentralFittingResidualSocle
open NativeSocleSimpleFactors NativeSocleSimpleFactorsProduct
open NativeResidualMultiTensorCoordinates NativeResidualMultiTensorCoordinatesAmbient
open NativePermutedTensorObstructionFinite
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

theorem simple_of_subsingleton_factors {H : Type*} [Group H]
    [Subsingleton (Factor H)] (h : Factorization H) : IsSimpleGroup H := by
  obtain ⟨i₀⟩ := h.1
  letI : Unique (Factor H) := { default := i₀, uniq := fun i => Subsingleton.elim i i₀ }
  haveI : IsSimpleGroup i₀.val := (h.2.1 i₀).2.1
  obtain ⟨eprod⟩ := h.2.2.2
  let e : ((i : Factor H) → i.val) ≃* i₀.val := MulEquiv.piUnique (fun i : Factor H => i.val)
  exact (eprod.symm.trans e).isSimpleGroup

variable {G : Type*} [Group G] [Fintype G] {n : ℕ}

theorem moment_two_factors_subsingleton
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ)
    (T : Subgroup (G ⧸ Subgroup.center G)) [T.Normal]
    (C : CommonFactorCoordinateData (MultiplicityBellForms.representation ρ) T)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    Subsingleton (Factor T) := by
  by_contra hn
  haveI : Nontrivial (Factor T) := not_subsingleton_iff_nontrivial.mp hn
  haveI : NeZero C.dimension := ⟨by have := C.dimension_ge_two; omega⟩
  haveI : Nontrivial (Fin C.dimension) := Fin.nontrivial_iff_two_le.mpr C.dimension_ge_two
  apply moment_two_no_permuted_products_of_equiv ρ
    (coordinateMatrices (MultiplicityBellForms.representation ρ) C.basis)
    (basisCoordinateEquiv (MultiplicityBellForms.representation ρ) C.basis) hm
  intro g
  exact ambient_isPermutedTensor (MultiplicityBellForms.representation ρ) T
    C.basis C.matrices C.restriction C.irreducible g

theorem moment_three_factors_subsingleton
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ)
    (T : Subgroup (G ⧸ Subgroup.center G)) [T.Normal]
    (C : CommonFactorCoordinateData (MultiplicityBellForms.representation ρ) T)
    (hd : 5 ≤ Fintype.card (Bits n)) (B : QubitMatrix n) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    Subsingleton (Factor T) := by
  by_contra hn
  haveI : Nontrivial (Factor T) := not_subsingleton_iff_nontrivial.mp hn
  haveI : NeZero C.dimension := ⟨by have := C.dimension_ge_two; omega⟩
  haveI : Nontrivial (Fin C.dimension) := Fin.nontrivial_iff_two_le.mpr C.dimension_ge_two
  apply moment_three_no_permuted_products_of_equiv ρ
    (coordinateMatrices (MultiplicityBellForms.representation ρ) C.basis)
    (basisCoordinateEquiv (MultiplicityBellForms.representation ρ) C.basis) hd B hBn hB hm
  intro g
  exact ambient_isPermutedTensor (MultiplicityBellForms.representation ρ) T
    C.basis C.matrices C.restriction C.irreducible g

/-- The actual projective minimal normal subgroup is now a single
nonabelian simple group, without a supplied tensor or factor premise. -/
def SimpleResidual : Prop :=
  SocleResidual (G := G) ∧ ∃ T : Subgroup (G ⧸ Subgroup.center G),
    MinimalNormal T ∧ IsSimpleGroup T ∧ ¬ IsMulCommutative T

theorem moment_two_simple_residual_or_clifford
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    SimpleResidual (G := G) ∨ ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
      ∀ g, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  rcases moment_two_common_tensor_coordinates_or_clifford ρ hf hd hm with hR | hC
  · obtain ⟨hR,T,hT,hF,hn,⟨C⟩⟩ := hR
    have := hT.1
    have := moment_two_factors_subsingleton ρ T C hm
    exact Or.inl ⟨hR,T,hT,simple_of_subsingleton_factors hF,hn⟩
  · exact Or.inr hC

theorem moment_three_simple_residual_or_clifford
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 5 ≤ Fintype.card (Bits n)) (B : QubitMatrix n) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    SimpleResidual (G := G) ∨ ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
      ∀ g, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  rcases moment_three_common_tensor_coordinates_or_clifford ρ hf (by omega) B hBn hB hm with hR | hC
  · obtain ⟨hR,T,hT,hF,hn,⟨C⟩⟩ := hR
    have := hT.1
    have := moment_three_factors_subsingleton ρ T C hd B hBn hB hm
    exact Or.inl ⟨hR,T,hT,simple_of_subsingleton_factors hF,hn⟩
  · exact Or.inr hC

end
end AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesObstruction
