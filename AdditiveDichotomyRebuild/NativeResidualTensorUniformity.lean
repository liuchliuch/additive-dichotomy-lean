import AdditiveDichotomyRebuild.NativeResidualTensorUniformityCoordinates
import AdditiveDichotomyRebuild.NativeResidualTensorFactors

/-! Common simple-factor degrees, derived from the original source
moment assumptions and actual ambient conjugation. -/
namespace AdditiveDichotomyRebuild.NativeResidualTensorUniformity
open GateSemantics Representation NativeCentralFittingResidualSocle
open NativeSocleSimpleFactors NativeSocleSimpleFactorsProduct
open NativePrimitiveNormalRestrictionPreimage NativeNormalPRestrictionIsotypic
open NativeResidualTensorFactors NativeResidualTensorFactorsLifts
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {G : Type*} [Group G] [Fintype G] {n : ℕ}

/-- All simple lifts are expressed on the same actual Fin d index. The
complementary multiplicities and ordinary ambient bases remain explicit. -/
def UniformResidualTensorCoordinates
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) : Prop :=
  SocleResidual (G := G) ∧
    ∃ N : Subgroup (G ⧸ Subgroup.center G), MinimalNormal N ∧ Factorization N ∧
      Subgroup.center N = ⊥ ∧ ¬ IsMulCommutative N ∧
      IsIrreducible (restriction ρ (fullPreimage N)) ∧
      ∃ d : ℕ, 2 ≤ d ∧
        Nonempty (∀ i : Factor N,
          FixedFactorCoordinateData (restriction ρ (fullPreimage N))
            (factorLift (preimageProjection N) i) d)

/-- No equal-degree or uniform-coordinate premise is supplied by the
caller: both follow from the actual ambient minimal normal subgroup. -/
theorem residual_uniform_tensor_coordinates
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ)
    (hR : ResidualTensorCoordinates ρ) : UniformResidualTensorCoordinates ρ := by
  obtain ⟨hR,N,hN,hfactor,hn,hi,hC,_⟩ := hR
  have := hN.1
  have hz : Subgroup.center N = ⊥ :=
    minimal_normal_center_eq_bot hR.1.2.2.2.1 N hN
  obtain ⟨d,hd,C⟩ := ambient_uniform_factor_coordinates
    (MultiplicityBellForms.representation ρ) N hN hz hC
  exact ⟨hR,N,hN,hfactor,hz,hn,hi,d,hd,C⟩

theorem moment_two_uniform_residual_tensor_coordinates_or_clifford
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    UniformResidualTensorCoordinates ρ ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  exact (moment_two_residual_tensor_coordinates_or_clifford ρ hf hd hm).imp
    (residual_uniform_tensor_coordinates ρ) id

theorem moment_three_uniform_residual_tensor_coordinates_or_clifford
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card (Bits n)) (B : QubitMatrix n) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    UniformResidualTensorCoordinates ρ ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  exact (moment_three_residual_tensor_coordinates_or_clifford ρ hf hd B hBn hB hm).imp
    (residual_uniform_tensor_coordinates ρ) id

end
end AdditiveDichotomyRebuild.NativeResidualTensorUniformity
