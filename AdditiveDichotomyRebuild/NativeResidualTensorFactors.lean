import AdditiveDichotomyRebuild.NativeResidualTensorFactorsCoordinates

/-! Original-source central-extension tensor coordinates. Every projective
simple factor and each actual tensor basis is chosen inside the residual
branch; callers supply neither an irreducible restriction nor a tensor
factorization. Ambient permutation of these factors is left visible. -/
namespace AdditiveDichotomyRebuild.NativeResidualTensorFactors
open GateSemantics Representation NativeCentralFittingResidualSocle
open NativeSocleSimpleFactors NativeSocleSimpleFactorsProduct
open NativePrimitiveNormalRestrictionPreimage NativePrimitiveNormalRestrictionResidual
open NativeNormalPRestrictionIsotypic NativeResidualTensorFactorsLifts
open NativeResidualTensorFactorsCoordinates
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {G : Type*} [Group G]

/-- The actual preimage quotient is a central extension already at the
group level, independently of the stronger source center equality. -/
theorem preimageProjection_ker_central (N : Subgroup (G ⧸ Subgroup.center G)) :
    (preimageProjection N).ker ≤ Subgroup.center (fullPreimage N) := by
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro y
  apply Subtype.ext
  exact Subgroup.mem_center_iff.mp ((mem_preimageProjection_ker N x).mp hx) y.val

variable [Fintype G] {n : ℕ}

/-- Actual simple-factor tensor coordinates of the actual irreducible
full preimage. Each basis includes a faithful nontrivial simple action;
any distinct factor forces its actual complementary dimension at least two. -/
def ResidualTensorCoordinates (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) : Prop :=
  SocleResidual (G := G) ∧
  ∃ N : Subgroup (G ⧸ Subgroup.center G), MinimalNormal N ∧ Factorization N ∧
    ¬ IsMulCommutative N ∧ IsIrreducible (restriction ρ (fullPreimage N)) ∧
    (∀ i : Factor N, HasFactorCoordinates (restriction ρ (fullPreimage N))
      (factorLift (preimageProjection N) i)) ∧
    (∀ i j : Factor N, j ≠ i →
      ∃ Q : Subgroup (fullPreimage N),
        Q ≤ Subgroup.centralizer (factorLift (preimageProjection N) i : Set (fullPreimage N)) ∧
        ¬ IsMulCommutative Q)

/-- The earlier actual residual restriction now supplies all tensor data
internally, using its real quotient projection and real derived lifts. -/
theorem residual_tensor_coordinates
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hR : ResidualRestriction ρ) : ResidualTensorCoordinates ρ := by
  classical
  obtain ⟨hR,N,hN,hfactor,hn,hi,_hquot⟩ := hR
  have := hN.1
  have := hi
  have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN.2.1
  have hchar : ∀ S : Subgroup N, S.Characteristic → S = ⊥ ∨ S = ⊤ := by
    intro S hS
    have := hS
    exact minimal_normal_characteristic_simple N hN S
  have hz : Subgroup.center N = ⊥ := minimal_normal_center_eq_bot hR.1.2.2.2.1 N hN
  refine ⟨hR,N,hN,hfactor,hn,hi,?_,?_⟩
  · intro i
    exact factor_has_coordinates hchar hz (preimageProjection N) (preimageProjection_surjective N)
      (preimageProjection_ker_central N) (restriction ρ (fullPreimage N))
      (restriction_injective ρ hf (fullPreimage N)) i
  · intro i j hij
    exact other_factor_nonabelian_centralizer hchar hz (preimageProjection N)
      (preimageProjection_surjective N) (preimageProjection_ker_central N) i j hij

/-- Original fourth moment two yields actual simple-factor tensor
coordinates or the actual common Clifford frame, with no coordinate inputs. -/
theorem moment_two_residual_tensor_coordinates_or_clifford
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    ResidualTensorCoordinates ρ ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  rcases moment_two_residual_restriction_or_clifford ρ hf hd hm with hR | hC
  · exact Or.inl (residual_tensor_coordinates ρ hf hR)
  · exact Or.inr hC

/-- The actual form-preserving fourth moment three branch supplies the
same internally constructed central-product tensor coordinates. -/
theorem moment_three_residual_tensor_coordinates_or_clifford
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card (Bits n)) (B : QubitMatrix n) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    ResidualTensorCoordinates ρ ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  rcases moment_three_residual_restriction_or_clifford ρ hf hd B hBn hB hm with hR | hC
  · exact Or.inl (residual_tensor_coordinates ρ hf hR)
  · exact Or.inr hC

end
end AdditiveDichotomyRebuild.NativeResidualTensorFactors
