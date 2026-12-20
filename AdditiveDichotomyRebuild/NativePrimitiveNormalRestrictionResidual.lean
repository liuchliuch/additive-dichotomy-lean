import AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionPreimage
import AdditiveDichotomyRebuild.NativeSocleSimpleFactors
import AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionGeneric

/-! Original-source residual reduction with the projective minimal normal
subgroup, its actual simple-factor product, and the irreducible restriction
to its literal full preimage all selected and proved internally. -/
namespace AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionResidual
open GateSemantics NativeCentralFittingResidual NativeCentralFittingResidualSocle
open NativeSocleSimpleFactors NativePrimitiveNormalRestrictionPreimage
open NativeNormalPRestrictionIsotypic
noncomputable section
variable {G : Type*} [Group G] [Fintype G] {n : ℕ}

/-- Actual remaining objects for the tensor-permuted simple-factor step. -/
def ResidualRestriction (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) : Prop :=
  SocleResidual (G := G) ∧
  ∃ N : Subgroup (G ⧸ Subgroup.center G), MinimalNormal N ∧ Factorization N ∧
    ¬ IsMulCommutative N ∧
    Representation.IsIrreducible (restriction ρ (fullPreimage N)) ∧
    Nonempty ((fullPreimage N ⧸ Subgroup.center (fullPreimage N)) ≃* N)

/-- Source moment two internally constructs the actual irreducible
central extension of a homogeneous product of nonabelian simple factors. -/
theorem moment_two_residual_restriction_or_clifford
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    ResidualRestriction ρ ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  rcases moment_two_residual_or_clifford ρ hf hd hm with hR | hC
  · obtain ⟨N,hN,hn,hmin,_hperfect,hnonab⟩ := hR.2.2.2.2
    have := hN
    have hminimal : MinimalNormal N := ⟨hN,hn,hmin⟩
    exact Or.inl ⟨socle_residual_of_residual hR,N,hminimal,
      residual_minimal_normal_factorization hR N hminimal,hnonab,
      moment_two_preimage_restriction_irreducible ρ hf hd hm N hnonab,
      ⟨moment_two_preimage_center_quotientEquiv ρ hf hd hm N⟩⟩
  · exact Or.inr hC

/-- The actual preserved-form moment-three source supplies the same
literal residual restriction data. -/
theorem moment_three_residual_restriction_or_clifford
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card (Bits n)) (B : QubitMatrix n) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    ResidualRestriction ρ ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  rcases moment_three_residual_or_clifford ρ hf hd B hBn hB hm with hR | hC
  · obtain ⟨N,hN,hn,hmin,_hperfect,hnonab⟩ := hR.2.2.2.2
    have := hN
    have hminimal : MinimalNormal N := ⟨hN,hn,hmin⟩
    exact Or.inl ⟨socle_residual_of_residual hR,N,hminimal,
      residual_minimal_normal_factorization hR N hminimal,hnonab,
      moment_three_preimage_restriction_irreducible ρ hf hd B hBn hB hm N hnonab,
      ⟨moment_three_preimage_center_quotientEquiv ρ hf hd B hBn hB hm N⟩⟩
  · exact Or.inr hC

end
end AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionResidual
