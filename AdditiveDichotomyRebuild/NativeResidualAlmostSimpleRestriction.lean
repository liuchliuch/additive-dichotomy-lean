import AdditiveDichotomyRebuild.NativeResidualAlmostSimpleOuter

/-! The original unitary representation restricted to the same actual
simple socle used in the almost-simple realization. Its full preimage
acts irreducibly, and its central quotient is identified with that socle.
These are constructed outputs of the original moment hypotheses. -/
namespace AdditiveDichotomyRebuild.NativeResidualAlmostSimpleRestriction
open GateSemantics Representation
open NativeResidualAlmostSimple NativeCentralFittingResidualSocle
open NativePrimitiveNormalRestrictionPreimage NativeNormalPRestrictionIsotypic
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] [Fintype G] {n : ℕ}

/-- The group realization and the original representation use exactly
the same simple subgroup of the original projective quotient. -/
structure RestrictedAlmostSimpleData (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) where
  groupData : AlmostSimpleData (G ⧸ Subgroup.center G)
  irreducible : IsIrreducible (restriction ρ (fullPreimage groupData.simpleSubgroup))
  centerQuotientEquiv :
    fullPreimage groupData.simpleSubgroup ⧸
        Subgroup.center (fullPreimage groupData.simpleSubgroup) ≃* groupData.simpleSubgroup

/-- Every almost-simple socle produced under the original moment-two
hypotheses has the original irreducible full-preimage representation. -/
def restrictedDataOfMomentTwo
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) : RestrictedAlmostSimpleData ρ := by
  have := A.minimalNormal.1
  exact
    { groupData := A
      irreducible := moment_two_preimage_restriction_irreducible ρ hf hd hm
        A.simpleSubgroup A.nonabelian
      centerQuotientEquiv := moment_two_preimage_center_quotientEquiv ρ hf hd hm A.simpleSubgroup }

/-- The preserved-form source has the same exact compatibility of the
actual group realization and the original full-preimage representation. -/
def restrictedDataOfMomentThree
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card (Bits n)) (B : QubitMatrix n) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) : RestrictedAlmostSimpleData ρ := by
  have := A.minimalNormal.1
  exact
    { groupData := A
      irreducible := moment_three_preimage_restriction_irreducible ρ hf hd B hBn hB hm
        A.simpleSubgroup A.nonabelian
      centerQuotientEquiv := moment_three_preimage_center_quotientEquiv ρ hf hd B hBn hB hm
        A.simpleSubgroup }

/-- No socle, restriction, or quotient certificate is supplied by the
caller: the complete data is produced from the original moment two. -/
theorem moment_two_restricted_almost_simple_or_clifford
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    (SocleResidual (G := G) ∧ Nonempty (RestrictedAlmostSimpleData ρ)) ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  rcases moment_two_projective_almost_simple_or_clifford ρ hf hd hm with hR | hC
  · obtain ⟨hR,⟨A⟩⟩ := hR
    exact Or.inl ⟨hR,⟨restrictedDataOfMomentTwo ρ hf hd hm A⟩⟩
  · exact Or.inr hC

/-- The form branch keeps the actual dimension-five boundary needed by
the finite permuted-tensor obstruction. -/
theorem moment_three_restricted_almost_simple_or_clifford
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 5 ≤ Fintype.card (Bits n)) (B : QubitMatrix n) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    (SocleResidual (G := G) ∧ Nonempty (RestrictedAlmostSimpleData ρ)) ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  rcases moment_three_projective_almost_simple_or_clifford ρ hf hd B hBn hB hm with hR | hC
  · obtain ⟨hR,⟨A⟩⟩ := hR
    exact Or.inl ⟨hR,⟨restrictedDataOfMomentThree ρ hf (by omega) B hBn hB hm A⟩⟩
  · exact Or.inr hC

end
end AdditiveDichotomyRebuild.NativeResidualAlmostSimpleRestriction
