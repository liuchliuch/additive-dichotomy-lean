import AdditiveDichotomyRebuild.NativeParityLabelIrreducibility
import AdditiveDichotomyRebuild.NativeCharacteristicPCore

/-! The literal Pauli subgroup is the characteristic two-core as soon
as its actual binary quotient acts irreducibly. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeCharacteristicPCore Representation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {d : ℕ} {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ]

local instance intrinsicPauliPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem pauliImage_eq_twoCore (s : System (Label d) ι) (u : Γ →* MatUnit ι)
    (h : ∀ p, labelProjective s p ∈ sectorImage u)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hi : IsIrreducible (labelRepresentation (canonicalLabelQuotient s u hn))) :
    pauliImage s u h = pCore 2 (sectorImage u) := by
  let P := pauliImage s u h
  let L := sectorImage u
  let Q := canonicalLabelQuotient s u hn
  let _ : P.Normal := canonicalPauliNormal s u hn h
  have h2 : IsPGroup 2 P := by
    rintro ⟨_,p,rfl⟩
    refine ⟨1,Subtype.ext ?_⟩
    change (sectorPauli s u h p)^2 = 1
    rw [pow_two,← map_mul,show p*p = 1 from congrArg Multiplicative.ofAdd
      (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd),map_one]
  obtain ⟨E,_⟩ := canonicalPauliQuotient s u hn h
  let f : L →* Q := E.toMonoidHom.comp (QuotientGroup.mk' P)
  have hf : Function.Surjective f := E.surjective.comp (QuotientGroup.mk'_surjective P)
  have hk : f.ker = P := by
    ext g
    change E (QuotientGroup.mk' P g) = 1 ↔ g ∈ P
    rw [← E.map_one, E.injective.eq_iff]
    exact QuotientGroup.eq_one_iff g
  have hfaith : Function.Injective (labelRepresentation Q) := by
    intro a b h
    exact Subtype.ext (LinearEquiv.toLinearMap_injective h)
  let _ : IsIrreducible (labelRepresentation Q) := hi
  let _ : ((pCore 2 L).map f).Normal := Subgroup.Normal.map inferInstance f hf
  have hbot : (pCore 2 L).map f = ⊥ :=
    normal_p_subgroup_eq_bot (labelRepresentation Q) hfaith _ ((pCore_isPGroup 2 L).map f)
  apply le_antisymm (normal_p_subgroup_le_pCore P h2)
  rw [← hk]
  exact (Subgroup.map_eq_bot_iff _).mp hbot

theorem representedPauli_characteristic_of_canonical (s : System (Label d) ι) (u : Γ →* MatUnit ι)
    (h : ∀ p, labelProjective s p ∈ sectorImage u)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hi : IsIrreducible (labelRepresentation (canonicalLabelQuotient s u hn))) :
    ((representedPauli s).subgroupOf (sectorImage u)).Characteristic := by
  have he : (representedPauli s).subgroupOf (sectorImage u) = pauliImage s u h := by
    ext g
    change g.val ∈ (labelProjective s).range ↔ g ∈ pauliImage s u h
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨p,Subtype.ext hp⟩
    · rintro ⟨p,hp⟩
      exact ⟨p,congrArg Subtype.val hp⟩
  rw [he,pauliImage_eq_twoCore s u h hn hi]
  infer_instance

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
