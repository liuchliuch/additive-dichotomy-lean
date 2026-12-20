import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyNormalizer
import AdditiveDichotomyRebuild.NativeMomentTwoCoreClifford

/-! # Normalization of the intrinsic Pauli system from the actual source core

The projective Pauli group constructed from a faithful irreducible normal
class-two subgroup is exactly its actual represented projective image.
Normality therefore supplies normalization by every original group element.
For the original native width group this includes every physical permutation
and every ordered native placement, with no extra normalization premises.
-/
namespace AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblySourceNormalizer
open GateSemantics ProjectiveTower NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemPairing NativeClassTwoOperatorSystemRepresentatives
open NativeClassTwoOperatorSystem NativeClassTwoPauliFrame
open NativeNormalClassTwoCliffordFrame
open NativeFiniteTowerCliffordAssemblyUnaryRays NativeFiniteTowerCliffordAssemblyNormalizer
open NativeFiniteTowerCliffordAssemblyPauliInclusion NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeCanonicalPauliFrame
open NativeCharacteristicPCore NativeFiniteFittingSymplectic
open NativeTensorAlgebraNormalizerRestriction NativeNormalAbelianScalars
open scoped commutatorElement
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

section NormalSubgroup
variable {Γ : Type*} [Group Γ] [Fintype Γ] {n : ℕ}

/-- Every element of the original normal subgroup lies on the ray of its
chosen central-quotient representative. Thus the generated projective
Pauli group is the actual subgroup image, not an abstract isomorphic copy. -/
theorem operatorSystem_projective_image (P : Subgroup Γ)
    (ρ : Γ →* Matrix.unitaryGroup (Bits n) ℂ)
    [Representation.IsIrreducible (MultiplicityBellForms.representation (ρ.comp P.subtype))]
    (hf : Function.Injective ρ) (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P) :
    let _ := quotientCommGroup hc
    projectivePauli (operatorSystem (ρ.comp P.subtype) (hf.comp Subtype.val_injective) hc) =
      P.map (project.comp (Unitary.toUnits.comp ρ)) := by
  classical
  let _ := quotientCommGroup hc
  let s := operatorSystem (ρ.comp P.subtype) (hf.comp Subtype.val_injective) hc
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨q, rfl⟩
    exact ⟨(representativeElement q).val, (representativeElement q).property, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    apply project_mem_of_pauliRay s
    obtain ⟨c, hc1, he⟩ := matrix_eq_phase_representative (ρ.comp P.subtype) (⟨g, hg⟩ : P)
    have hcn : c ≠ 0 := by intro hz; rw [hz, norm_zero] at hc1; exact zero_ne_one hc1
    exact ⟨QuotientGroup.mk (⟨g, hg⟩ : P), c, hcn, he⟩

/-- Actual subgroup normality supplies all ambient normalizers of the
internally constructed operator system. -/
theorem normal_subgroup_normalizes_operatorSystem (P : Subgroup Γ) [P.Normal]
    (ρ : Γ →* Matrix.unitaryGroup (Bits n) ℂ)
    [Representation.IsIrreducible (MultiplicityBellForms.representation (ρ.comp P.subtype))]
    (hf : Function.Injective ρ) (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P) (g : Γ) :
    let _ := quotientCommGroup hc
    project (Unitary.toUnits (ρ g)) ∈ Subgroup.normalizer
      (projectivePauli (operatorSystem (ρ.comp P.subtype)
        (hf.comp Subtype.val_injective) hc) : Set _) := by
  let _ := quotientCommGroup hc
  rw [operatorSystem_projective_image P ρ hf hc]
  exact image_normalized P (project.comp (Unitary.toUnits.comp ρ)) g

end NormalSubgroup

section MomentTwoCore
variable {Γ : Type*} [Group Γ] [Fintype Γ] {n : ℕ}
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem coreClassTwo (ρ : Γ →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    ∀ a b : pCore 2 Γ, ⁅a,b⁆ ∈ Subgroup.center (pCore 2 Γ) :=
  moment_two_normal_p_class_two ρ hf hd hm (pCore 2 Γ) (pCore_isPGroup 2 Γ)

theorem core_nonabelian (ρ : Γ →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (hn : ¬ pCore 2 Γ ≤ Subgroup.center Γ) : ¬ IsMulCommutative (pCore 2 Γ) := by
  intro ha
  let : IsMulCommutative (pCore 2 Γ) := ha
  exact hn (moment_two_normal_abelian_central ρ hf hd hm (pCore 2 Γ) (fun a b => mul_comm' a b))

theorem coreRestrictionIrreducible (ρ : Γ →* Matrix.unitaryGroup (Bits n) ℂ)
    (hf : Function.Injective ρ) (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (hn : ¬ pCore 2 Γ ≤ Subgroup.center Γ) :
    Representation.IsIrreducible
      (MultiplicityBellForms.representation (ρ.comp (pCore 2 Γ).subtype)) :=
  moment_two_nonabelian_normal_p_restriction_irreducible ρ hf hd hm (pCore 2 Γ)
    (pCore_isPGroup 2 Γ) (core_nonabelian ρ hf hd hm hn)

/-- The literal source core, with its actual quotient labels, produces
the ambient binary Pauli system internally. -/
def momentTwoCoreSystem (ρ : Γ →* Matrix.unitaryGroup (Bits n) ℂ)
    (hf : Function.Injective ρ) (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (hn : ¬ pCore 2 Γ ≤ Subgroup.center Γ) :
    let _ := quotientCommGroup (coreClassTwo ρ hf hd hm)
    System (CentralQuotient (pCore 2 Γ)) (Bits n) := by
  let _ := quotientCommGroup (coreClassTwo ρ hf hd hm)
  let _ := coreRestrictionIrreducible ρ hf hd hm hn
  exact operatorSystem (ρ.comp (pCore 2 Γ).subtype)
    (hf.comp Subtype.val_injective) (coreClassTwo ρ hf hd hm)

theorem momentTwoCoreSystem_binary (ρ : Γ →* Matrix.unitaryGroup (Bits n) ℂ)
    (hf : Function.Injective ρ) (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    ∀ q : CentralQuotient (pCore 2 Γ), q * q = 1 := by
  apply quotient_exponent_two
  intro a
  simpa only [pow_two] using
    moment_two_normal_p_power_central ρ hf hd hm (pCore 2 Γ) (pCore_isPGroup 2 Γ) a

/-- The intrinsic Pauli system represents exactly the actual characteristic
core projective image. -/
theorem momentTwoCoreSystem_projective_image (ρ : Γ →* Matrix.unitaryGroup (Bits n) ℂ)
    (hf : Function.Injective ρ) (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (hn : ¬ pCore 2 Γ ≤ Subgroup.center Γ) :
    let _ := quotientCommGroup (coreClassTwo ρ hf hd hm)
    projectivePauli (momentTwoCoreSystem ρ hf hd hm hn) =
      (pCore 2 Γ).map (project.comp (Unitary.toUnits.comp ρ)) := by
  let _ := quotientCommGroup (coreClassTwo ρ hf hd hm)
  let _ := coreRestrictionIrreducible ρ hf hd hm hn
  exact operatorSystem_projective_image (pCore 2 Γ) ρ hf (coreClassTwo ρ hf hd hm)

theorem momentTwoCoreSystem_normalized (ρ : Γ →* Matrix.unitaryGroup (Bits n) ℂ)
    (hf : Function.Injective ρ) (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (hn : ¬ pCore 2 Γ ≤ Subgroup.center Γ) (g : Γ) :
    let _ := quotientCommGroup (coreClassTwo ρ hf hd hm)
    project (Unitary.toUnits (ρ g)) ∈ Subgroup.normalizer
      (projectivePauli (momentTwoCoreSystem ρ hf hd hm hn) : Set _) := by
  let _ := quotientCommGroup (coreClassTwo ρ hf hd hm)
  let _ := coreRestrictionIrreducible ρ hf hd hm hn
  exact normal_subgroup_normalizes_operatorSystem (pCore 2 Γ) ρ hf (coreClassTwo ρ hf hd hm) g

/-- A faithful actual moment-two representation with noncentral two-core
recovers one common unary frame from actual block-core inclusion. Physical
permutations are required only as actual represented group elements. -/
theorem moment_two_core_common_unary_clifford_frame {k : ℕ}
    (ρ : Γ →* Matrix.unitaryGroup (Bits n) ℂ)
    (hf : Function.Injective ρ) (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (hn : ¬ pCore 2 Γ ≤ Subgroup.center Γ)
    (hperm : ∀ σ : Equiv.Perm (Fin n), ∃ g : Γ,
      Unitary.toUnits (ρ g) = physicalPermutationHom n σ)
    (Qb : {J : Finset (Fin n) // J.card = k} → Type*)
    [∀ J, CommGroup (Qb J)] [∀ J, Fintype (Qb J)] [∀ J, DecidableEq (Qb J)]
    (t : (J : {J : Finset (Fin n) // J.card = k}) → System (Qb J) (Bits J.val.card))
    (hinclusion : ∀ J q,
      project (placedUnit (supportPlacement J.val) ((t J).representative q)) ∈
        (pCore 2 Γ).map (project.comp (Unitary.toUnits.comp ρ)))
    (hkpos : 0 < k) (hk : k < n) :
    ∃ V : UnaryFrame,
      ((pCore 2 Γ).map (project.comp (Unitary.toUnits.comp ρ))).map
        (projectiveFrame V n) = projectivePauli (standardSystem n) ∧
      ∀ g : Γ, IsCliffordUnitary (inFrame V (ρ g).val) := by
  let _ := quotientCommGroup (coreClassTwo ρ hf hd hm)
  let s := momentTwoCoreSystem ρ hf hd hm hn
  have hs : projectivePauli s =
      (pCore 2 Γ).map (project.comp (Unitary.toUnits.comp ρ)) :=
    momentTwoCoreSystem_projective_image ρ hf hd hm hn
  have hi : ∀ J q,
      project (placedUnit (supportPlacement J.val) ((t J).representative q)) ∈
        projectivePauli s := by
    intro J q
    rw [hs]
    exact hinclusion J q
  have hp : ∀ σ : Equiv.Perm (Fin n), project (physicalPermutationHom n σ) ∈
      Subgroup.normalizer (projectivePauli s : Set _) := by
    intro σ
    obtain ⟨g, hg⟩ := hperm σ
    rw [← hg]
    exact momentTwoCoreSystem_normalized ρ hf hd hm hn g
  obtain ⟨V, he, hV⟩ := common_clifford_frame_of_block_inclusion s
    (momentTwoCoreSystem_binary ρ hf hd hm) Qb t hi hkpos hk hp
  refine ⟨V, ?_, fun g => hV (ρ g) (momentTwoCoreSystem_normalized ρ hf hd hm hn g)⟩
  change (projectivePauli s).map (projectiveFrame V n) = _ at he
  rwa [hs] at he

end MomentTwoCore

section Native
variable (G : GateLibrary) (n : ℕ)

/-- The actual native width group as a faithful unitary representation. -/
def nativeUnitaryRepresentation : widthGroup G n →* Matrix.unitaryGroup (Bits n) ℂ where
  toFun u := ⟨u.val.val, widthGroup_isUnitary u.property⟩
  map_one' := by apply Subtype.ext; rfl
  map_mul' _ _ := by apply Subtype.ext; rfl

theorem nativeUnitaryRepresentation_injective : Function.Injective (nativeUnitaryRepresentation G n) := by
  intro a b h
  apply Subtype.ext
  apply Units.ext
  exact congrArg Subtype.val h

/-- The literal projective image of the characteristic two-core of the
original native width group. -/
def nativeCorePauli : Subgroup (ProjectiveMatrixGroup (Bits n)) :=
  (pCore 2 (widthGroup G n)).map
    (project.comp (Unitary.toUnits.comp (nativeUnitaryRepresentation G n)))

/-- No physical permutation or native-placement normalization certificate
is required: both follow from actual width-group membership and normality
of the characteristic core. This part needs no moment hypothesis. -/
theorem native_core_permutations_and_gates :
    (∀ σ : Equiv.Perm (Fin n), project (physicalPermutationHom n σ) ∈
      Subgroup.normalizer (nativeCorePauli G n : Set _)) ∧
    (∀ a : GateApplication G n, project (nativeGateUnit a) ∈
      Subgroup.normalizer (nativeCorePauli G n : Set _)) := by
  constructor
  · intro σ
    exact image_normalized (pCore 2 (widthGroup G n))
      (project.comp (Unitary.toUnits.comp (nativeUnitaryRepresentation G n)))
      (⟨physicalPermutationHom n σ, physicalPermutation_mem_widthGroup G σ⟩ : widthGroup G n)
  · intro a
    exact image_normalized (pCore 2 (widthGroup G n))
      (project.comp (Unitary.toUnits.comp (nativeUnitaryRepresentation G n)))
      (⟨nativeGateUnit a, nativeGateUnit_mem_widthGroup a⟩ : widthGroup G n)

/-- For the original native width group, both the intrinsic Pauli system
and the physical-permutation normalization are internal constructions.
The remaining block inclusion is the actual two-block source assertion. -/
theorem native_core_common_unary_clifford_frame [Fintype (widthGroup G n)] {k : ℕ}
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (nativeUnitaryRepresentation G n g).val) = 2)
    (hn : ¬ pCore 2 (widthGroup G n) ≤ Subgroup.center (widthGroup G n))
    (Qb : {J : Finset (Fin n) // J.card = k} → Type*)
    [∀ J, CommGroup (Qb J)] [∀ J, Fintype (Qb J)] [∀ J, DecidableEq (Qb J)]
    (t : (J : {J : Finset (Fin n) // J.card = k}) → System (Qb J) (Bits J.val.card))
    (hinclusion : ∀ J q,
      project (placedUnit (supportPlacement J.val) ((t J).representative q)) ∈ nativeCorePauli G n)
    (hkpos : 0 < k) (hk : k < n) :
    ∃ V : UnaryFrame,
      (nativeCorePauli G n).map (projectiveFrame V n) = projectivePauli (standardSystem n) ∧
      (∀ u : widthGroup G n, IsCliffordUnitary (inFrame V u.val.val)) ∧
      ∀ a : GateApplication G n, IsCliffordUnitary (inFrame V (nativeGateUnit a).val) := by
  obtain ⟨V, he, hV⟩ := moment_two_core_common_unary_clifford_frame
    (nativeUnitaryRepresentation G n) (nativeUnitaryRepresentation_injective G n)
    hd hm hn (fun σ =>
      ⟨⟨physicalPermutationHom n σ, physicalPermutation_mem_widthGroup G σ⟩, rfl⟩)
    Qb t hinclusion hkpos hk
  refine ⟨V, he, hV, ?_⟩
  intro a
  exact hV ⟨nativeGateUnit a, nativeGateUnit_mem_widthGroup a⟩

end Native
end
end AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblySourceNormalizer
