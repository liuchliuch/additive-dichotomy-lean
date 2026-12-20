import AdditiveDichotomyRebuild.NativePhysicalV4DyadicMoments
import AdditiveDichotomyRebuild.NativeParitySubdirectCanonical
import AdditiveDichotomyRebuild.NativeParityActualRankThree

/-! Algebraic inputs for the two-block theorem from the actual Pauli
systems, rather than additional model representations. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace Representation

noncomputable section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false

local instance v4LabelPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section Label

variable {d : ℕ} {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ]
variable (s : System (Label d) ι) (u : Γ →* MatUnit ι)
variable (h : ∀ p, labelProjective s p ∈ sectorImage u)
variable (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))

/-- The raw Pauli subgroup in the literal projective quotient is exactly
the represented label subgroup of that same projective image. -/
theorem projectivePauli_subgroupOf_eq_pauliImage :
    (projectivePauli s).subgroupOf (sectorImage u) = pauliImage s u h := by
  ext g
  change g.val ∈ (projectivePauli s : Set _) ↔ g ∈ pauliImage s u h
  rw [projectivePauli_eq_range]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p,Subtype.ext hp⟩
  · rintro ⟨p,rfl⟩
    exact ⟨p,rfl⟩

include h hn in
theorem projectivePauli_subgroupOf_normal :
    ((projectivePauli s).subgroupOf (sectorImage u)).Normal := by
  rw [projectivePauli_subgroupOf_eq_pauliImage s u h]
  exact canonicalPauliNormal s u hn h

include h in
/-- The representation label group itself is an elementary abelian
2-group. Its original subgroup of the physical image inherits that
property from the injective represented Pauli map. -/
theorem projectivePauli_subgroupOf_isPGroup :
    IsPGroup 2 ((projectivePauli s).subgroupOf (sectorImage u)) := by
  rw [projectivePauli_subgroupOf_eq_pauliImage s u h]
  have hP : IsPGroup 2 (Label d) := by
    intro p
    exact ⟨1,by
      change p^2 = 1
      rw [pow_two]
      exact congrArg Multiplicative.ofAdd
        (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩
  exact hP.of_equiv (MonoidHom.ofInjective (sectorPauli_injective s u h))

include h in
theorem projectivePauli_subgroupOf_ne_bot (hd : 0 < d) :
    (projectivePauli s).subgroupOf (sectorImage u) ≠ ⊥ := by
  rw [projectivePauli_subgroupOf_eq_pauliImage s u h]
  exact pauliImage_ne_bot s u h hd

include h in
/-- The map from the original projective image to the actual action on
its binary Pauli labels is onto, with exactly the Pauli kernel. -/
theorem exists_actual_label_projection :
    ∃ f : sectorImage u →* canonicalLabelQuotient s u hn,
      Function.Surjective f ∧
      f.ker = (projectivePauli s).subgroupOf (sectorImage u) ∧
      ∀ g, f (sectorProjection u g) = canonicalLabelProjection s u hn g := by
  let := canonicalPauliNormal s u hn h
  obtain ⟨e,he⟩ := canonicalPauliQuotient s u hn h
  let f := e.toMonoidHom.comp (QuotientGroup.mk' (pauliImage s u h))
  refine ⟨f,e.surjective.comp (QuotientGroup.mk'_surjective _),?_,he⟩
  ext x
  rw [MonoidHom.mem_ker,projectivePauli_subgroupOf_eq_pauliImage s u h]
  change e (QuotientGroup.mk x) = 1 ↔ x ∈ pauliImage s u h
  rw [← e.map_one]
  exact e.injective.eq_iff.trans (QuotientGroup.eq_one_iff x)

theorem hyperbolicSpace_finrank (d : ℕ) :
    Module.finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
  rw [Module.finrank_prod]
  simp [BinarySpace,two_mul]

include h hn in
/-- The actual Pauli quotient admits the required faithful action in
dimension 2d, at the logical rank d of this sector. -/
theorem exists_faithful_actual_label_representation
    [((projectivePauli s).subgroupOf (sectorImage u)).Normal] :
    ∃ ρ : Representation (ZMod 2)
        (sectorImage u ⧸ ((projectivePauli s).subgroupOf (sectorImage u))) (HyperbolicSpace d),
      Function.Injective ρ ∧ Module.finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
  let := canonicalPauliNormal s u hn h
  obtain ⟨e,_⟩ := canonicalPauliQuotient s u hn h
  let E := (QuotientGroup.quotientMulEquivOfEq
    (projectivePauli_subgroupOf_eq_pauliImage s u h)).trans e
  let ρ := (labelRepresentation (canonicalLabelQuotient s u hn)).comp E.toMonoidHom
  refine ⟨ρ,?_,hyperbolicSpace_finrank d⟩
  intro x y he
  apply E.injective
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  exact DFunLike.congr_fun he v

end Label

section CoreLift

variable {B Q : Type*} [Group B] [Group Q]

/-- The normal core in the actual binary quotient has a literal normal
preimage. Its projection has exactly the original Pauli kernel. -/
theorem exists_normal_core_lift (f : B →* Q) (hf : Function.Surjective f)
    (P : Subgroup B) (hP : f.ker = P) (hp : IsPGroup 2 P) (hne : P ≠ ⊥)
    (S : Subgroup Q) [S.Normal] :
    ∃ (T : Subgroup B) (_ : T.Normal) (q : T →* S),
      Function.Surjective q ∧ q.ker = P.subgroupOf T ∧ IsPGroup 2 q.ker ∧ q.ker ≠ ⊥ := by
  let T := S.comap f
  let q := (f.comp T.subtype).codRestrict S (fun t => t.property)
  have hT : T.Normal := (inferInstance : S.Normal).comap f
  have hq : Function.Surjective q := by
    rintro ⟨s,hs⟩
    obtain ⟨t,ht⟩ := hf s
    exact ⟨⟨t,by change f t ∈ S; rwa [ht]⟩,Subtype.ext ht⟩
  have hker : q.ker = P.subgroupOf T := by
    ext t
    rw [MonoidHom.mem_ker]
    change (⟨f t.val,t.property⟩ : S) = 1 ↔ t.val ∈ P
    rw [← hP,MonoidHom.mem_ker]
    exact Subtype.ext_iff
  have hle : P ≤ T := by
    intro x hx
    change f x ∈ S
    have hx' : f x = 1 := MonoidHom.mem_ker.mp (hP.symm ▸ hx)
    rw [hx']
    exact S.one_mem
  let e := Subgroup.subgroupOfEquivOfLe hle
  refine ⟨T,hT,q,hq,hker,?_,?_⟩
  · rw [hker]
    exact hp.of_equiv e.symm
  · intro hz
    apply hne
    apply le_bot_iff.mp
    intro x hx
    have hpT : (⟨x,hle hx⟩ : T) ∈ P.subgroupOf T := hx
    have hm : (⟨x,hle hx⟩ : T) ∈ q.ker := hker.symm ▸ hpT
    have he := Subgroup.mem_bot.mp (show (⟨x,hle hx⟩ : T) ∈ ⊥ from hz ▸ hm)
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val he)

end CoreLift
end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
