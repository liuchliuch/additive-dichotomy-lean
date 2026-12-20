import AdditiveDichotomyRebuild.NativeResidualAlmostSimpleCentralizer
import AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesObstruction

/-! The genuine almost-simple projective residual. Its actual simple
socle is self-centralizing, and the original center quotient is realized
inside its automorphism group containing all inner automorphisms. -/
namespace AdditiveDichotomyRebuild.NativeResidualAlmostSimple
open Representation GateSemantics
open NativeCentralFittingResidualSocle NativeSocleSimpleFactorsBasic
open NativeResidualTensorFactorsCentral NativePrimitiveNormalRestrictionPreimage
open NativeResidualAlmostSimpleCentralizer
open NativeResidualMultiTensorCoordinatesObstruction
open NativeNormalPRestrictionIsotypic
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {Q : Type*} [Group Q]

/-- A self-centralizing minimal normal subgroup is the unique actual
minimal normal subgroup. -/
theorem minimalNormal_unique_of_centralizer_eq_bot
    (T : Subgroup Q) (hT : MinimalNormal T)
    (hc : Subgroup.centralizer (T : Set Q) = ⊥)
    (U : Subgroup Q) (hU : MinimalNormal U) : U = T := by
  by_contra hne
  have hle := minimalNormal_centralizes U T hU hT hne
  rw [hc] at hle
  exact hU.2.1 (le_bot_iff.mp hle)

/-- The actual socle is this unique minimal normal subgroup. -/
theorem socle_eq_of_centralizer_eq_bot
    (T : Subgroup Q) (hT : MinimalNormal T)
    (hc : Subgroup.centralizer (T : Set Q) = ⊥) : socle Q = T := by
  apply le_antisymm
  · apply sSup_le
    intro U hU
    rw [minimalNormal_unique_of_centralizer_eq_bot T hT hc U hU]
  · exact le_sSup hT

/-- Actual conjugation on the actual simple subgroup is faithful. -/
theorem conjugation_injective_of_centralizer_eq_bot (T : Subgroup Q) [T.Normal]
    (hc : Subgroup.centralizer (T : Set Q) = ⊥) :
    Function.Injective (MulAut.conjNormal (H := T)) := by
  apply (MonoidHom.ker_eq_bot_iff (MulAut.conjNormal (H := T))).mp
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  have hh : g ∈ Subgroup.centralizer (T : Set Q) := by
    intro t ht
    have he := congrArg (fun a : MulAut T => (a ⟨t,ht⟩).val) hg
    change g * t * g⁻¹ = t at he
    exact (mul_inv_eq_iff_eq_mul.mp he).symm
  rwa [hc,Subgroup.mem_bot] at hh

/-- The automorphism realization contains all actual inner automorphisms. -/
theorem inner_range_le_conjugation_range (T : Subgroup Q) [T.Normal] :
    (MulAut.conj : T →* MulAut T).range ≤ (MulAut.conjNormal (H := T)).range := by
  intro a ha
  obtain ⟨t,rfl⟩ := ha
  exact ⟨t.val,MulAut.conjNormal_val⟩

/-- Concrete almost-simple data for the original group: an actual simple
socle, faithful actual conjugation and the actual inner-automorphism
inclusion. This is constructed output data. -/
structure AlmostSimpleData (Q : Type*) [Group Q] where
  simpleSubgroup : Subgroup Q
  minimalNormal : MinimalNormal simpleSubgroup
  simple : IsSimpleGroup simpleSubgroup
  nonabelian : ¬ IsMulCommutative simpleSubgroup
  socle_eq : socle Q = simpleSubgroup
  centralizer_eq_bot : Subgroup.centralizer (simpleSubgroup : Set Q) = ⊥
  conjugation_injective : Function.Injective
    (@MulAut.conjNormal Q _ simpleSubgroup minimalNormal.1)
  contains_inner : (MulAut.conj : simpleSubgroup →* MulAut simpleSubgroup).range ≤
    (@MulAut.conjNormal Q _ simpleSubgroup minimalNormal.1).range

/-- The projective group is concretely isomorphic to its conjugation
image, which lies between the actual inner and full automorphism groups. -/
def AlmostSimpleData.realization (A : AlmostSimpleData Q) :
    Q ≃* (@MulAut.conjNormal Q _ A.simpleSubgroup A.minimalNormal.1).range :=
  MonoidHom.ofInjective A.conjugation_injective

variable {G V : Type*} [Group G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- An actual nonabelian simple projective normal subgroup with
irreducible full preimage yields the actual almost-simple realization. -/
def almostSimpleData_of_preimage_irreducible
    (ρ : Representation ℂ G V) (hf : Function.Injective ρ)
    (T : Subgroup (G ⧸ Subgroup.center G)) (hT : MinimalNormal T)
    (hs : IsSimpleGroup T) (hn : ¬ IsMulCommutative T)
    [IsIrreducible (ρ.comp (fullPreimage T).subtype)] :
    AlmostSimpleData (G ⧸ Subgroup.center G) := by
  have := hT.1
  have := hs
  have : Group.IsPerfect T := simple_perfect T hn
  have hc := projective_centralizer_eq_bot ρ hf T
  exact
    { simpleSubgroup := T
      minimalNormal := hT
      simple := hs
      nonabelian := hn
      socle_eq := socle_eq_of_centralizer_eq_bot T hT hc
      centralizer_eq_bot := hc
      conjugation_injective := conjugation_injective_of_centralizer_eq_bot T hc
      contains_inner := inner_range_le_conjugation_range T }

section Source
variable [Fintype G] {n : ℕ}

def ProjectiveAlmostSimpleResidual : Prop :=
  SocleResidual (G := G) ∧ Nonempty (AlmostSimpleData (G ⧸ Subgroup.center G))

private theorem original_representation_injective
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ) :
    Function.Injective (MultiplicityBellForms.representation ρ) := by
  intro x y he
  apply hf
  apply Subtype.ext
  exact Matrix.toLin'.injective he

private theorem ordinary_restriction_irreducible
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ)
    (T : Subgroup (G ⧸ Subgroup.center G))
    (hi : IsIrreducible (restriction ρ (fullPreimage T))) :
    IsIrreducible ((MultiplicityBellForms.representation ρ).comp
      (fullPreimage T).subtype) := by
  have he : (MultiplicityBellForms.representation ρ).comp (fullPreimage T).subtype =
      restriction ρ (fullPreimage T) := by ext p; rfl
  rw [he]
  exact hi

/-- Original fourth moment two yields the actual projective almost-simple
realization or the actual Clifford frame. -/
theorem moment_two_projective_almost_simple_or_clifford
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    ProjectiveAlmostSimpleResidual (G := G) ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  rcases moment_two_simple_residual_or_clifford ρ hf hd hm with hR | hC
  · obtain ⟨hR,T,hT,hs,hn⟩ := hR
    have := hT.1
    have := ordinary_restriction_irreducible ρ T
      (moment_two_preimage_restriction_irreducible ρ hf hd hm T hn)
    exact Or.inl ⟨hR,⟨almostSimpleData_of_preimage_irreducible
      (MultiplicityBellForms.representation ρ) (original_representation_injective ρ hf)
      T hT hs hn⟩⟩
  · exact Or.inr hC

/-- Original preserved-form fourth moment three yields the same actual
almost-simple realization in total dimension at least five. -/
theorem moment_three_projective_almost_simple_or_clifford
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 5 ≤ Fintype.card (Bits n)) (B : QubitMatrix n) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    ProjectiveAlmostSimpleResidual (G := G) ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  rcases moment_three_simple_residual_or_clifford ρ hf hd B hBn hB hm with hR | hC
  · obtain ⟨hR,T,hT,hs,hn⟩ := hR
    have := hT.1
    have := ordinary_restriction_irreducible ρ T
      (moment_three_preimage_restriction_irreducible ρ hf (by omega) B hBn hB hm T hn)
    exact Or.inl ⟨hR,⟨almostSimpleData_of_preimage_irreducible
      (MultiplicityBellForms.representation ρ) (original_representation_injective ρ hf)
      T hT hs hn⟩⟩
  · exact Or.inr hC
end Source
end
end AdditiveDichotomyRebuild.NativeResidualAlmostSimple
