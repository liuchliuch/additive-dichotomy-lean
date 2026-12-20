import AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionLabels
import AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionHomogeneity

/-! Original finite moment hypotheses imply isotypy of every actual normal
restriction. The simple decomposition, class labels, their permutation,
and the one-type tensor evaluation are all constructed internally. -/
namespace AdditiveDichotomyRebuild.NativePrimitiveNormalRestriction
open Representation FiniteMultiplicityEvaluation NativeNormalPRestrictionIsotypic
open NativePrimitiveNormalRestrictionLabels NativePrimitiveNormalRestrictionHomogeneity
open scoped MonoidAlgebra
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- Every pair of actual irreducible constituents of an arbitrary normal
restriction is equivalent under the moment-two hypothesis. -/
theorem moment_two_constituents_equiv
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (P : Subgroup G) [P.Normal]
    (S T : Subrepresentation (restriction ρ P))
    (hS : IsIrreducible S.toRepresentation) (hT : IsIrreducible T.toRepresentation) :
    Nonempty (Representation.Equiv S.toRepresentation T.toRepresentation) := by
  classical
  have : NeZero (Nat.card P : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := P)).ne'⟩
  obtain ⟨d,A,hA,⟨E⟩⟩ := exists_simple_pi_equiv (restriction ρ P)
  let (i : Fin d) : IsIrreducible (A i).toRepresentation := hA i
  have hlabels := moment_two_type_labels P (fun i => (A i).toRepresentation) ρ hm E
  exact constituents_equiv_of_type_labels (restriction ρ P)
    (fun i => (A i).toRepresentation) E hlabels S T hS hT

/-- The preserved-form moment-three branch has the same arbitrary-normal
restriction conclusion. -/
theorem moment_three_constituents_equiv
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 3 ≤ Fintype.card ι)
    (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal]
    (S T : Subrepresentation (restriction ρ P))
    (hS : IsIrreducible S.toRepresentation) (hT : IsIrreducible T.toRepresentation) :
    Nonempty (Representation.Equiv S.toRepresentation T.toRepresentation) := by
  classical
  have : NeZero (Nat.card P : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := P)).ne'⟩
  obtain ⟨d,A,hA,⟨E⟩⟩ := exists_simple_pi_equiv (restriction ρ P)
  let (i : Fin d) : IsIrreducible (A i).toRepresentation := hA i
  have hlabels := moment_three_type_labels P (fun i => (A i).toRepresentation)
    ρ hd B hBn hB hm E
  exact constituents_equiv_of_type_labels (restriction ρ P)
    (fun i => (A i).toRepresentation) E hlabels S T hS hT

theorem moment_two_restriction_isotypic
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (P : Subgroup G) [P.Normal] : IsIsotypic ℂ[P] (restriction ρ P).asModule :=
  isIsotypic_of_constituents_equiv (restriction ρ P) (moment_two_constituents_equiv ρ hm P)

theorem moment_three_restriction_isotypic
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 3 ≤ Fintype.card ι)
    (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] : IsIsotypic ℂ[P] (restriction ρ P).asModule :=
  isIsotypic_of_constituents_equiv (restriction ρ P)
    (moment_three_constituents_equiv ρ hd B hBn hB hm P)

/-- The actual faithful simple constituent and canonical Hom evaluation
are selected internally for every actual normal subgroup. -/
theorem moment_two_exists_faithful_tensor
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (P : Subgroup G) [P.Normal] :
    ∃ S : Subrepresentation (restriction ρ P), IsIrreducible S.toRepresentation ∧
      Function.Injective S.toRepresentation ∧
      Nonempty (Representation.Equiv (S.toRepresentation.tprod (Representation.trivial ℂ P
        (IntertwiningMap S.toRepresentation (restriction ρ P)))) (restriction ρ P)) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : NeZero (Nat.card P : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := P)).ne'⟩
  exact exists_faithful_tensor_decomposition (restriction ρ P) (restriction_injective ρ hf P)
    (moment_two_constituents_equiv ρ hm P)

theorem moment_three_exists_faithful_tensor
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] :
    ∃ S : Subrepresentation (restriction ρ P), IsIrreducible S.toRepresentation ∧
      Function.Injective S.toRepresentation ∧
      Nonempty (Representation.Equiv (S.toRepresentation.tprod (Representation.trivial ℂ P
        (IntertwiningMap S.toRepresentation (restriction ρ P)))) (restriction ρ P)) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : NeZero (Nat.card P : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := P)).ne'⟩
  exact exists_faithful_tensor_decomposition (restriction ρ P) (restriction_injective ρ hf P)
    (moment_three_constituents_equiv ρ hd B hBn hB hm P)

end
end AdditiveDichotomyRebuild.NativePrimitiveNormalRestriction
