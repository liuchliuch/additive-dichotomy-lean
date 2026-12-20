import AdditiveDichotomyRebuild.NativeSocleCFSGUniverse
import AdditiveDichotomyRebuild.NativeResidualCFSGCatalogueModel
import AdditiveDichotomyRebuild.NativeAxiomFiniteGroupInputs

/-! The actual projective almost-simple residual is realized inside the
automorphism group of an actual CFSG catalogue group. The source simple
socle is classified by Axiom Math's theorem, and its actual conjugation
action is transported through the resulting group equivalence. -/
namespace AdditiveDichotomyRebuild.NativeResidualCFSGAlmostSimple
open GateSemantics NativeCentralFittingResidualSocle
open NativeResidualAlmostSimple NativeSocleCFSGUniverse
open NativeResidualAlmostSimpleRestriction
open NativeResidualAlmostSimpleOuter
open CFSG.ComponentClassification.OuterAutomorphisms
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {Q : Type*} [Group Q]

/-- Use actual CFSG classification once on the internally constructed
simple socle and transport the already proved faithful action. -/
theorem cataloguedCoreData [Finite Q] (A : AlmostSimpleData Q) :
    Nonempty (CataloguedCoreData A) := by
  haveI : IsSimpleGroup A.simpleSubgroup := A.simple
  obtain ⟨c,⟨e⟩⟩ := NativeAxiomFiniteGroupInputs.finite_simple_classified A.simpleSubgroup
  exact ⟨modelOfEquiv A c e⟩

theorem catalogued_of_almostSimpleData [Finite Q] (A : AlmostSimpleData Q) :
    Nonempty (CataloguedAlmostSimpleData Q) := by
  obtain ⟨C⟩ := cataloguedCoreData A
  exact ⟨⟨A,C⟩⟩

variable {G : Type*} [Group G] [Fintype G]

/-- The actual original center quotient has a CFSG-labelled simple socle
and is realized between its inner and full automorphism groups. -/
def CataloguedProjectiveResidual : Prop :=
  SocleResidual (G := G) ∧
    Nonempty (CataloguedAlmostSimpleData (G ⧸ Subgroup.center G))

theorem catalogued_of_projectiveAlmostSimpleResidual
    (h : ProjectiveAlmostSimpleResidual (G := G)) :
    CataloguedProjectiveResidual (G := G) := by
  obtain ⟨hR,⟨A⟩⟩ := h
  exact ⟨hR,catalogued_of_almostSimpleData A⟩

/-- The actual irreducible full-preimage restriction and its central
quotient equivalence are retained alongside the same classified core. -/
structure CataloguedRestrictedData {n : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) where
  source : RestrictedAlmostSimpleData ρ
  model : CataloguedCoreData source.groupData

def CataloguedRestrictedResidual {n : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) : Prop :=
  SocleResidual (G := G) ∧ Nonempty (CataloguedRestrictedData ρ)

theorem catalogued_of_restricted_residual {n : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ)
    (h : SocleResidual (G := G) ∧ Nonempty (RestrictedAlmostSimpleData ρ)) :
    CataloguedRestrictedResidual ρ := by
  obtain ⟨hR,⟨A⟩⟩ := h
  obtain ⟨C⟩ := cataloguedCoreData A.groupData
  exact ⟨hR,⟨⟨A,C⟩⟩⟩

/-- Original faithful moment two reaches a genuine catalogue almost-simple
group or one common physical Clifford frame. No classification, embedding
or socle certificate is required from the caller. -/
theorem moment_two_catalogued_almost_simple_or_clifford {n : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    CataloguedProjectiveResidual (G := G) ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) :=
  (moment_two_projective_almost_simple_or_clifford ρ hf hd hm).imp
    catalogued_of_projectiveAlmostSimpleResidual id

/-- The original preserved-form moment-three source has the same actual
catalogue realization in total dimension at least five. -/
theorem moment_three_catalogued_almost_simple_or_clifford {n : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 5 ≤ Fintype.card (Bits n)) (B : QubitMatrix n) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    CataloguedProjectiveResidual (G := G) ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) :=
  (moment_three_projective_almost_simple_or_clifford ρ hf hd B hBn hB hm).imp
    catalogued_of_projectiveAlmostSimpleResidual id

/-- Strong source endpoint retaining the original representation's
irreducible restriction and its actual perfect central quotient. -/
theorem moment_two_catalogued_restriction_or_clifford {n : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    CataloguedRestrictedResidual ρ ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) :=
  (moment_two_restricted_almost_simple_or_clifford ρ hf hd hm).imp
    (catalogued_of_restricted_residual ρ) id

theorem moment_three_catalogued_restriction_or_clifford {n : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 5 ≤ Fintype.card (Bits n)) (B : QubitMatrix n) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    CataloguedRestrictedResidual ρ ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) :=
  (moment_three_restricted_almost_simple_or_clifford ρ hf hd B hBn hB hm).imp
    (catalogued_of_restricted_residual ρ) id

end
end AdditiveDichotomyRebuild.NativeResidualCFSGAlmostSimple
