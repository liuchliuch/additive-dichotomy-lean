import AdditiveDichotomyRebuild.NativePhysicalV4ActualCoreDescent
import AdditiveDichotomyRebuild.NativeParityQuadraticFromForm

/-! The symmetric source forms give the split quadratic models and both
nonzero level orbits on the actual binary Pauli quotients. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open CFSG.ClassicalGroups.Orthogonal CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open Representation

noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

section Label

variable {d : ℕ} {Γ ι : Type} [Group Γ] [Fintype Γ]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- On an actual degree (2^d) representation, a symmetric source form
gives the split form on the original Pauli labels. Fourth moment three
supplies both quadratic-level orbits and irreducibility. -/
theorem canonical_split_label_levels_of_symmetric_moment (hd : 2 ≤ d)
    (s : System (Label d) ι) (u : Γ →* MatUnit ι)
    (hP : ∀ p, labelProjective s p ∈ sectorImage u)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (F : SourceFormNormalization.SourceData Γ ι) (hF : F.representation = u)
    (hSym : FiniteMoment.IsSymmetricForm F.form) (hnd : FiniteMoment.IsNondegenerateForm F.form)
    (hCard : Fintype.card ι = 2^d)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hM : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3) :
    ∃ A : QuadraticForm (ZMod 2) (HyperbolicSpace d),
      IsStdSpace true A d ∧
      canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A ∧
      (∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y →
        ∃ q : canonicalLabelQuotient s u hn, q.val x = y) ∧
      IsIrreducible (labelRepresentation (canonicalLabelQuotient s u hn)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  obtain ⟨A,hA,hO,_⟩ := canonical_classical_quadratic s u hn hP F hF hnd hCard true
    (by simpa only [Bool.true_eq,ite_true,one_smul,FiniteMoment.IsSymmetricForm] using hSym)
  have htrans := canonical_rank_three_transitive_of_moment_three
    (by omega : 1 ≤ k) hA s u hn hO hU hM
  exact ⟨A,hA,hO,htrans,
    labelRepresentation_irreducible_of_rank_three (by omega : 1 ≤ k) hA htrans⟩

end Label

/-- The two literal orthogonal images of the doubled physical construction
give split label forms at ranks d and 2d, respectively. The widths are
(d+1) and (2(d+1)), with the original parity and joint coordinates. -/
theorem paired_v4_split_label_levels (G : GateLibrary)
    (hG : libraryCommutesWithGlobals G) {d : ℕ} (hd : 2 ≤ d)
    [Fintype (widthGroup G (d+1))] [Fintype (widthGroup G ((d+1)+(d+1)))]
    {a b : Bit} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (D : OrthonormalBasis ι ℂ (jointSector ((d+1)+(d+1)) a b))
    (t : System (Label d) (parityLabels (d+1) 0)) (s : System (Label (2*d)) ι) :
    let u := NativePauliEvenToUnary.parityWidthRepresentation G (d+1) 0
      (widthGroup_preserves_evenParity G hG (d+1))
    let v := jointWidthRepresentation G hG D.toBasis
    ∀ (_ht : ∀ p, labelProjective t p ∈ sectorImage u)
      (hnt : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective t).range : Set _))
      (_hs : ∀ p, labelProjective s p ∈ sectorImage v)
      (hns : ∀ g, project (v g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
      (F : SourceFormNormalization.SourceData (widthGroup G (d+1)) (parityLabels (d+1) 0))
      (E : SourceFormNormalization.SourceData (widthGroup G ((d+1)+(d+1))) ι),
      F.representation = u → E.representation = v →
      FiniteMoment.IsSymmetricForm F.form → FiniteMoment.IsNondegenerateForm F.form →
      FiniteMoment.IsSymmetricForm E.form → FiniteMoment.IsNondegenerateForm E.form →
      FiniteMoment.fourthMoment (fun g => (oddLogicalUnitary G hG (d+1) g).val) = 3 →
      FiniteMoment.fourthMoment (fun g => (jointSectorUnitary G hG D g).val) = 3 →
      (∃ A : QuadraticForm (ZMod 2) (HyperbolicSpace d),
        IsStdSpace true A d ∧
        canonicalLabelQuotient t u hnt ≤ TauCeti.QuadraticMap.orthogonalGroup A ∧
        (∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y →
          ∃ q : canonicalLabelQuotient t u hnt, q.val x = y) ∧
        IsIrreducible (labelRepresentation (canonicalLabelQuotient t u hnt))) ∧
      (∃ A : QuadraticForm (ZMod 2) (HyperbolicSpace (2*d)),
        IsStdSpace true A (2*d) ∧
        canonicalLabelQuotient s v hns ≤ TauCeti.QuadraticMap.orthogonalGroup A ∧
        (∀ x y : HyperbolicSpace (2*d), x ≠ 0 → y ≠ 0 → A x = A y →
          ∃ q : canonicalLabelQuotient s v hns, q.val x = y) ∧
        IsIrreducible (labelRepresentation (canonicalLabelQuotient s v hns))) := by
  dsimp only
  intro ht hnt hs hns F E hF hE hSymF hNdegF hSymE hNdegE hM hM'
  let u := NativePauliEvenToUnary.parityWidthRepresentation G (d+1) 0
    (widthGroup_preserves_evenParity G hG (d+1))
  let v := jointWidthRepresentation G hG D.toBasis
  have hu : NativeMultiplicityMoments.matrixUnits (oddLogicalUnitary G hG (d+1)) = u :=
    oddLogicalUnitary_matrixUnits G hG (d+1)
  have hv : NativeMultiplicityMoments.matrixUnits (jointSectorUnitary G hG D) = v :=
    jointSectorUnitary_matrixUnits G hG D
  have hcard : Fintype.card ι = 2^(2*d) := by
    rw [Fintype.card_congr (jointDoubledSectorEquivBits D)]
    simp [Bits,Bit]
  constructor
  · apply canonical_split_label_levels_of_symmetric_moment hd t u ht hnt F hF hSymF hNdegF
      (card_parityLabels d 0)
    · rw [← hu]
      exact fun g => (oddLogicalUnitary G hG (d+1) g).property
    · rw [← hu]
      exact hM
  · apply canonical_split_label_levels_of_symmetric_moment (by omega : 2 ≤ 2*d)
      s v hs hns E hE hSymE hNdegE hcard
    · rw [← hv]
      exact fun g => (jointSectorUnitary G hG D g).property
    · rw [← hv]
      exact hM'

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
