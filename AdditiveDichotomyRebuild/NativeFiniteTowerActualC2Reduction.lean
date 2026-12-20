import AdditiveDichotomyRebuild.NativeFiniteUnaryAlgebraicPhysicalAxes
import AdditiveDichotomyRebuild.NativeFrameSymmetryReflection
import AdditiveDichotomyRebuild.NativeDyadicSocleExclusions
import AdditiveDichotomyRebuild.NativeDyadicPauliFromRemainingSocles
import AdditiveDichotomyRebuild.NativeDyadicPhysicalWireAlternating
import AdditiveDichotomyRebuild.NativeParityCrossUnitarySeparation
import AdditiveDichotomyRebuild.NativeParityOneAxisStructure
import AdditiveDichotomyRebuild.NativeParityIntrinsicPauliCore
import AdditiveDichotomyRebuild.NativeParityPrimeCoreCatalogue
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSplitCatalogue
import AdditiveDichotomyRebuild.NativeParityPrimeRankThreeSchreier
import AdditiveDichotomyRebuild.NativeParityOrthogonalLiteralSeparation
import AdditiveDichotomyRebuild.NativeParityMixedLiteralSeparation
import AdditiveDichotomyRebuild.NativeParityLabelMomentTwo
import AdditiveDichotomyRebuild.NativeParityQuadraticFromForm
import Mathlib.Data.Nat.Prime.Infinite

namespace AdditiveDichotomyRebuild.NativeFiniteTowerActualC2Reduction

open GateSemantics ProjectiveTower TensorSquareReduction HomogeneousRayReflection
open UnarySymmetryGroups UnaryCharacterExactification NativeUnaryBootstrapAssembly
open NativeFrameTowerTransport NativeFrameSymmetryReflection NativeFiniteUnaryAlgebraicPhysicalAxes
open NativePauliEvenToUnary NativeParitySectorWireAction NativeParityTranspositionTrace
open NativeParitySubdirect NativeParityOrthogonalGraph NativeParitySymplecticRefinements
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear NativeBinaryGLCocycle
open NativeMultiplicityMoments MultiplicityBellForms FormConventionBridge
open NativeDihedralSocleExtraction NativeBellCharacterBridge NativePauliRankThreeCore
open NativeFiniteFourthMomentAlmostSimple NativeFiniteLocalMomentDegreesWithPairing
open SourceFormNormalization (Image image_fourthMoment image_preserves_inverse_tensor)
open CFSG.Blueprint CFSG.ClassicalGroups.Orthogonal
open CFSG.LocalAnalysis.ComponentInitial (SchreierFor)
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open SourceFormNormalization (SourceData)
open NativeClassTwoOperatorSystemRepresentatives (matrixUnitHom)
open CommonUnaryFrame
open OneSitePauliAlgebra (pauliZ)
open Filter QuadraticMap Representation

noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance {d : ℕ} : Fact (∀ p : Label d, p * p = 1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd
    (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

abbrev OneAxisCommutes (G : GateLibrary) : Prop :=
  ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g))

abbrev OneAxisSymmetries (G : GateLibrary) : Prop :=
  ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame)

/-- Remaining fourth-moment socle exclusions on the literal
parity actions. The same exclusions apply at the larger ambient width,
where the rank is composite. -/
structure OneAxisResidualSocleExclusions (G : GateLibrary) where
  cutoff : ℕ
  ordinary : ∀ {d : ℕ} (hd : cutoff ≤ d) (he : Even (d+1))
    [Fintype (widthGroup G (d+1))] (e : Bit)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1))),
    FiniteMoment.fourthMoment (fun g => (paritySectorUnitary G (d+1) e hP g).val) = 2 →
    ∀ B : AlmostSimpleMomentImage (paritySectorUnitary G (d+1) e hP).range.subtype,
      DyadicSocleExclusions B.projectiveGroup.simpleSubgroup → False
  bell : ∀ {d : ℕ} (hd : cutoff ≤ d) (he : Even (d+1))
    [Fintype (widthGroup G (d+1))] (e : Bit)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1))),
    FiniteMoment.fourthMoment (fun g => (paritySectorUnitary G (d+1) e hP g).val) = 3 →
    ∀ s : SourceData (widthGroup G (d+1)) (parityLabels (d+1) e),
      s.representation = parityWidthRepresentation G (d+1) e hP →
      FiniteMoment.IsNondegenerateForm s.form →
      (FiniteMoment.IsSymmetricForm s.form ∨ FiniteMoment.IsSkewSymmetricForm s.form) →
      sectorImage (parityWidthRepresentation G (d+1) e hP) =
        sectorImage (matrixUnitHom (normalizedFormUnitary s)) →
      ∀ B : AlmostSimpleMomentImage (normalizedFormUnitary s),
        DyadicSocleExclusions B.projectiveGroup.simpleSubgroup → False

/-- The original two parity images use the same large dyadic degree
exclusion as the full-width and two-axis images. -/
def OneAxisResidualSocleExclusions.ofDyadicRemaining {C : ℕ}
    (remaining : DyadicRemainingSoclesExcluded C) (G : GateLibrary) :
    OneAxisResidualSocleExclusions G where
  cutoff := dyadicSocleCutoff C
  ordinary {d} hd _ _ e hP hm B _ := by
    letI : Nonempty (parityLabels (d+1) e) :=
      Fintype.card_pos_iff.mp (by rw [card_parityLabels]; positivity)
    exact no_dyadic_ordinary_almostSimple_of_remaining remaining hd
      (paritySectorUnitary G (d+1) e hP) (card_parityLabels d e)
      (paritySectorUnitary_bigWireAlternating G
        ((wireAlternatingCutoff_le_of_dyadicSocleCutoff hd).trans (Nat.le_succ _))
        (by unfold dyadicSocleCutoff at hd; omega) e hP) hm ⟨B⟩
  bell {d} hd _ _ e hP hm s hs hnd _ _ B _ := by
    letI : Nonempty (parityLabels (d+1) e) :=
      Fintype.card_pos_iff.mp (by rw [card_parityLabels]; positivity)
    have hU : matrixUnits (paritySectorUnitary G (d+1) e hP) =
        parityWidthRepresentation G (d+1) e hP :=
      MonoidHom.ext (paritySectorUnitary_toUnits G hP)
    exact no_dyadic_form_almostSimple_of_remaining remaining hd
      (paritySectorUnitary G (d+1) e hP) (card_parityLabels d e)
      (paritySectorUnitary_bigWireAlternating G
        ((wireAlternatingCutoff_le_of_dyadicSocleCutoff hd).trans (Nat.le_succ _))
        (by unfold dyadicSocleCutoff at hd; omega) e hP)
      hm s (hs.trans hU.symm) hnd ⟨B⟩

/-- The rank-three core required for the nonsplit local Bell sector,
in addition to the fourth-moment exclusions. -/
structure OneAxisResidualClassification (G : GateLibrary)
    extends OneAxisResidualSocleExclusions G where
  nonsplit : ∀ {k : ℕ} (hp : (k+1).Prime) (hd : cutoff ≤ k+1)
    (hodd : 994 < k+1) (hlarge : max sporadicProjectiveOrderBound titsProjectiveOrderBound < k+1)
    [Fintype (widthGroup G (k+2))] (e : Bit)
    (hP : ∀ g : widthGroup G (k+2), PreservesPhysicalParity (g.val.val : QubitMatrix (k+2)))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace false A (k+1))
    (s : System (Label (k+1)) (parityLabels (k+2) e))
    (hn : ∀ g, project (parityWidthRepresentation G (k+2) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _)),
    canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn ≤
      TauCeti.QuadraticMap.orthogonalGroup A →
    FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue
      (parityWidthRepresentation G (k+2) e hP)) = 3 →
    HasSimpleCore (canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn)

private theorem sector_unitary_to_literal (G : GateLibrary) {n : ℕ} {e : Bit}
    (hP : ∀ g : widthGroup G n, PreservesPhysicalParity (g.val.val : QubitMatrix n)) :
    matrixUnits (paritySectorUnitary G n e hP) = parityWidthRepresentation G n e hP := by
  exact MonoidHom.ext fun g => Units.ext rfl

private theorem sector_literal_isUnitary (G : GateLibrary) {n : ℕ} {e : Bit}
    (hP : ∀ g : widthGroup G n, PreservesPhysicalParity (g.val.val : QubitMatrix n))
    (g : widthGroup G n) :
    FiniteFormExtension.IsUnitaryMatrix (parityWidthRepresentation G n e hP g).val := by
  change FiniteFormExtension.IsUnitaryMatrix (paritySectorUnitary G n e hP g).val
  exact ⟨Matrix.mem_unitaryGroup_iff'.mp (paritySectorUnitary G n e hP g).property,
    Matrix.mem_unitaryGroup_iff.mp (paritySectorUnitary G n e hP g).property⟩

private theorem sector_card_at_least_three {d : ℕ} (hd : 2 ≤ d) (e : Bit) :
    3 ≤ Fintype.card (parityLabels (d+1) e) := by
  rw [card_parityLabels]
  exact (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hd)

private theorem literal_pauli_of_remaining_socles (G : GateLibrary)
    (C : OneAxisResidualClassification G)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅) (hG : OneAxisCommutes G) (hAxis : OneAxisSymmetries G) :
    ∀ᶠ d in atTop, Even (d+1) → ∀ [Fintype (widthGroup G (d+1))] (e : Bit),
      HasLiteralPauliSystem d (parityWidthRepresentation G (d+1) e
        (widthGroup_preservesPhysicalParity_of_totalZ G hG (d+1))) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (eventually_one_axis_sector_moments_by_nativeBell G hf hp hm hexact hno hG hAxis)
  let cutoff := max M (max C.cutoff (max 78
    (max (4 * sporadicProjectiveOrderBound) (4 * titsProjectiveOrderBound))))
  filter_upwards [eventually_one_axis_actual_paulis_or_remaining_socle G hf hp hm hexact hno hG hAxis,
    eventually_ge_atTop cutoff] with d hCases hd he _ e
  let hP := widthGroup_preservesPhysicalParity_of_totalZ G hG (d+1)
  have ⟨hMc,hC,h78,hsp,hti⟩ :
      M ≤ d ∧ C.cutoff ≤ d ∧ 78 ≤ d ∧ 4 * sporadicProjectiveOrderBound ≤ d ∧
        4 * titsProjectiveOrderBound ≤ d := by
    simpa only [cutoff,max_le_iff] using hd
  have hMoment := hM (d+1) (by omega) he e hP (sector_card_at_least_three (by omega) e)
  let σ := paritySectorUnitary G (d+1) e hP
  have hcard := card_parityLabels d e
  have hsp' : 4 * sporadicProjectiveOrderBound < Fintype.card (parityLabels (d+1) e) := by
    rw [hcard]
    exact hsp.trans_lt Nat.lt_two_pow_self
  have hti' : 4 * titsProjectiveOrderBound < Fintype.card (parityLabels (d+1) e) := by
    rw [hcard]
    exact hti.trans_lt Nat.lt_two_pow_self
  rcases em (Nonempty (NativeBellForm G)) with hB | hB
  · rcases (hCases he e).2 hB with hPauli | ⟨s,hs,hnd,ht,hproj,B,_⟩
    · exact hPauli
    · let ρ := normalizedFormUnitary s
      have hs' : s.representation = matrixUnits σ := hs.trans (sector_unitary_to_literal G hP).symm
      have hM₀ := image_fourthMoment s
      rw [hs'] at hM₀
      have hm₃ : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 :=
        hM₀.trans (hMoment.2 hB).1
      have hU : IsUnit s.form := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hnd)
      let U := hU.unit
      let T : MatUnit (parityLabels (d+1) e) := U⁻¹
      have hT : ∀ g : Image s, (ρ g).val * (T : Mat (parityLabels (d+1) e)) *
          (ρ g).val.transpose = T := image_preserves_inverse_tensor s U hU.unit_spec
      have hEx := dyadic_socle_exclusions ρ (normalizedFormUnitary_injective s)
        h78 hcard hsp' hti' (Or.inr ⟨T,T.ne_zero,hT,hm₃⟩) B.projectiveGroup
      exact (C.bell hC he e hP (hMoment.2 hB).1 s hs hnd ht hproj B hEx).elim
  · rcases (hCases he e).1 hB with hPauli | ⟨B,_⟩
    · exact hPauli
    · let L := σ.range
      letI : Fintype L := Fintype.ofSurjective σ.rangeRestrict σ.rangeRestrict_surjective
      let ρ := L.subtype
      have hm₂ : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
        (paritySectorUnitary_range_fourthMoment (e := e) G hP).trans (hMoment.1 hB)
      have hEx := dyadic_socle_exclusions ρ Subtype.val_injective
        h78 hcard hsp' hti' (Or.inl hm₂) B.projectiveGroup
      exact (C.ordinary hC he e hP (hMoment.1 hB) B hEx).elim

private theorem canonical_irreducible_of_unitary_form_moment_three
    {Γ ι : Type} [Group Γ] [Fintype Γ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {k : ℕ} (hk : 1 ≤ k)
    (s : System (Label (k+1)) ι) (ρ : Γ →* Matrix.unitaryGroup ι ℂ) (u : Γ →* MatUnit ι)
    (hu : matrixUnits ρ = u)
    (hs : ∀ p, labelProjective s p ∈ sectorImage u)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hF : NormalizedFiniteFormImage ρ)
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    IsIrreducible (labelRepresentation (canonicalLabelQuotient s u hn)) := by
  subst u
  exact canonicalLabel_irr_of_form_moment_three hk s ρ hn hs hF hM

private theorem sector_canonical_irreducible (G : GateLibrary) {d : ℕ} (hd : 2 ≤ d)
    {e : Bit} [Fintype (widthGroup G (d+1))]
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (s : System (Label d) (parityLabels (d+1) e))
    (hs : ∀ p, labelProjective s p ∈ sectorImage (parityWidthRepresentation G (d+1) e hP))
    (hn : ∀ g, project (parityWidthRepresentation G (d+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hM : (FiniteMoment.fourthMoment (fun g => (paritySectorUnitary G (d+1) e hP g).val) = 2) ∨
      (FiniteMoment.fourthMoment (fun g => (paritySectorUnitary G (d+1) e hP g).val) = 3 ∧
        NormalizedFiniteFormImage (paritySectorUnitary G (d+1) e hP))) :
    IsIrreducible (labelRepresentation
      (canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn)) := by
  let ρ := paritySectorUnitary G (d+1) e hP
  have hu := sector_unitary_to_literal (e := e) G hP
  rcases hM with h2 | ⟨h3,hF⟩
  · apply canonicalLabel_irr_of_moment_two (by omega : 0 < d) s _ hn (sector_literal_isUnitary G hP)
    rw [← hu]
    exact h2
  · obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨d-1, by omega⟩
    exact canonical_irreducible_of_unitary_form_moment_three
      (Γ := widthGroup G (k+1+1)) (ι := parityLabels (k+1+1) e) (k := k)
      (by omega) s ρ (parityWidthRepresentation G (k+1+1) e hP) hu hs hn hF h3

private theorem canonical_quadratic_of_literal_bell_tensor (G : GateLibrary) {d : ℕ} {e : Bit}
    [Fintype (widthGroup G (d+1))]
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (s : System (Label d) (parityLabels (d+1) e))
    (hs : ∀ p, labelProjective s p ∈ sectorImage (parityWidthRepresentation G (d+1) e hP))
    (hn : ∀ g, project (parityWidthRepresentation G (d+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (ξ : widthGroup G (d+1) →* ℂˣ) (T : MatUnit (parityLabels (d+1) e))
    (hT : T.val ∈ tensorSpace (paritySectorUnitary G (d+1) e hP) ξ)
    (ε : Bool) (ht : T.val.transpose = if ε then T.val else -T.val) :
    ∃ A : QuadraticForm (ZMod 2) (HyperbolicSpace d),
      IsStdSpace ε A d ∧
      canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn ≤
        TauCeti.QuadraticMap.orthogonalGroup A ∧
      ∀ p q : Label d, binaryValue s p q = polar A p.toAdd q.toAdd := by
  let F := tensorSourceData (paritySectorUnitary G (d+1) e hP) T ξ hT
  have hF : F.representation = parityWidthRepresentation G (d+1) e hP :=
    sector_unitary_to_literal G hP
  have hnd : FiniteMoment.IsNondegenerateForm F.form := by
    change Matrix.det ((T⁻¹ : MatUnit (parityLabels (d+1) e)).val) ≠ 0
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (T⁻¹).isUnit).ne_zero
  refine canonical_classical_quadratic s _ hn hs F hF hnd (card_parityLabels d e) ε ?_
  cases ε
  · change ((T⁻¹ : MatUnit (parityLabels (d+1) e)).val).transpose =
      (-1 : ℂ) • (T⁻¹ : MatUnit (parityLabels (d+1) e)).val
    rw [neg_one_smul]
    exact skewSymmetric_inverse T ht
  · change ((T⁻¹ : MatUnit (parityLabels (d+1) e)).val).transpose =
      (1 : ℂ) • (T⁻¹ : MatUnit (parityLabels (d+1) e)).val
    rw [one_smul]
    exact symmetric_inverse T ht

private theorem prime_bell_sectors_independent
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (G : GateLibrary) (C : OneAxisResidualClassification G)
    {k : ℕ} (hp : (k+1).Prime) (hd : C.cutoff ≤ k+1) (hodd : 994 < k+1)
    (hlarge : max sporadicProjectiveOrderBound titsProjectiveOrderBound < k+1)
    [Fintype (widthGroup G (k+2))]
    (hP : ∀ g : widthGroup G (k+2), PreservesPhysicalParity (g.val.val : QubitMatrix (k+2)))
    (s : System (Label (k+1)) (parityLabels (k+2) 0))
    (t : System (Label (k+1)) (parityLabels (k+2) 1)) :
    let u := parityWidthRepresentation G (k+2) 0 hP
    let v := parityWidthRepresentation G (k+2) 1 hP
    ∀ (hs : ∀ p, labelProjective s p ∈ sectorImage u)
      (ht : ∀ p, labelProjective t p ∈ sectorImage v)
      (hn₀ : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
      (hn₁ : ∀ g, project (v g) ∈ Subgroup.normalizer ((labelProjective t).range : Set _)),
      FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3 →
      FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue v) = 3 →
      (∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (a : ι ≃ parityLabels (k+2) 0) (b : ι ≃ parityLabels (k+2) 1),
        IsIrreducible (offDiagonal (reindexSectorAction u a.symm) (reindexSectorAction v b.symm))) →
      (∀ (ξ : widthGroup G (k+2) →* ℂˣ) (T : (e : Bit) → MatUnit (parityLabels (k+2) e)),
        (∀ e, (T e).val ∈ tensorSpace (paritySectorUnitary G (k+2) e hP) ξ) →
        (((T 0).val.transpose = (T 0).val ∧ (T 1).val.transpose = (T 1).val) ∨
          ((T 0).val.transpose = (T 0).val ∧ (T 1).val.transpose = -(T 1).val) ∨
          ((T 0).val.transpose = -(T 0).val ∧ (T 1).val.transpose = (T 1).val)) →
        Subgroup.prod (pauliImage s u hs) (pauliImage t v ht) ≤ jointProjectiveImage u v) := by
  dsimp only
  intro hs ht hn₀ hn₁ hm₀ hm₁ hOff ξ T hT hTypes
  let u := parityWidthRepresentation G (k+2) 0 hP
  let v := parityWidthRepresentation G (k+2) 1 hP
  have hU := sector_literal_isUnitary (e := 0) G hP
  have hV := sector_literal_isUnitary (e := 1) G hP
  rcases hTypes with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · obtain ⟨A,hA,hO₀,hp₀⟩ := canonical_quadratic_of_literal_bell_tensor G hP s hs hn₀ ξ _ (hT 0) true h₀
    obtain ⟨B,hB,hO₁,hp₁⟩ := canonical_quadratic_of_literal_bell_tensor G hP t ht hn₁ ξ _ (hT 1) true h₁
    have hE₀ := canonical_physical_rank_three_split_omega_of_group_catalogue
      classify G hp hodd hlarge hP A hA s hn₀ hO₀ hm₀
    have hE₁ := canonical_physical_rank_three_split_omega_of_group_catalogue
      classify G hp hodd hlarge hP B hB t hn₁ hO₁ hm₁
    let a := parityLabelsEquivBits (k+1) 0
    let b := parityLabelsEquivBits (k+1) 1
    exact literal_orthogonal_independent_paulis (by omega) s t u v hs ht hn₀ hn₁ hA hB
      hO₀ hO₁ hE₀ hE₁ hp₀ hp₁ a b (hOff (Bits (k+1)) a.symm b.symm)
  · obtain ⟨A,hA,hO₀,_⟩ := canonical_quadratic_of_literal_bell_tensor G hP s hs hn₀ ξ _ (hT 0) true h₀
    obtain ⟨B,hB,hO₁,_⟩ := canonical_quadratic_of_literal_bell_tensor G hP t ht hn₁ ξ _ (hT 1) false h₁
    have hE₀ := canonical_physical_rank_three_split_omega_of_group_catalogue
      classify G hp hodd hlarge hP A hA s hn₀ hO₀ hm₀
    exact literal_mixed_independent_paulis (by omega) s t u v hs ht hn₀ hn₁ hA hB hO₀ hO₁
      (canonical_rank_three_transitive_of_moment_three (by omega) hA s u hn₀ hO₀ hU hm₀)
      (canonical_rank_three_transitive_of_moment_three (by omega) hB t v hn₁ hO₁ hV hm₁)
      (rank_three_hasSimpleCore_of_elementary (by omega) hA hE₀ hO₀)
      (C.nonsplit hp hd hodd hlarge 1 hP B hB t hn₁ hO₁ hm₁)
  · obtain ⟨A,hA,hO₀,_⟩ := canonical_quadratic_of_literal_bell_tensor G hP s hs hn₀ ξ _ (hT 0) false h₀
    obtain ⟨B,hB,hO₁,_⟩ := canonical_quadratic_of_literal_bell_tensor G hP t ht hn₁ ξ _ (hT 1) true h₁
    have hE₁ := canonical_physical_rank_three_split_omega_of_group_catalogue
      classify G hp hodd hlarge hP B hB t hn₁ hO₁ hm₁
    have hRev := literal_mixed_independent_paulis (by omega) t s v u ht hs hn₁ hn₀ hB hA hO₁ hO₀
      (canonical_rank_three_transitive_of_moment_three (by omega) hB t v hn₁ hO₁ hV hm₁)
      (canonical_rank_three_transitive_of_moment_three (by omega) hA s u hn₀ hO₀ hU hm₀)
      (rank_three_hasSimpleCore_of_elementary (by omega) hB hE₁ hO₁)
      (C.nonsplit hp hd hodd hlarge 0 hP A hA s hn₀ hO₀ hm₀)
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    obtain ⟨g,hg⟩ := hRev (show (b,a) ∈ Subgroup.prod (pauliImage t v ht) (pauliImage s u hs) from ⟨hb,ha⟩)
    exact ⟨g,Prod.ext (congrArg Prod.snd hg) (congrArg Prod.fst hg)⟩

/-- Choose a prime local rank at which both original parity actions
contain their literal Pauli systems. The combined width uses its own
ambient sector and does not impose primality there. -/
theorem one_axis_structure_of_residual_classification
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (G : GateLibrary) (C : OneAxisResidualClassification G)
    (hf : AllWidthsProjectivelyFinite G) (hOrd : ∀ n, Finite (widthGroup G n))
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (hno : homogeneousRaySet G = ∅)
    (hG : OneAxisCommutes G) (hAxis : OneAxisSymmetries G) :
    SatisfiesCliffordCondition G := by
  obtain ⟨P,hPauli⟩ := eventually_atTop.mp
    (literal_pauli_of_remaining_socles G C hf hp hm hexact hno hG hAxis)
  obtain ⟨M,hMoment⟩ := eventually_atTop.mp
    (eventually_one_axis_sector_moments_by_nativeBell G hf hp hm hexact hno hG hAxis)
  obtain ⟨D,hOff⟩ := eventually_atTop.mp
    (eventually_original_one_axis_offDiagonal_irreducible G hf hp hm hexact hno hG hAxis)
  obtain ⟨U,hUnitary⟩ := eventually_atTop.mp
    (eventually_original_one_axis_unitary_independent_paulis G hf hp hm hexact hno hG hAxis)
  obtain ⟨B,hBell⟩ := eventually_atTop.mp
    (eventually_one_axis_sector_bell_tensor_types G hf hm hexact hno hG hAxis)
  let cutoff := P + M + D + U + B + C.cutoff + G.maxArity +
    max sporadicProjectiveOrderBound titsProjectiveOrderBound + 996
  obtain ⟨d,hd,hprime⟩ := Nat.exists_infinite_primes cutoff
  have hcutoff : P + M + D + U + B + C.cutoff + G.maxArity +
      max sporadicProjectiveOrderBound titsProjectiveOrderBound + 996 ≤ d := hd
  have hd0 : 0 < d := by omega
  obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨d-1,by omega⟩
  let n := k+2
  have hne : k+1 ≠ 2 := by omega
  have hEven : Even n := by
    obtain ⟨j,hj⟩ := hprime.odd_of_ne_two hne
    exact ⟨j+1,by dsimp [n]; omega⟩
  have hEven₂ : Even (n+n) := ⟨n,rfl⟩
  letI : Finite (projectiveWidthGroup G n) := hf n
  letI : Finite (widthGroup G n) := hOrd n
  letI : Fintype (widthGroup G n) := Fintype.ofFinite _
  letI : Finite (widthGroup G (n+n)) := hOrd (n+n)
  letI : Fintype (widthGroup G (n+n)) := Fintype.ofFinite _
  let hP := widthGroup_preservesPhysicalParity_of_totalZ G hG n
  let hP₂ := widthGroup_preservesPhysicalParity_of_totalZ G hG (n+n)
  let u := parityWidthRepresentation G n 0 hP
  let v := parityWidthRepresentation G n 1 hP
  let w := parityWidthRepresentation G (n+n) 0 hP₂
  obtain ⟨s,hs,hn₀,hpair₀⟩ := hPauli (k+1) (by omega) hEven 0
  obtain ⟨t,ht,hn₁,hpair₁⟩ := hPauli (k+1) (by omega) hEven 1
  obtain ⟨r,hr,hn₂,_⟩ := hPauli (n+(k+1)) (by dsimp [n]; omega) hEven₂ 0
  have hM₀ := hMoment n (by dsimp [n]; omega) hEven 0 hP (sector_card_at_least_three (by omega) 0)
  have hM₁ := hMoment n (by dsimp [n]; omega) hEven 1 hP (sector_card_at_least_three (by omega) 1)
  have hM₂ := hMoment (n+n) (by dsimp [n]; omega) hEven₂ 0 hP₂
    (sector_card_at_least_three (d := n+(k+1)) (by dsimp [n]; omega) 0)
  have hD (b : Bit)
      {a : ℕ} (ha : 2 ≤ a) [Fintype (widthGroup G (a+1))]
      (hQ : ∀ g : widthGroup G (a+1), PreservesPhysicalParity (g.val.val : QubitMatrix (a+1)))
      (x : System (Label a) (parityLabels (a+1) b))
      (hx : ∀ p, labelProjective x p ∈ sectorImage (parityWidthRepresentation G (a+1) b hQ))
      (hnx : ∀ g, project (parityWidthRepresentation G (a+1) b hQ g) ∈
        Subgroup.normalizer ((labelProjective x).range : Set _))
      (h : (¬ Nonempty (NativeBellForm G) →
        FiniteMoment.fourthMoment (fun g => (paritySectorUnitary G (a+1) b hQ g).val) = 2) ∧
        (Nonempty (NativeBellForm G) →
        FiniteMoment.fourthMoment (fun g => (paritySectorUnitary G (a+1) b hQ g).val) = 3 ∧
          NormalizedFiniteFormImage (paritySectorUnitary G (a+1) b hQ))) :
      IsIrreducible (labelRepresentation
        (canonicalLabelQuotient x (parityWidthRepresentation G (a+1) b hQ) hnx)) := by
    apply sector_canonical_irreducible G ha hQ x hx hnx
    exact (em (Nonempty (NativeBellForm G))).elim (fun hb => Or.inr (h.2 hb)) (fun hb => Or.inl (h.1 hb))
  have hi₀ := hD 0 (by omega) hP s hs hn₀ hM₀
  have hi₁ := hD 1 (by omega) hP t ht hn₁ hM₁
  have hi₂ := hD 0 (by dsimp [n]; omega) hP₂ r hr hn₂ hM₂
  have hr' : representedPauli r ≤ sectorImage w := by
    rintro _ ⟨p,rfl⟩
    exact hr p
  have hc := representedPauli_characteristic_of_canonical r w hr hn₂ hi₂
  have hind : Subgroup.prod (pauliImage s u hs) (pauliImage t v ht) ≤ jointProjectiveImage u v := by
    have hBnd : max sporadicProjectiveOrderBound titsProjectiveOrderBound < k+1 := by omega
    have hRank : 994 < k+1 := by omega
    rcases em (Nonempty (NativeBellForm G)) with hBellG | hBellG
    · obtain ⟨ξ,T,hT,hTypes⟩ := hBell n (by dsimp [n]; omega) hEven (by dsimp [n]; omega) hBellG.some
      have hm₀ : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3 := by
        rw [show u = matrixUnits (paritySectorUnitary G n 0 hP) from
          (sector_unitary_to_literal G hP).symm]
        exact (hM₀.2 hBellG).1
      have hm₁ : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue v) = 3 := by
        rw [show v = matrixUnits (paritySectorUnitary G n 1 hP) from
          (sector_unitary_to_literal G hP).symm]
        exact (hM₁.2 hBellG).1
      exact prime_bell_sectors_independent classify G C hprime (by omega) hRank hBnd hP s t
        hs ht hn₀ hn₁ hm₀ hm₁
        (fun ι _ _ _ a b => hOff n (by dsimp [n]; omega) hEven ι a b
          (reindexSectorAction u a.symm) (reindexSectorAction v b.symm) (fun _ => rfl) (fun _ => rfl))
        ξ T hT hTypes
    · have hsp : sporadicProjectiveOrderBound < k+1 := (max_lt_iff.mp hBnd).1
      have hti : titsProjectiveOrderBound < k+1 := (max_lt_iff.mp hBnd).2
      have hFull₀ := canonical_labelQuotient_eq_symplectic_of_simple_group_catalogue classify G
        hprime hRank hsp hti hP s hn₀ (fun x y => hpair₀ (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)) (hM₀.1 hBellG)
      have hFull₁ := canonical_labelQuotient_eq_symplectic_of_simple_group_catalogue classify G
        hprime hRank hsp hti hP t hn₁ (fun x y => hpair₁ (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)) (hM₁.1 hBellG)
      exact hUnitary k (by omega) hEven s t hs ht hn₀ hn₁ hFull₀ hFull₁
  have hArity (a : Fin G.size) : G.arity a ≤ G.maxArity := by
    unfold GateLibrary.maxArity
    exact Finset.le_sup (Finset.mem_univ a)
  have hNativeWidth (a : NativeZIndex G) : nativeZWidth G a ≤ G.maxArity+1 := by
    cases a with
    | none => simp [nativeZWidth]
    | some a =>
      obtain ⟨g,j⟩ := a
      exact (hArity g).trans (Nat.le_succ _)
  have hStructure := one_axis_structure_of_sector_paulis G (by omega : 0 < k+1) hG
    s t r hs ht hn₀ hn₁ hr' hc hi₀ hi₁ hi₂ hind
    (fun a => by have := hArity a; omega)
    (fun a b => by have := hNativeWidth a; have := hNativeWidth b; omega)
  exact hStructure.resolve_left hm

private theorem one_axis_commutes_of_physicalZ (G : GateLibrary)
    (hZ : projectivize (ofFrame physicalZFrame) ∈ K G) : OneAxisCommutes G := by
  intro g
  have he := (frame_mem_K_iff G physicalZFrame).mp hZ g
  change G.matrix g * tensorPower pauliZ (G.arity g) * (G.matrix g).conjTranspose =
    (1 : ℂ) • tensorPower pauliZ (G.arity g) at he
  rw [one_smul] at he
  have he' := congrArg (fun T : QubitMatrix (G.arity g) => T * G.matrix g) he
  change (_ * (G.matrix g).conjTranspose) * G.matrix g = _ at he'
  rw [mul_assoc,(G.unitary g).1,mul_one] at he'
  exact he'

/-- The residual cyclic case uses the actual algebraic unary frame, then
reflects the Clifford predicate from that frame to the original library. -/
theorem clifford_of_actual_residual_c2
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (remaining : ∀ (J : GateLibrary), AllWidthsProjectivelyFinite J →
      (¬ SatisfiesProductCondition J) → (¬ SatisfiesMonomialCondition J) →
      HasExactUnaryCharacters J → homogeneousRaySet J = ∅ →
      OneAxisCommutes J → OneAxisSymmetries J → OneAxisResidualClassification J)
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G) (hOrd : ∀ n, Finite (widthGroup G n))
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (hno : homogeneousRaySet G = ∅)
    (hC₂ : K G ≃* Multiplicative (ZMod 2)) :
    SatisfiesCliffordCondition G := by
  obtain ⟨V,hV,hVmap⟩ := exists_algebraic_physical_frame_of_residual_c2 G hf hm hexact hC₂
  let J := frameLibrary G V hV
  have hfJ : AllWidthsProjectivelyFinite J := frameLibrary_allWidthsProjectivelyFinite hV hf
  have hOrdJ (n : ℕ) : Finite (widthGroup J n) := by
    change Finite (widthGroup (frameLibrary G V hV) n)
    rw [frameLibrary_widthGroup]
    letI : Finite (widthGroup G n) := hOrd n
    let f := frameConjugation V n
    let q : widthGroup G n → (widthGroup G n).map f :=
      fun x => ⟨f x,⟨x,x.property,rfl⟩⟩
    apply Finite.of_surjective q
    rintro ⟨y,x,hx,hxy⟩
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  have hpJ : ¬ SatisfiesProductCondition J := fun h => hp (product_of_frameLibrary G V hV h)
  have hmJ : ¬ SatisfiesMonomialCondition J := fun h => hm (monomial_of_frameLibrary G V hV h)
  have heJ : HasExactUnaryCharacters J := hasExactUnaryCharacters_frameLibrary G V hV hexact
  have hnJ : homogeneousRaySet J = ∅ := homogeneousRaySet_frameLibrary_eq_empty G V hV hno
  have hAxisEq : H J = Subgroup.closure ({projectivize (ofFrame physicalZFrame)} : Set PU2) := by
    change H (frameLibrary G V hV) = _
    rw [H_frameLibrary,H_eq_K_of_exact hexact]
    exact hVmap
  have hAxisJ : OneAxisSymmetries J := by
    intro a ha
    exact (mem_physicalZ_closure_iff a).mp (hAxisEq ▸ ha)
  have hz : projectivize (ofFrame physicalZFrame) ∈ K J := by
    rw [← H_eq_K_of_exact heJ,hAxisEq]
    exact Subgroup.subset_closure (Set.mem_singleton _)
  have hGJ := one_axis_commutes_of_physicalZ J hz
  exact clifford_of_frameLibrary G V hV
    (one_axis_structure_of_residual_classification classify J
      (remaining J hfJ hpJ hmJ heJ hnJ hGJ hAxisJ) hfJ hOrdJ hpJ hmJ heJ hnJ hGJ hAxisJ)

/-- The ordinary finite lift at every width comes from preparation of
the original finite projective tower. -/
theorem original_rigidity_of_prepared_residual_c2
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (remaining : ∀ (J : GateLibrary), AllWidthsProjectivelyFinite J →
      (¬ SatisfiesProductCondition J) → (¬ SatisfiesMonomialCondition J) →
      HasExactUnaryCharacters J → homogeneousRaySet J = ∅ →
      OneAxisCommutes J → OneAxisSymmetries J → OneAxisResidualClassification J)
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hexact : HasExactUnaryCharacters (FiniteTowerPreparation.preparedLibrary G))
    (hno : homogeneousRaySet (FiniteTowerPreparation.preparedLibrary G) = ∅)
    (hC₂ : K (FiniteTowerPreparation.preparedLibrary G) ≃* Multiplicative (ZMod 2)) :
    InStructuralUnion G := by
  let J := FiniteTowerPreparation.preparedLibrary G
  apply (FiniteTowerPreparation.inStructuralUnion_preparedLibrary_iff G).mp
  by_cases hp : SatisfiesProductCondition J
  · exact Or.inl hp
  by_cases hm : SatisfiesMonomialCondition J
  · exact Or.inr (Or.inl hm)
  exact Or.inr (Or.inr (clifford_of_actual_residual_c2 classify remaining J
    ((FiniteTowerPreparation.allWidthsProjectivelyFinite_preparedLibrary_iff G).mpr hf)
    (FiniteTowerPreparation.prepared_widthGroup_finite G hf) hp hm hexact hno hC₂))

/-- Schreier's conclusion on the finite simple catalogue supplies the
mixed Bell core. The remaining parity input concerns only the
original complex fourth-moment images at the two selected widths. -/
def OneAxisResidualSocleExclusions.withSchreier
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (schreier : SchreierFor Catalog) {G : GateLibrary}
    (remaining : OneAxisResidualSocleExclusions G) : OneAxisResidualClassification G := by
  refine ⟨remaining,?_⟩
  intro k hp _ hodd _ _ e hP A hA s hn hO hM
  exact canonical_prime_rank_three_hasSimpleCore_of_schreier classify schreier G hp (by omega)
    hP A hA s hn hO hM

theorem original_rigidity_of_prepared_residual_c2_of_schreier
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (schreier : SchreierFor Catalog)
    (remaining : ∀ (J : GateLibrary), AllWidthsProjectivelyFinite J →
      (¬ SatisfiesProductCondition J) → (¬ SatisfiesMonomialCondition J) →
      HasExactUnaryCharacters J → homogeneousRaySet J = ∅ →
      OneAxisCommutes J → OneAxisSymmetries J → OneAxisResidualSocleExclusions J)
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hexact : HasExactUnaryCharacters (FiniteTowerPreparation.preparedLibrary G))
    (hno : homogeneousRaySet (FiniteTowerPreparation.preparedLibrary G) = ∅)
    (hC₂ : K (FiniteTowerPreparation.preparedLibrary G) ≃* Multiplicative (ZMod 2)) :
    InStructuralUnion G := by
  apply original_rigidity_of_prepared_residual_c2 classify ?_ G hf hexact hno hC₂
  intro J hfJ hpJ hmJ heJ hnJ hGJ hAxisJ
  exact (remaining J hfJ hpJ hmJ heJ hnJ hGJ hAxisJ).withSchreier classify schreier

end
end AdditiveDichotomyRebuild.NativeFiniteTowerActualC2Reduction
