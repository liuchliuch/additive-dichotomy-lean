import AdditiveDichotomyRebuild.NativePhysicalV4BalancedBell
import AdditiveDichotomyRebuild.NativeDyadicActualMomentAlternatives

/-! The actual V4 moment images at the two required dyadic dimensions
inherit the finite group's literal Pauli or almost-simple alternatives. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeParityOrthogonalGraph NativeParitySubdirect NativeMultiplicityMoments NativePauliEvenToUnary
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeBinaryGLCocycle NativeDihedralSocleExtraction NativeClassTwoOperatorSystemRepresentatives
open NativeBellCharacterBridge SourceFormNormalization TensorSquareReduction
open HomogeneousRayReflection Filter
open scoped BigOperators Matrix

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

local instance v4DyadicEuclideanInner (i : Type*) [Fintype i] :
    InnerProductSpace ℂ (EuclideanSpace ℂ i) := PiLp.innerProductSpace (fun _ : i => ℂ)

section RepresentationImage

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The actual system from finite-group classification has the normality
and inclusion needed by the physical V4 block and normalizer arguments. -/
theorem literal_paulis_normal_in_sectorImage {d : ℕ} (u : Γ →* NativeExtraspecialOperatorBasis.MatUnit ι)
    (h : HasLiteralPauliSystem d u) :
    ∃ s : System (Label d) ι, projectivePauli s ≤ sectorImage u ∧
      ((projectivePauli s).subgroupOf (sectorImage u)).Normal := by
  obtain ⟨s,hP,hN,_⟩ := h
  have he : projectivePauli s = (labelProjective s).range := by
    ext q
    change q ∈ (projectivePauli s : Set _) ↔
      q ∈ Set.range (fun p : Label d => project (s.representative p))
    rw [projectivePauli_eq_range]
  refine ⟨s,?_,?_⟩
  · rw [he]
    rintro _ ⟨p,rfl⟩
    exact hP p
  · rw [he]
    constructor
    intro q hq g
    obtain ⟨w,hw⟩ := g.property
    change project (u w) = g.val at hw
    change g.val * q.val * g.val⁻¹ ∈ (labelProjective s).range
    rw [← hw]
    exact (Subgroup.mem_normalizer_iff.mp (hN w) q.val).mp hq

variable [Fintype Γ]

omit [Nonempty ι] in
theorem normalizedFiniteFormImage_of_symmetricSource (A : Γ →* Matrix.unitaryGroup ι ℂ)
    (s : SourceData Γ ι) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form) (hNondeg : FiniteMoment.IsNondegenerateForm s.form)
    (hm : FiniteMoment.fourthMoment (imageMatrix s) = 3) :
    NormalizedFiniteFormImage A :=
  ⟨s,hs,hNondeg,Or.inl hSym,image_finite s,imageRepresentation_injective s,
    fun g => ⟨image_unitary s g,image_preserves_form s g⟩,
    by rw [← hs]; exact image_projective_image s,hm⟩

/-- The projective alternative for a given concrete symmetric model. -/
theorem dyadic_symmetric_source_paulis_or_almostSimple {d : ℕ}
    (A : Γ →* Matrix.unitaryGroup ι ℂ) (a : ι ≃ Bits d) (hd : 5 ≤ Fintype.card ι)
    (s : SourceData Γ ι) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form) (hNondeg : FiniteMoment.IsNondegenerateForm s.form)
    (hm : FiniteMoment.fourthMoment (imageMatrix s) = 3) :
    HasLiteralPauliSystem d (matrixUnits A) ∨
      ∃ t : SourceData Γ ι, t.representation = matrixUnits A ∧
        FiniteMoment.IsNondegenerateForm t.form ∧
        (FiniteMoment.IsSymmetricForm t.form ∨ FiniteMoment.IsSkewSymmetricForm t.form) ∧
        sectorImage (matrixUnits A) = sectorImage (matrixUnitHom (normalizedFormUnitary t)) ∧
        Nonempty (AlmostSimpleMomentImage (normalizedFormUnitary t)) :=
  dyadic_moment_three_literal_paulis_or_almostSimple A a hd
    (normalizedFiniteFormImage_of_symmetricSource A s hs hSym hNondeg hm)

end RepresentationImage

/-- The basis of the actual doubled joint sector has dyadic dimension
(2^{2d}), where the physical block width is (d+1). -/
def jointDoubledSectorEquivBits {d : ℕ} {ι : Type} [Fintype ι] {a b : Bit}
    (D : OrthonormalBasis ι ℂ (jointSector ((d+1)+(d+1)) a b)) : ι ≃ Bits (2*d) :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis D.toBasis,finrank_jointSector ⟨d+1,rfl⟩ (by omega) a b,
      show (d+1)+(d+1)-2 = 2*d by omega]
    simp [Bits,Bit])

/-- The odd physical width (d+1) has the actual literal Pauli system,
or the finite almost-simple image in its original unitary/form model. -/
theorem eventually_oddLogical_actual_paulis_or_almostSimple (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅) (hG : libraryCommutesWithGlobals G)
    (hA : PhysicalV4AxisCover G) :
    ∀ᶠ d in atTop, Odd (d+1) → ∀ [Fintype (widthGroup G (d+1))],
      let A := oddLogicalUnitary G hG (d+1)
      let u := parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))
      ((¬ Nonempty (NativeBellForm G)) →
        HasLiteralPauliSystem d u ∨ Nonempty (AlmostSimpleMomentImage A.range.subtype)) ∧
      (Nonempty (NativeBellForm G) → HasLiteralPauliSystem d u ∨
        ∃ s : SourceData (widthGroup G (d+1)) (parityLabels (d+1) 0),
          s.representation = u ∧ FiniteMoment.IsNondegenerateForm s.form ∧
          (FiniteMoment.IsSymmetricForm s.form ∨ FiniteMoment.IsSkewSymmetricForm s.form) ∧
          sectorImage u = sectorImage (matrixUnitHom (normalizedFormUnitary s)) ∧
          Nonempty (AlmostSimpleMomentImage (normalizedFormUnitary s))) := by
  classical
  by_cases hb : Nonempty (NativeBellForm G)
  · obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
      (eventually_oddLogical_orthogonal_moment G hf hp hm hexact hno hG hA hb)
    refine Filter.eventually_atTop.mpr ⟨max N 3,?_⟩
    intro d hd hOdd _
    dsimp only
    let A := oddLogicalUnitary G hG (d+1)
    let u := parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))
    let : Nonempty (parityLabels (d+1) 0) := parityLabels_nonempty
    have he : matrixUnits A = u := oddLogicalUnitary_matrixUnits G hG (d+1)
    have hdim : 5 ≤ Fintype.card (parityLabels (d+1) 0) := by
      rw [card_parityLabels]
      exact (by decide : 5 ≤ (2:ℕ)^3).trans
        (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 3 ≤ d by omega))
    refine ⟨fun h => (h hb).elim,fun _ => ?_⟩
    obtain ⟨_,s,hs,hSym,hNondeg,hM⟩ := hN (d+1) (by omega) hOdd (by omega)
    have h := dyadic_symmetric_source_paulis_or_almostSimple A (parityLabelsEquivBits d 0) hdim
      s (hs.trans he.symm) hSym hNondeg hM
    rwa [he] at h
  · obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
      (eventually_oddLogical_moment_two_noBell G hf hp hm hexact hno hG hA hb)
    refine Filter.eventually_atTop.mpr ⟨max N 3,?_⟩
    intro d hd hOdd _
    dsimp only
    let A := oddLogicalUnitary G hG (d+1)
    let u := parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))
    let : Nonempty (parityLabels (d+1) 0) := parityLabels_nonempty
    have he : matrixUnits A = u := oddLogicalUnitary_matrixUnits G hG (d+1)
    have hdim : 2 ≤ Fintype.card (parityLabels (d+1) 0) := by
      rw [card_parityLabels]
      exact (by decide : 2 ≤ (2:ℕ)^3).trans
        (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 3 ≤ d by omega))
    refine ⟨fun _ => ?_,fun h => (hb h).elim⟩
    have h := dyadic_moment_two_literal_paulis_or_almostSimple A (parityLabelsEquivBits d 0) hdim
      (hN (d+1) (by omega) hOdd hdim).1
    rwa [he] at h


/-- The actual doubled joint sector has its literal Pauli system or the
almost-simple action in the relevant finite image. The choice of sector
in the form branch is determined by its actual Bell compression. -/
theorem eventually_doubledJoint_actual_paulis_or_almostSimple (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅) (hG : libraryCommutesWithGlobals G)
    (hA : PhysicalV4AxisCover G) :
    ∀ᶠ d in atTop, Odd (d+1) → ∀ [Fintype (widthGroup G ((d+1)+(d+1)))],
      ∃ a b : Bit, ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
        (D : OrthonormalBasis ι ℂ (jointSector ((d+1)+(d+1)) a b)),
        letI : Nonempty ι := ⟨(jointDoubledSectorEquivBits D).symm (fun _ => 0)⟩
        let A := jointSectorUnitary G hG D
        let u := jointWidthRepresentation G hG D.toBasis
        ((¬ Nonempty (NativeBellForm G)) →
          HasLiteralPauliSystem (2*d) u ∨ Nonempty (AlmostSimpleMomentImage A.range.subtype)) ∧
        (Nonempty (NativeBellForm G) → HasLiteralPauliSystem (2*d) u ∨
          ∃ s : SourceData (widthGroup G ((d+1)+(d+1))) ι,
            s.representation = u ∧ FiniteMoment.IsNondegenerateForm s.form ∧
            (FiniteMoment.IsSymmetricForm s.form ∨ FiniteMoment.IsSkewSymmetricForm s.form) ∧
            sectorImage u = sectorImage (matrixUnitHom (normalizedFormUnitary s)) ∧
            Nonempty (AlmostSimpleMomentImage (normalizedFormUnitary s))) := by
  classical
  have dim (d : ℕ) (hd : 3 ≤ d) {a b : Bit} {ι : Type} [Fintype ι]
      (D : OrthonormalBasis ι ℂ (jointSector ((d+1)+(d+1)) a b)) :
      5 ≤ Fintype.card ι := by
    rw [Fintype.card_congr (jointDoubledSectorEquivBits D),
      show Fintype.card (Bits (2*d)) = 2^(2*d) by simp [Bits,Bit]]
    exact (by decide : 5 ≤ (2:ℕ)^3).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 3 ≤ 2*d by omega))
  by_cases hb : Nonempty (NativeBellForm G)
  · obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
      (eventually_doubledJoint_orthogonal_moment G hf hp hm hexact hno hG hA hb)
    refine Filter.eventually_atTop.mpr ⟨max N 3,?_⟩
    intro d hd hOdd _
    obtain ⟨a,hD⟩ := hN (d+1) (by omega) hOdd
    refine ⟨a,1,?_⟩
    intro ι _ _ D
    dsimp only
    let A := jointSectorUnitary G hG D
    let u := jointWidthRepresentation G hG D.toBasis
    have he : matrixUnits A = u := jointSectorUnitary_matrixUnits G hG D
    have hdim := dim d (by omega) D
    let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    refine ⟨fun h => (h hb).elim,fun _ => ?_⟩
    obtain ⟨_,s,hs,hSym,hNondeg,hM⟩ := hD ι D (by omega)
    have h := dyadic_symmetric_source_paulis_or_almostSimple A
      (jointDoubledSectorEquivBits D) hdim s (hs.trans he.symm) hSym hNondeg hM
    rwa [he] at h
  · obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
      (eventually_jointSector_moment_two_noBell G hf hp hm hexact hno hG hA hb)
    refine Filter.eventually_atTop.mpr ⟨max N 3,?_⟩
    intro d hd _ _
    refine ⟨0,0,?_⟩
    intro ι _ _ D
    dsimp only
    let A := jointSectorUnitary G hG D
    let u := jointWidthRepresentation G hG D.toBasis
    have he : matrixUnits A = u := jointSectorUnitary_matrixUnits G hG D
    have hdim := dim d (by omega) D
    let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hn : Even ((d+1)+(d+1)) := ⟨d+1,rfl⟩
    refine ⟨fun _ => ?_,fun h => (hb h).elim⟩
    have h := dyadic_moment_two_literal_paulis_or_almostSimple A
      (jointDoubledSectorEquivBits D) (by omega)
      (hN ((d+1)+(d+1)) (by omega) hn 0 0 ι D (by omega)).1
    rwa [he] at h

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
