import AdditiveDichotomyRebuild.NativeFiniteUnaryAlgebraicPhysicalAxes
import AdditiveDichotomyRebuild.NativeFrameSymmetryReflection
import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryRigidity
import AdditiveDichotomyRebuild.NativePhysicalV4BellDyadicCatalogue
import AdditiveDichotomyRebuild.NativeDyadicPauliFromRemainingSocles
import AdditiveDichotomyRebuild.NativeDyadicPhysicalWireAlternating

/-! The actual Klein-four branch is transported into its algebraic
physical Pauli frame. The original odd logical block and the actual
doubled joint sector supply the moment inputs to the physical rigidity
theorems in the same frame. -/
namespace AdditiveDichotomyRebuild.NativeFiniteTowerActualV4Reduction

open GateSemantics ProjectiveTower UnarySymmetryGroups UnaryCharacterExactification
open HomogeneousRayReflection TensorSquareReduction FiniteTowerPreparation
open NativeUnaryBootstrapAssembly NativeBulkMultiplicityRigidity
open NativeFrameTowerTransport NativeFrameSymmetryReflection NativeFiniteUnaryAlgebraicPhysicalAxes
open NativePhysicalV4Sector NativePauliEvenToUnary NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeParitySubdirect NativeBinaryGLCocycle NativePauliRankThreeCore
open NativeParityOrthogonalGraph (sectorImage)
open NativeMultiplicityMoments NativeDihedralSocleExtraction NativeBellCharacterBridge
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeClassTwoOperatorSystemRepresentatives (matrixUnitHom)
open SourceFormNormalization (SourceData)
open CFSG.Blueprint
open NativeFiniteFourthMomentAlmostSimple NativeFiniteLocalMomentDegreesWithPairing
open PauliSamplingCoordinates (unaryPauli unaryPauli_square)
open TensorFrameReflection TensorCliffordReflection NativePhaseReflection
open OneSitePauliAlgebra (pauliX pauliZ)
open Filter

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local instance pairedPhysicalInner (ι : Type) [Fintype ι] :
    InnerProductSpace ℂ (EuclideanSpace ℂ ι) := PiLp.innerProductSpace (fun _ : ι => ℂ)

private abbrev axisRay (t : Fin 4) : PU2 := projectivize (ofFrame (physicalAxisFrame t))

private theorem axisRay_zero : axisRay 0 = 1 := by
  have h : ofFrame (physicalAxisFrame 0) = 1 := by
    apply U2.ext
    rfl
  exact (congrArg projectivize h).trans (map_one _)

private theorem axisRay_mul (s t : Fin 4) :
    axisRay s * axisRay t = axisRay (factorProduct s t) := by
  change projectivize (ofFrame (physicalAxisFrame s)) * projectivize (ofFrame (physicalAxisFrame t)) = _
  rw [← map_mul]
  symm
  apply (projectivize_eq_iff _ _).2
  refine ⟨factorPhase s t,factorPhase_ne_zero s t,?_⟩
  rw [matrix_mul,matrix_ofFrame,matrix_ofFrame,matrix_ofFrame]
  exact unaryPauli_product s t

private theorem axisRay_inv (t : Fin 4) : (axisRay t)⁻¹ = axisRay t := by
  have h : ofFrame (physicalAxisFrame t) * ofFrame (physicalAxisFrame t) = 1 := by
    apply U2.ext
    rw [matrix_mul,matrix_ofFrame,matrix_one]
    exact unaryPauli_square t
  have hs : axisRay t * axisRay t = 1 := by
    change projectivize (ofFrame (physicalAxisFrame t)) *
      projectivize (ofFrame (physicalAxisFrame t)) = 1
    rw [← map_mul,h,map_one]
  calc
    (axisRay t)⁻¹ = (axisRay t)⁻¹ * (axisRay t * axisRay t) := by rw [hs,mul_one]
    _ = axisRay t := by group

private abbrev physicalAxisGroup : Subgroup PU2 :=
  Subgroup.closure ({projectivize (ofFrame physicalZFrame),
    projectivize (ofFrame physicalXFrame)} : Set PU2)

private theorem axis_cover_of_eq_group (G : GateLibrary)
    (h : H G = physicalAxisGroup) : PhysicalV4AxisCover G := by
  let S : Subgroup PU2 :=
    { carrier := {x | ∃ t : Fin 4, x = axisRay t}
      one_mem' := ⟨0,axisRay_zero.symm⟩
      mul_mem' := by rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩; exact ⟨factorProduct s t,axisRay_mul s t⟩
      inv_mem' := by rintro _ ⟨t,rfl⟩; exact ⟨t,axisRay_inv t⟩ }
  have hle : physicalAxisGroup ≤ S := by
    apply (Subgroup.closure_le S).2
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact ⟨3,rfl⟩
    · exact ⟨1,rfl⟩
  intro a ha
  exact hle (h ▸ ha)

private theorem exists_dyadic_odd_block (cutoff : ℕ) :
    ∃ k j : ℕ, cutoff ≤ k+1 ∧ k+1 = 2^(j+1) ∧ Odd (k+1+1) := by
  let j := cutoff
  let d := 2^(j+1)
  have hd : 0 < d := pow_pos (by decide) _
  have hd₂ : d = 2*2^j := by rw [show d = 2^(j+1) from rfl,pow_succ']
  have hcut : cutoff ≤ d := by
    have hj : j+1 < d := Nat.lt_two_pow_self
    change j ≤ d
    omega
  let k := d-1
  have hk : k+1 = d := by dsimp only [k]; omega
  refine ⟨k,j,?_,hk.trans rfl,⟨2^j,?_⟩⟩
  · simpa only [hk] using hcut
  · rw [hk,hd₂]

private theorem oddSector_card_ge_five {d : ℕ} (hd : 3 ≤ d) :
    5 ≤ Fintype.card (parityLabels (d+1) 0) := by
  rw [card_parityLabels]
  exact (by decide : 5 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_right (by decide) hd)

private theorem jointSector_card_ge_five {d : ℕ} (hd : 3 ≤ d)
    {a b : Bit} {ι : Type} [Fintype ι]
    (B : OrthonormalBasis ι ℂ (jointSector ((d+1)+(d+1)) a b)) :
    5 ≤ Fintype.card ι := by
  rw [Fintype.card_congr (jointDoubledSectorEquivBits B),
    show Fintype.card (Bits (2*d)) = 2^(2*d) by simp [Bits,Bit]]
  exact (by decide : 5 ≤ (2:ℕ)^3).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

private abbrev oddSectorUnits (G : GateLibrary) (hG : libraryCommutesWithGlobals G) (d : ℕ) :=
  parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))

/-- Residual almost-simple exclusions on the two actual finite
fourth-moment images. Moment creation, dyadic width choice, Pauli
extraction, and the Bell label core are derived. -/
structure V4ResidualClassification (G : GateLibrary) (hG : libraryCommutesWithGlobals G) where
  cutoff : ℕ
  ordinaryBlock : ∀ {d j : ℕ}, cutoff ≤ d → d = 2^(j+1) →
    ∀ [Fintype (widthGroup G (d+1))],
      FiniteMoment.fourthMoment (fun g => (oddLogicalUnitary G hG (d+1) g).val) = 2 →
      ¬ Nonempty (AlmostSimpleMomentImage (oddLogicalUnitary G hG (d+1)).range.subtype)
  ordinaryJoint : ∀ {d j : ℕ}, cutoff ≤ d → d = 2^(j+1) →
    ∀ [Fintype (widthGroup G ((d+1)+(d+1)))] {a b : Bit}
      {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (B : OrthonormalBasis ι ℂ (jointSector ((d+1)+(d+1)) a b)),
      FiniteMoment.fourthMoment (fun g => (jointSectorUnitary G hG B g).val) = 2 →
      ¬ Nonempty (AlmostSimpleMomentImage (jointSectorUnitary G hG B).range.subtype)
  bellBlock : ∀ {d j : ℕ}, cutoff ≤ d → d = 2^(j+1) →
    ∀ [Fintype (widthGroup G (d+1))],
      FiniteMoment.fourthMoment (fun g => (oddLogicalUnitary G hG (d+1) g).val) = 3 →
      ∀ s : SourceData (widthGroup G (d+1)) (parityLabels (d+1) 0),
        s.representation = oddSectorUnits G hG d →
        FiniteMoment.IsNondegenerateForm s.form →
        (FiniteMoment.IsSymmetricForm s.form ∨ FiniteMoment.IsSkewSymmetricForm s.form) →
        sectorImage (oddSectorUnits G hG d) =
          sectorImage (matrixUnitHom (normalizedFormUnitary s)) →
        ¬ Nonempty (AlmostSimpleMomentImage (normalizedFormUnitary s))
  bellJoint : ∀ {d j : ℕ}, cutoff ≤ d → d = 2^(j+1) →
    ∀ [Fintype (widthGroup G ((d+1)+(d+1)))] {a b : Bit}
      {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (B : OrthonormalBasis ι ℂ (jointSector ((d+1)+(d+1)) a b)),
      FiniteMoment.fourthMoment (fun g => (jointSectorUnitary G hG B g).val) = 3 →
      ∀ s : SourceData (widthGroup G ((d+1)+(d+1))) ι,
        s.representation = jointWidthRepresentation G hG B.toBasis →
        FiniteMoment.IsNondegenerateForm s.form →
        (FiniteMoment.IsSymmetricForm s.form ∨ FiniteMoment.IsSkewSymmetricForm s.form) →
        sectorImage (jointWidthRepresentation G hG B.toBasis) =
          sectorImage (matrixUnitHom (normalizedFormUnitary s)) →
        ¬ Nonempty (AlmostSimpleMomentImage (normalizedFormUnitary s))

private theorem jointSector_card_eq {d : ℕ} {a b : Bit} {ι : Type} [Fintype ι]
    (B : OrthonormalBasis ι ℂ (jointSector ((d+1)+(d+1)) a b)) :
    Fintype.card ι = 2^(2*d) := by
  rw [Fintype.card_congr (jointDoubledSectorEquivBits B)]
  simp [Bits,Bit]

private theorem oddLogical_bigWireAlternating (G : GateLibrary)
    (hG : libraryCommutesWithGlobals G) {c d : ℕ} (hd : dyadicSocleCutoff c ≤ d) :
    BigWireAlternating (sectorImage (matrixUnitHom (oddLogicalUnitary G hG (d+1)))) := by
  simpa only [oddLogicalUnitary] using paritySectorUnitary_bigWireAlternating G
    ((wireAlternatingCutoff_le_of_dyadicSocleCutoff hd).trans (Nat.le_succ _))
    (by unfold dyadicSocleCutoff at hd; omega) 0
    (widthGroup_preserves_evenParity G hG (d+1))

private theorem doubledJoint_bigWireAlternating (G : GateLibrary)
    (hG : libraryCommutesWithGlobals G) {c d : ℕ} (hd : dyadicSocleCutoff c ≤ d)
    {a b : Bit} {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : OrthonormalBasis ι ℂ (jointSector ((d+1)+(d+1)) a b)) :
    BigWireAlternating (sectorImage (matrixUnitHom (jointSectorUnitary G hG B))) := by
  have hcut := wireAlternatingCutoff_le_of_dyadicSocleCutoff hd
  have hd₀ : 4 ≤ d := by unfold dyadicSocleCutoff at hd; omega
  apply jointSectorUnitary_bigWireAlternating G hG (hcut.trans (by omega)) (by omega) _ B
  rw [jointSector_card_eq B]
  have h := two_mul_le_two_pow_of_pos (by omega : 0 < 2*d)
  omega

/-- The same proved complex exclusions apply to both literal dyadic
carriers. Only the genuinely remaining complex socles are an input. -/
def V4ResidualClassification.ofRemaining {c₀ : ℕ}
    (remaining : DyadicRemainingSoclesExcluded c₀)
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G) : V4ResidualClassification G hG where
  cutoff := dyadicSocleCutoff c₀
  ordinaryBlock := by
    intro d j hd _ _ hm
    exact no_dyadic_ordinary_almostSimple_of_remaining remaining
      hd (oddLogicalUnitary G hG (d+1)) (card_parityLabels d 0)
      (oddLogical_bigWireAlternating G hG hd) hm
  ordinaryJoint := by
    intro d j hd _ _ a b ι _ _ _ B hm
    have hb : dyadicSocleCutoff c₀ ≤ d := hd
    exact no_dyadic_ordinary_almostSimple_of_remaining remaining (by omega : dyadicSocleCutoff c₀ ≤ 2*d)
      (jointSectorUnitary G hG B) (jointSector_card_eq B)
      (doubledJoint_bigWireAlternating G hG hd B) hm
  bellBlock := by
    intro d j hd _ _ hm s hs hnd _ _
    exact no_dyadic_form_almostSimple_of_remaining remaining
      hd (oddLogicalUnitary G hG (d+1)) (card_parityLabels d 0)
      (oddLogical_bigWireAlternating G hG hd) hm
      s (hs.trans (oddLogicalUnitary_matrixUnits G hG (d+1)).symm) hnd
  bellJoint := by
    intro d j hd _ _ a b ι _ _ _ B hm s hs hnd _ _
    have hb : dyadicSocleCutoff c₀ ≤ d := hd
    exact no_dyadic_form_almostSimple_of_remaining remaining (by omega : dyadicSocleCutoff c₀ ≤ 2*d)
      (jointSectorUnitary G hG B) (jointSector_card_eq B)
      (doubledJoint_bigWireAlternating G hG hd B) hm
      s (hs.trans (jointSectorUnitary_matrixUnits G hG B).symm) hnd

private theorem arity_le_max (G : GateLibrary) (g : Fin G.size) : G.arity g ≤ G.maxArity := by
  unfold GateLibrary.maxArity
  exact Finset.le_sup (Finset.mem_univ g)

/-- The physical two-axis branch at an odd block width with dyadic
logical rank. All moment and representation data come from the native
commutants on the original carriers in this frame. -/
theorem v4_structure_of_residual_classification
    (catalogue : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G) (C : V4ResidualClassification G hG)
    (hf : AllWidthsProjectivelyFinite G) (hOrd : ∀ n, Finite (widthGroup G n))
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (he : HasExactUnaryCharacters G) (hno : homogeneousRaySet G = ∅)
    (hAxis : PhysicalV4AxisCover G) : SatisfiesCliffordCondition G := by
  classical
  by_cases hBell : Nonempty (NativeBellForm G)
  · obtain ⟨M,hM⟩ := eventually_atTop.mp
      (eventually_oddLogical_orthogonal_moment G hf hp hm he hno hG hAxis hBell)
    obtain ⟨J,hJ⟩ := eventually_atTop.mp
      (eventually_doubledJoint_orthogonal_moment G hf hp hm he hno hG hAxis hBell)
    obtain ⟨k,j,hCut,hPow,hOdd⟩ := exists_dyadic_odd_block
      (M+J+C.cutoff+G.maxArity+996+max sporadicProjectiveOrderBound titsProjectiveOrderBound)
    letI : Finite (widthGroup G (k+1+1)) := hOrd _
    letI : Fintype (widthGroup G (k+1+1)) := Fintype.ofFinite _
    letI : Finite (widthGroup G ((k+1+1)+(k+1+1))) := hOrd _
    letI : Fintype (widthGroup G ((k+1+1)+(k+1+1))) := Fintype.ofFinite _
    letI : Nonempty (parityLabels (k+1+1) 0) := parityLabels_nonempty
    let O := oddLogicalUnitary G hG (k+1+1)
    let u := oddSectorUnits G hG (k+1)
    have hu : matrixUnits O = u := oddLogicalUnitary_matrixUnits G hG (k+1+1)
    have hdO := oddSector_card_ge_five (d := k+1) (by omega)
    obtain ⟨hMO,F,hF,hSym,hnd,hImg⟩ :=
      hM (k+1+1) (by omega) hOdd (by omega : 3 ≤ Fintype.card (parityLabels (k+1+1) 0))
    obtain ⟨a,hD⟩ := hJ (k+1+1) (by omega) hOdd
    let ι := Fin (Module.finrank ℂ (jointSector ((k+1+1)+(k+1+1)) a 1))
    let B : OrthonormalBasis ι ℂ (jointSector ((k+1+1)+(k+1+1)) a 1) :=
      stdOrthonormalBasis ℂ _
    have hdJ := jointSector_card_ge_five (d := k+1) (by omega) B
    letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let A := jointSectorUnitary G hG B
    let v := jointWidthRepresentation G hG B.toBasis
    have hv : matrixUnits A = v := jointSectorUnitary_matrixUnits G hG B
    obtain ⟨hMJ,F',hF',hSym',hnd',hImg'⟩ := hD ι B (by omega : 3 ≤ Fintype.card ι)
    have ht : HasLiteralPauliSystem (k+1) u := by
      have hAlt := dyadic_symmetric_source_paulis_or_almostSimple O (parityLabelsEquivBits (k+1) 0)
        hdO F (hF.trans hu.symm) hSym hnd hImg
      rw [hu] at hAlt
      rcases hAlt with hP | ⟨s,hs,hnd,ht,hp',hBad⟩
      · exact hP
      · exact (C.bellBlock (d := k+1) (j := j) (by omega) hPow hMO s hs hnd ht hp' hBad).elim
    have hs : HasLiteralPauliSystem (2*(k+1)) v := by
      have hAlt := dyadic_symmetric_source_paulis_or_almostSimple A (jointDoubledSectorEquivBits B)
        hdJ F' (hF'.trans hv.symm) hSym' hnd' hImg'
      rw [hv] at hAlt
      rcases hAlt with hP | ⟨s,hs,hnd,ht,hp',hBad⟩
      · exact hP
      · exact (C.bellJoint (d := k+1) (j := j) (by omega) hPow B hMJ s hs hnd ht hp' hBad).elim
    obtain ⟨t,ht,hnt,_⟩ := ht
    obtain ⟨s,hs,hns,_⟩ := hs
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let K := GaloisField 2 2
    have hKnat : Nat.card K = 4 := GaloisField.card 2 2 (by decide)
    letI : Finite K := Nat.finite_of_card_ne_zero (by rw [hKnat]; decide)
    letI : Fintype K := Fintype.ofFinite _
    have hK : Fintype.card K = 4 := (Nat.card_eq_fintype_card (α := K)).symm.trans hKnat
    exact library_clifford_of_v4_bell_dyadic_catalogue hK catalogue G hG hPow
      (by omega) (by omega) hOdd (fun g => by have := arity_le_max G g; omega) B.toBasis s t
      ht hnt hs hns F hF hSym hnd hMO
  · obtain ⟨M,hM⟩ := eventually_atTop.mp
      (eventually_oddLogical_moment_two_noBell G hf hp hm he hno hG hAxis hBell)
    obtain ⟨J,hJ⟩ := eventually_atTop.mp
      (eventually_jointSector_moment_two_noBell G hf hp hm he hno hG hAxis hBell)
    obtain ⟨k,j,hCut,hPow,hOdd⟩ := exists_dyadic_odd_block
      (M+J+C.cutoff+G.maxArity+996+max sporadicProjectiveOrderBound titsProjectiveOrderBound)
    letI : Finite (widthGroup G (k+1+1)) := hOrd _
    letI : Fintype (widthGroup G (k+1+1)) := Fintype.ofFinite _
    letI : Finite (widthGroup G ((k+1+1)+(k+1+1))) := hOrd _
    letI : Fintype (widthGroup G ((k+1+1)+(k+1+1))) := Fintype.ofFinite _
    let ι := Fin (Module.finrank ℂ (jointSector ((k+1+1)+(k+1+1)) 0 0))
    let B : OrthonormalBasis ι ℂ (jointSector ((k+1+1)+(k+1+1)) 0 0) :=
      stdOrthonormalBasis ℂ _
    have hdO := oddSector_card_ge_five (d := k+1) (by omega)
    have hdJ := jointSector_card_ge_five (d := k+1) (by omega) B
    letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hMO := (hM (k+1+1) (by omega) hOdd
      (by omega : 2 ≤ Fintype.card (parityLabels (k+1+1) 0))).1
    have hMJ := (hJ ((k+1+1)+(k+1+1)) (by omega) ⟨k+1+1,rfl⟩ 0 0 ι B
      (by omega : 2 ≤ Fintype.card ι)).1
    have hBound : max sporadicProjectiveOrderBound titsProjectiveOrderBound < k+1 := by omega
    exact library_clifford_of_v4_unitary_moments_of_no_almostSimple
      (d := k+1) (by omega) ⟨j+1,hPow⟩ hOdd
      ((le_max_left _ _).trans_lt hBound) ((le_max_right _ _).trans_lt hBound)
      catalogue G hG (fun g => by have := arity_le_max G g; omega) B hMO hMJ
      (C.ordinaryBlock (d := k+1) (j := j) (by omega) hPow hMO)
      (C.ordinaryJoint (d := k+1) (j := j) (by omega) hPow B hMJ)

abbrev V4ResidualSupplier : Type :=
  ∀ (J : GateLibrary), AllWidthsProjectivelyFinite J →
    ¬ SatisfiesProductCondition J → ¬ SatisfiesMonomialCondition J →
    HasExactUnaryCharacters J → homogeneousRaySet J = ∅ →
    ∀ hG : libraryCommutesWithGlobals J, PhysicalV4AxisCover J → V4ResidualClassification J hG

/-- The original exact Klein-four branch supplies an algebraic physical
Pauli frame. Both moment branches give Clifford in that frame, and
the Clifford predicate reflects to the input library. -/
theorem clifford_of_actual_residual_v4
    (catalogue : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    (remaining : V4ResidualSupplier)
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G) (hOrd : ∀ n, Finite (widthGroup G n))
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (he : HasExactUnaryCharacters G) (hno : homogeneousRaySet G = ∅)
    (e : K G ≃* Multiplicative (ZMod 2 × ZMod 2)) : SatisfiesCliffordCondition G := by
  obtain ⟨V,hV,hVmap⟩ := exists_algebraic_physical_frame_of_residual_v4 G hf hm he e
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
  have heJ : HasExactUnaryCharacters J := hasExactUnaryCharacters_frameLibrary G V hV he
  have hnoJ : homogeneousRaySet J = ∅ := homogeneousRaySet_frameLibrary_eq_empty G V hV hno
  have hK : H J = physicalAxisGroup := by
    change H (frameLibrary G V hV) = _
    rw [H_frameLibrary,H_eq_K_of_exact he]
    exact hVmap
  have hAxis := axis_cover_of_eq_group J hK
  have hx : projectivize (ofFrame physicalXFrame) ∈ K J := by
    rw [← H_eq_K_of_exact heJ,hK]
    exact Subgroup.subset_closure (by simp)
  have hz : projectivize (ofFrame physicalZFrame) ∈ K J := by
    rw [← H_eq_K_of_exact heJ,hK]
    exact Subgroup.subset_closure (by simp)
  have hG := libraryCommutesWithGlobals_of_exact_physical_axes J physicalXFrame physicalZFrame
    rfl rfl hx hz
  exact clifford_of_frameLibrary G V hV
    (v4_structure_of_residual_classification catalogue J hG
      (remaining J hfJ hpJ hmJ heJ hnoJ hG hAxis) hfJ hOrdJ hpJ hmJ heJ hnoJ hAxis)

/-- The prepared-width ordinary finiteness, exactness, and nontrivial
hypotheses are obtained from the original projectively finite tower.
This has the form required by the prepared main rigidity assembly. -/
theorem prepared_clifford_of_actual_residual_v4
    (catalogue : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    (remaining : V4ResidualSupplier)
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hno : homogeneousRaySet G = ∅)
    (e : K (preparedLibrary G) ≃* Multiplicative (ZMod 2 × ZMod 2)) :
    SatisfiesCliffordCondition (preparedLibrary G) := by
  let J := preparedLibrary G
  have hpJ : ¬ SatisfiesProductCondition J := by
    intro h
    exact hp ((TensorProductReflection.satisfiesProductCondition_tensorSquareLibrary_iff G).mp
      ((satisfiesProductCondition_normalizedLibrary_iff _).mp h))
  have hnoJ : homogeneousRaySet J = ∅ := (homogeneousRaySet_preparedLibrary G).trans hno
  exact clifford_of_actual_residual_v4 catalogue remaining J (preparedFinite G hf)
    (prepared_widthGroup_finite G hf) hpJ (preparedNonmonomial G hm)
    (preparedLibrary_hasExactUnaryCharacters G) hnoJ e

/-- Shared residual inputs give the two-axis callback of the prepared
main theorem without a separate classification for either physical carrier. -/
theorem prepared_clifford_of_actual_residual_v4_of_remaining
    (catalogue : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    {c₀ : ℕ} (remaining : DyadicRemainingSoclesExcluded c₀)
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hno : homogeneousRaySet G = ∅)
    (e : K (preparedLibrary G) ≃* Multiplicative (ZMod 2 × ZMod 2)) :
    SatisfiesCliffordCondition (preparedLibrary G) :=
  prepared_clifford_of_actual_residual_v4 catalogue
    (fun J _ _ _ _ _ hG _ => V4ResidualClassification.ofRemaining remaining J hG)
    G hf hp hm hno e

/-- Determinant-normalization phases and the tensor-square reduction
both reflect Clifford from the prepared library to the original one. -/
theorem original_clifford_of_prepared_residual_v4
    (catalogue : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    (remaining : V4ResidualSupplier)
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hno : homogeneousRaySet G = ∅)
    (e : K (preparedLibrary G) ≃* Multiplicative (ZMod 2 × ZMod 2)) :
    SatisfiesCliffordCondition G := by
  apply (satisfiesCliffordCondition_tensorSquareLibrary_iff G).mp
  apply (satisfiesCliffordCondition_normalizedLibrary_iff (tensorSquareLibrary G)).mp
  exact prepared_clifford_of_actual_residual_v4 catalogue remaining G hf hp hm hno e

end
end AdditiveDichotomyRebuild.NativeFiniteTowerActualV4Reduction
