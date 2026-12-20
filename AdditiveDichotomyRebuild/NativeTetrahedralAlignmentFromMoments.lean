import AdditiveDichotomyRebuild.NativeTetrahedralOddAlignmentCoreData
import AdditiveDichotomyRebuild.NativeTetrahedralAnchoredAlignment
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Assemble actual odd tetrahedral core comparisons into the original
finite-tower Clifford conclusion. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower Representation TensorSquareReduction UnarySymmetryGroups
open HomogeneousRayReflection FiniteTowerPreparation NativeBulkMultiplicityRigidity
open NativeTetrahedral.BlockAlignment NativeFiniteTowerActualA4Reduction
open NativeDihedralSocleExtraction NativeWeilFusionCapacity
open NativeCanonicalWeilOrbits (StandardSU)
open NativeFiniteLocalMomentDegreesWithPairing FiniteMomentCommutant
open NativeCyclicChargeNormalizer NativeCanonicalPauliFrame NativeCanonicalWeilTrace
open NativePauliNormalizerTrace NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open CFSG.RankThreeCoreUniqueness.Helpers

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Transport the ambient width once, along with all of its actual
matrix and group actions. -/
private theorem complete_alignment_at_width
    {hF : Nat.card F=4} {w : Fˣ} {hw : w≠1} {G : GateLibrary} {m n : ℕ}
    (hn : n=3*(m+1)) (hk : 20 ≤ m+1) (hOdd : Odd (m+1)) (h₃ : 3∣m)
    (hwidth : ∀ g, G.arity g < (m + 1))
    (S : OddTetrahedralCoreMatch hF w hw G m)
    {J : Type} [Group J] (A : TetrahedralResidualConjugacy G n J)
    (hAFixed : ∀ g, Fixed (matrixValue A.canonical g))
    (hADim : Module.finrank ℂ (commutant (matrixRepresentation A.canonical))=12)
    (hACliff : ∀ g, IsCliffordUnitary (matrixValue A.canonical g))
    (ν : WidthResidual (widthGroup G n) →* SUid (unitaryInvolution F 2 1) n)
    (hν : Function.Injective ν)
    (π : widthGroup G n →* WidthResidual (widthGroup G n))
    (hπ : ∀ u : WidthResidual (widthGroup G n), π u.val=u)
    (hAnchor : ∀ (a b : Fin n) x,
      naturalWidthRepresentation ν (π (physicalWidthPermutation G n (Equiv.swap a b))) x =
        wireSwapLinear a b x)
    (hAct : ∀ y : WidthResidual (widthGroup G n),
      RealizesAction (standardSystem n) (conjugationHom A.coordinate y.val.val)
        (generalLinearWeilBinaryAction hF w hw n (ν y).val))
    (hCubic : ∀ y : WidthResidual (widthGroup G n),
      Commute (conjugationHom A.coordinate y.val.val) (cubicChargeUnit n))
    (hInner : let P := widthGroup G n
      letI : (WidthResidual P).Normal := oddAlignment_widthResidual_normal P
      ∀ x : P, ∃ u : WidthResidual P,
        MulAut.conj u=MulAut.conjNormal (H:=WidthResidual P) x) :
    Nonempty (TetrahedralWeilAlignment G (m+1) (StandardSU F m) (StandardSU F m) J) := by
  subst n
  letI : Group.IsPerfect (StandardSU F m) := standardSU_perfect hF (by omega)
  let P := widthGroup G (3*(m+1))
  letI : (WidthResidual P).Normal := oddAlignment_widthResidual_normal P
  let p : Placement 3 (3*(m+1)) := Fin.castLEEmb (by omega)
  have hBlockUnit : FiniteMomentCommutant.IsUnitary S.actual.canonical := by
    rw [S.action_eq]
    exact fun g => (S.canonical.actionUnitary g).1
  have hBlockFixed : ∀ g, Fixed (matrixValue S.actual.canonical g) :=
    S.action_eq.symm ▸ S.canonical.actionFixed
  have hBlockDim : Module.finrank ℂ (commutant (matrixRepresentation S.actual.canonical))=12 :=
    S.action_eq.symm ▸ S.canonical.actionDim
  have hAlign := anchored_blocks_align_of_canonical_natural_actions hF w hw G hk hOdd h₃
    S.canonical S.coverEquiv ν hν π hπ hAnchor A.coordinate hAct hCubic
  refine tetrahedral_alignment_of_ordinary_matches G (by omega) (fun g => by have := hwidth g; omega)
    p S.actual A hBlockUnit hBlockFixed hAFixed hBlockDim hADim hACliff hInner ?_
  intro T hT g
  have hCover : S.coverEquiv.toMonoidHom = S.actual.cover := by
    apply MonoidHom.ext
    intro g
    rfl
  simpa only [S.action_eq, hCover] using hAlign T hT g

/-- The three actual ordinary cores give the finite-width alignment. -/
theorem OddTetrahedralAlignmentCoreData.alignment
    {hF : Nat.card F=4} {w : Fˣ} {hw : w≠1} {G : GateLibrary} {m : ℕ}
    (D : OddTetrahedralAlignmentCoreData hF w hw G m) (hG : ∀ g, Fixed (G.matrix g)) :
    Nonempty (TetrahedralWeilAlignment G (m+1) (StandardSU F m) (StandardSU F m)
      (StandardSU F (3*m+2))) := by
  let r := 3*m+2
  let n := r+1
  let P := widthGroup G n
  have hn : n=3*(m+1) := by dsimp [n,r]; omega
  have hOdd : Odd (m+1) := by obtain ⟨t,ht⟩ := D.evenRank; exact ⟨t,by omega⟩
  obtain ⟨A,_,π,hπ,_,_,hRelabel⟩ := D.exists_anchored_ambient hG
  let U := conjEquiv A.canonical.gramMatrix A.canonical.gram
  let V := oddNaturalSUidHom hF A.canonical.naturalFrame A.canonical.naturalHermitian
  let ν : WidthResidual P →* SUid (unitaryInvolution F 2 1) n :=
    V.comp (U.toMonoidHom.comp A.coverEquiv.symm.toMonoidHom)
  have hν : Function.Injective ν :=
    (oddNaturalSUidHom_injective hF A.canonical.naturalFrame A.canonical.naturalHermitian).comp
      (U.injective.comp A.coverEquiv.symm.injective)
  have hνAct (y : WidthResidual P) : standardNaturalLinear n (ν y) =
      oddNaturalAction A.canonical.naturalFrame (A.canonical.prefixAction (A.coverEquiv.symm y)) :=
    oddNaturalSUidHom_action hF A.canonical.naturalFrame A.canonical.naturalHermitian (U (A.coverEquiv.symm y))
  have hAnchor (a b : Fin n) (x : Fin n→F) :
      naturalWidthRepresentation ν (π (physicalWidthPermutation G n (Equiv.swap a b))) x =
        wireSwapLinear a b x := by
    let y := π (physicalWidthPermutation G n (Equiv.swap a b))
    change standardNaturalLinear n (ν y) x=wireSwapLinear a b x
    rw [hνAct]
    funext i
    rw [wireSwapLinear_apply]
    simpa only [Equiv.swap_inv] using hRelabel (Equiv.swap a b) x i
  have hA (y : WidthResidual P) : conjugationHom A.actual.coordinate y.val.val =
      A.canonical.action (A.coverEquiv.symm y) := by
    have he : A.actual.cover (A.coverEquiv.symm y)=y := A.coverEquiv.apply_symm_apply y
    have h := A.actual.compares (A.coverEquiv.symm y)
    rwa [he,A.action_eq] at h
  have hAct (y : WidthResidual P) :
      RealizesAction (standardSystem n) (conjugationHom A.actual.coordinate y.val.val)
        (generalLinearWeilBinaryAction hF w hw n (ν y).val) := by
    change RealizesAction (standardSystem n) (conjugationHom A.actual.coordinate y.val.val)
      (MulAut.congr (binaryFieldLabelEquiv hF w hw n).symm (linearLabelAction (standardNaturalLinear n (ν y))))
    rw [hA,hνAct]
    exact A.canonical.actionPauli (A.coverEquiv.symm y)
  have hCubic (y : WidthResidual P) : Commute (conjugationHom A.actual.coordinate y.val.val) (cubicChargeUnit n) := by
    rw [hA]
    exact A.canonical.action_commutes_cubic (A.coverEquiv.symm y)
  exact complete_alignment_at_width hn D.minimumWidth hOdd D.centerful D.nativeWidth D.block A.actual
    (A.action_eq.symm ▸ A.canonical.actionFixed) (A.action_eq.symm ▸ A.canonical.actionDim)
    (A.action_eq.symm ▸ A.canonical.actionClifford) ν hν π hπ hAnchor hAct hCubic D.ambientInner

/-- The algebraic framed (A₄) branch now receives the physical
alignment from the local fourth-moment classification. -/
theorem framed_tetrahedral_alignment_supplier_from_moments {cutoff : ℕ}
    (remaining : LocalAlmostSimpleRemainingAbove cutoff) : FramedTetrahedralAlignmentSupplier := by
  classical
  intro G hf hFin hp hm hexact hno hG hA
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 2
  have hK : Nat.card K=4 := GaloisField.card 2 2 (by decide)
  letI : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; decide)
  letI : Fintype K := Fintype.ofFinite _
  letI : Nontrivial Kˣ := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_units, hK]; decide)
  obtain ⟨w,hw⟩ := exists_ne (1 : Kˣ)
  let a := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / 3)
  have ha : IsPrimitiveRoot a 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  obtain ⟨m,⟨D⟩⟩ := exists_odd_tetrahedral_alignment_core_data remaining hK w hw a ha
    G hf hFin hp hm hexact hno hG hA
  have hm₀ := D.minimumRank
  letI : Group.IsPerfect (StandardSU K (3*m+2)) := standardSU_perfect hK (by omega)
  exact ⟨m+1,StandardSU K m,StandardSU K m,StandardSU K (3*m+2),
    inferInstance,inferInstance,inferInstance,inferInstance,D.alignment hG⟩

theorem prepared_clifford_of_residual_a4_from_moments {cutoff : ℕ}
    (remaining : LocalAlmostSimpleRemainingAbove cutoff) (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hno : homogeneousRaySet G=∅)
    (e : K (preparedLibrary G)≃*alternatingGroup (Fin 4)) :
    SatisfiesCliffordCondition (preparedLibrary G) :=
  prepared_clifford_of_framed_tetrahedral_alignment
    (framed_tetrahedral_alignment_supplier_from_moments remaining) G hf hp hm hno e

end
end AdditiveDichotomyRebuild.NativeTetrahedral

