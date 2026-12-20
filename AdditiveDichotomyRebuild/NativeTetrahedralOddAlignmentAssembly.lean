import AdditiveDichotomyRebuild.NativeTetrahedralOddCanonicalPhysical
import AdditiveDichotomyRebuild.NativeTetrahedralOddCanonicalModel
import AdditiveDichotomyRebuild.NativeTetrahedralOddNaturalRebase
import AdditiveDichotomyRebuild.NativeTetrahedralCoreInnerAction
import AdditiveDichotomyRebuild.NativeFiniteTowerActualA4Reduction

/-! The actual odd physical canonical matches supply the residual
range and the native normalizer parts of tetrahedral block descent. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower Representation Matrix
open NativeDihedralSocleExtraction NativeWeilFusionCapacity
open NativeCyclicWeilFusion NativeCyclicChargeNormalizer
open NativeFiniteTowerActualA4Reduction NativeTetrahedral.BlockAlignment
open NativeExtraspecialOperatorBasis NativeFlowPlacementFamily
open NativeFiniteTowerCliffordAssemblyLocalAlgebras FiniteMomentCommutant
open NativePauliNormalizerTrace NativeExtraspecialPauliFrameProjective
open NativeCanonicalWeilOrbits NativeCanonicalPauliFrame
open NativeCanonicalWeilCenter NativeCanonicalWeilTypes
open NativeFiniteLocalMomentDegreesWithPairing NativeBellCharacterBridge
open UnarySymmetryGroups TensorSquareReduction HomogeneousRayReflection
open NativeFrameTowerTransport NativeFrameSymmetryReflection FiniteTowerPreparation
open NativeFiniteUnaryAlgebraicTetrahedralFrame NativeBulkMultiplicityRigidity
open NativeCyclicChargeNormalizer SparseDensityLimits SparseWidthSeparation Filter
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open CFSG.ClassicalGroups.UnitaryFlag
open CFSG.RankThreeCoreUniqueness.Helpers
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- An exact ordinary comparison onto the original terminal group. -/
structure TetrahedralResidualConjugacy (G : GateLibrary) (n : ℕ)
    (J : Type) [Group J] where
  cover : J →* WidthResidual (widthGroup G n)
  covers : Function.Surjective cover
  canonical : J →* AmbientGroup n
  coordinate : AmbientGroup n
  coordinateUnitary : GateSemantics.IsUnitary coordinate.val
  compares : ∀ g, conjugationHom coordinate (cover g).val.val = canonical g

theorem TetrahedralResidualConjugacy.ordinary (G : GateLibrary) {m : ℕ} (hn : Odd (m+1))
    (hG : ∀ g, Fixed (G.matrix g)) {J : Type} [Group J]
    (u : J →* WidthResidual (widthGroup G (m+1))) (hu : Function.Surjective u)
    (ρ : J →* AmbientGroup m) (W : AmbientGroup (m+1))
    (hρ : ∀ g, Commute (cubicChargeUnit m) (ρ g))
    (hQ : ∀ g, GateSemantics.IsUnitary ((conjugatedPlacedCore ρ W) g).val)
    (w : ℂ) (hw : IsPrimitiveRoot w 3)
    (h : ∀ i : Fin 3, Nonempty (Representation.Equiv
      ((oddChargeRepresentation G hn hG (w^i.val)).comp
        ((WidthResidual (widthGroup G (m+1))).subtype.comp u))
      (actualCubicChargeAction ρ hρ (w^i.val)))) :
    Nonempty (TetrahedralResidualConjugacy G (m+1) J) := by
  obtain ⟨C,hC,hComp⟩ := exists_unitary_oddCanonicalPhysical_match G hn hG
    ((WidthResidual (widthGroup G (m+1))).subtype.comp u) ρ W hρ hQ w hw h
  exact ⟨⟨u,hu,conjugatedPlacedCore ρ W,C,hC,hComp⟩⟩

/-- Choose the cover parameters so the target is exactly the
specified canonical action, with no automorphism left in its formula. -/
theorem exists_residual_conjugacy_of_odd_weil_witnesses
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hF : Nat.card F = 4) (G : GateLibrary) {m : ℕ} (hm : 8 ≤ m) (he : Even m)
    (hn : Odd (m+1)) (ht : Odd (3*(m+1)))
    (hexact : HasExactUnaryCharacters G) (hG : ∀ g, Fixed (G.matrix g))
    [Fintype (widthGroup G (m+1))] [Finite (widthGroup G (3*(m+1)))]
    (a : ℂ) (ha : IsPrimitiveRoot a 3)
    (M : ∀ i : Fin 3, OddChargeWeilWitness F G m hn hG (a^i.val))
    (M₃ : ClassifiedSector F (chargeMap G ht hG 1) (3*(m+1)-1))
    (w : Fˣ) (hw : w≠1) (R : GL (Fin m) F)
    (hR : conjTr (unitaryInvolution F 2 1) R.val*R.val=antidiag m)
    (ρ : StandardSU F m →* AmbientGroup m)
    (hρ : ∀ g, Commute (cubicChargeUnit m) (ρ g))
    (hρU : FiniteMomentCommutant.IsUnitary ρ)
    (hAct : ∀ g, RealizesAction (standardSystem m) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g))
    (W : AmbientGroup (m+1))
    (hW : ∀ g, GateSemantics.IsUnitary ((conjugatedPlacedCore ρ W) g).val) :
    ∃ D : TetrahedralResidualConjugacy G (m+1) (StandardSU F m),
      D.canonical=conjugatedPlacedCore ρ W := by
  have hCoprime : Nat.gcd (3*(m+1)-1) 3=1 := by
    apply (Nat.prime_three.coprime_iff_not_dvd.mpr ?_).symm.gcd_eq_one
    rintro ⟨q,hq⟩
    omega
  let S (i : Fin 3) : ClassifiedSector F (chargeMap G hn hG (a^i.val)) ((m+1)-1) :=
    (M i).projectiveCore
  obtain ⟨E,hE⟩ := common_oddCharge_residual_graph hF G (by omega) hn
    (by simpa only [Nat.add_sub_cancel] using he) ht hCoprime hG a ha S M₃
  obtain ⟨u₀,hu₀,_⟩ := exists_oddCharge_ordinary_cover hF G (by omega) hn
    (by simpa only [Nat.add_sub_cancel] using he) hG a ha S E hE
  let u : StandardSU F m →* WidthResidual (widthGroup G (m+1)) :=
    u₀
  have hu : Function.Surjective u := hu₀
  obtain ⟨β,h⟩ := oddCharge_simultaneous_canonical_match_all_ranks hF G he hn hexact hG a ha
    M u hu w hw R hR ρ hρ hρU hAct
  let v := u.comp β.symm.toMonoidHom
  have h' (i : Fin 3) : Nonempty (Representation.Equiv
      ((oddChargeRepresentation G hn hG (a^i.val)).comp
        ((WidthResidual (widthGroup G (m+1))).subtype.comp v))
      (actualCubicChargeAction ρ hρ (a^i.val))) := by
    obtain ⟨e⟩ := h i
    refine ⟨Representation.Equiv.mk e.toLinearEquiv (fun g => ?_)⟩
    have heq := e.toIntertwiningMap.isIntertwining' (β.symm g)
    change e.toLinearEquiv.toLinearMap.comp
      (oddChargeRepresentation G hn hG (a^i.val) ((u (β.symm g)).val)) =
      (actualCubicChargeAction ρ hρ (a^i.val) (β (β.symm g))).comp e.toLinearEquiv.toLinearMap at heq
    rw [β.apply_symm_apply] at heq
    exact heq
  obtain ⟨C,hC,hComp⟩ := exists_unitary_oddCanonicalPhysical_match G hn hG
    ((WidthResidual (widthGroup G (m+1))).subtype.comp v) ρ W hρ hW a ha h'
  exact ⟨⟨v,hu.comp β.symm.surjective,conjugatedPlacedCore ρ W,C,hC,hComp⟩,rfl⟩

/-- Build the canonical odd model and match the original residual to
its ordinary physical action. -/
theorem exists_canonical_matched_odd_core
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hF : Nat.card F=4) (G : GateLibrary) {m : ℕ} (hm : 8 ≤ m) (he : Even m)
    (hn : Odd (m+1)) (ht : Odd (3*(m+1)))
    (hexact : HasExactUnaryCharacters G) (hG : ∀ g, Fixed (G.matrix g))
    [Fintype (widthGroup G (m+1))] [Finite (widthGroup G (3*(m+1)))]
    (a : ℂ) (ha : IsPrimitiveRoot a 3)
    (M : ∀ i : Fin 3, OddChargeWeilWitness F G m hn hG (a^i.val))
    (M₃ : ClassifiedSector F (chargeMap G ht hG 1) (3*(m+1)-1))
    (w : Fˣ) (hw : w≠1) :
    ∃ C : CanonicalTetrahedralOddCore hF w hw m,
      ∃ D : TetrahedralResidualConjugacy G (m+1) (StandardSU F m),
        D.canonical=C.action := by
  obtain ⟨C⟩ := exists_canonical_tetrahedral_odd_core hF w hw hm he hn
  exact ⟨C,exists_residual_conjugacy_of_odd_weil_witnesses hF G hm he hn ht hexact hG a ha M M₃
    w hw C.gramMatrix C.gram C.evenAction C.evenCubic C.evenUnitary C.evenPauli
    (Unitary.toUnits C.physicalFrame) C.actionUnitary⟩

/-- The ordinary matched cover is injective, including at the
centerful spectator and block ranks. -/
theorem TetrahedralResidualConjugacy.cover_injective_of_canonical
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {hF : Nat.card F=4} {G : GateLibrary} {w : Fˣ} {hw : w≠1} {m : ℕ}
    (C : CanonicalTetrahedralOddCore hF w hw m)
    (D : TetrahedralResidualConjugacy G (m+1) (StandardSU F m))
    (hD : D.canonical=C.action) : Function.Injective D.cover := by
  intro g j h
  apply C.action_injective
  rw [←hD,←D.compares,←D.compares,h]

/-- Rebasing the canonical core uses the identical source residual
cover and transports the actual physical comparison operator. -/
theorem TetrahedralResidualConjugacy.exists_rebased_match
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {hF : Nat.card F=4} {G : GateLibrary} {w : Fˣ} {hw : w≠1} {m : ℕ} (hm : 5 ≤ m)
    (C : CanonicalTetrahedralOddCore hF w hw m)
    (D : TetrahedralResidualConjugacy G (m+1) (StandardSU F m))
    (hD : D.canonical=C.action)
    (Q : (Fin (m+1)→F) ≃ₗ[F] (Fin (m+1)→F))
    (hOne : Q (Pi.single (Fin.last m) 1)=(fun _ => 1))
    (hSum : ∀ x, wireSum (Q x)=x (Fin.last m))
    (hGram : ∀ x y, gramForm (fourField hF) (1 : Matrix (Fin (m+1)) (Fin (m+1)) F)
        (Q x) (Q y)=gramForm (fourField hF) 1 x y) :
    ∃ C' : CanonicalTetrahedralOddCore hF w hw m,
      C'.naturalFrame=Q ∧ C'.gramMatrix=C.gramMatrix ∧ C'.evenAction=C.evenAction ∧
      ∃ D' : TetrahedralResidualConjugacy G (m+1) (StandardSU F m),
        D'.cover=D.cover ∧ D'.canonical=C'.action := by
  obtain ⟨C',hQ,hR,hρ,U,hU,hC⟩ := C.exists_rebase hm Q hOne hSum hGram
  have hUnit : GateSemantics.IsUnitary (U*D.coordinate).val :=
    (unitarySubgroup (m+1)).mul_mem hU D.coordinateUnitary
  let D' : TetrahedralResidualConjugacy G (m+1) (StandardSU F m) :=
    ⟨D.cover,D.covers,C'.action,U*D.coordinate,hUnit,fun g => by
      have h : conjugationHom (U*D.coordinate) (D.cover g).val.val =
          conjugationHom U (conjugationHom D.coordinate (D.cover g).val.val) := by
        change U*D.coordinate*(D.cover g).val.val*(U*D.coordinate)⁻¹ =
          U*(D.coordinate*(D.cover g).val.val*D.coordinate⁻¹)*U⁻¹
        group
      rw [h,D.compares,hD,hC]⟩
  exact ⟨C',hQ,hR,hρ,D',rfl,rfl⟩

theorem oddAlignment_widthResidual_normal (P : Type) [Group P] : (WidthResidual P).Normal := by
  rw [widthResidual_eq_perfectResidual]
  letI : (perfectResidual P).Characteristic := perfectResidual_characteristic
  infer_instance

/-- At the actual centerless ambient width the nonreal original
charge determines the inner action of every physical gate and permutation. -/
theorem actual_ambient_inner_from_odd_weil_witnesses
    {F : Type} [Field F] [Finite F] [CharP F 2]
    (hF : Nat.card F=4) (G : GateLibrary) {m : ℕ} (hm : 16 ≤ m) (he : Even m)
    (hc : Nat.Coprime m 3) (hn : Odd (m+1)) (ht : Odd (3*(m+1)))
    (hG : ∀ g, Fixed (G.matrix g))
    [Fintype (widthGroup G (m+1))] [Finite (widthGroup G (3*(m+1)))]
    (a : ℂ) (ha : IsPrimitiveRoot a 3)
    (M : ∀ i : Fin 3, OddChargeWeilWitness F G m hn hG (a^i.val))
    (M₃ : ClassifiedSector F (chargeMap G ht hG 1) (3*(m+1)-1)) :
    letI : (WidthResidual (widthGroup G (m+1))).Normal := oddAlignment_widthResidual_normal _
    ∀ x : widthGroup G (m+1), ∃ u : WidthResidual (widthGroup G (m+1)),
      MulAut.conj u = MulAut.conjNormal (H := WidthResidual (widthGroup G (m+1))) x := by
  letI : (WidthResidual (widthGroup G (m+1))).Normal := oddAlignment_widthResidual_normal _
  have hTriple : Nat.gcd (3*(m+1)-1) 3=1 := by
    apply (Nat.prime_three.coprime_iff_not_dvd.mpr ?_).symm.gcd_eq_one
    rintro ⟨q,hq⟩
    omega
  let S (i : Fin 3) : ClassifiedSector F (chargeMap G hn hG (a^i.val)) ((m+1)-1) :=
    (M i).projectiveCore
  have he' : Even ((m+1)-1) := by simpa only [Nat.add_sub_cancel] using he
  have hc' : Nat.gcd ((m+1)-1) 3=1 := by simpa only [Nat.add_sub_cancel] using hc.gcd_eq_one
  obtain ⟨E,hE⟩ := common_oddCharge_residual_graph hF G (by omega) hn he' ht hTriple hG a ha S M₃
  obtain ⟨u,hu⟩ := exists_oddCharge_ordinary_equiv_of_centerless
    hF G (by omega) hn he' hc' hG a ha S E hE
  have ha₁ : a^(1:Fin 3).val ≠ 1 := by
    simpa using (show a≠1 from fun h => by
      have ht := ha.pow_eq_one_iff_dvd 1
      have hpow : a^1=1 := by simpa using h
      have hd := ht.mp hpow
      omega)
  obtain ⟨hTwo,⟨W⟩⟩ := (M 1).nonidentity ha₁
  exact oddCharge_ambient_residual_inner_of_coprime hF hm hc _ W hTwo (M 1).projectiveCore
    u (E 1) (hu 1)

/-- Translate the actual inner action through the same ordinary
physical conjugacy. The implementer belongs to the canonical core. -/
theorem TetrahedralResidualConjugacy.native_normalizer
    {G : GateLibrary} {n : ℕ} {J : Type} [Group J] (D : TetrahedralResidualConjugacy G n J)
    [hN : (WidthResidual (widthGroup G n)).Normal]
    (hInner : ∀ x : widthGroup G n, ∃ b : WidthResidual (widthGroup G n),
      MulAut.conj b = MulAut.conjNormal (H := WidthResidual (widthGroup G n)) x)
    (a : GateApplication G n) :
    ∃ w : J, ∀ g : J,
      conjugationHom (conjugationHom D.coordinate (nativeGateUnit a)) (D.canonical g) =
        conjugationHom (D.canonical w) (D.canonical g) := by
  let x : widthGroup G n := ⟨nativeGateUnit a,nativeGateUnit_mem_widthGroup a⟩
  obtain ⟨b,hb⟩ := hInner x
  obtain ⟨w,rfl⟩ := D.covers b
  refine ⟨w,fun g => ?_⟩
  have h := DFunLike.congr_fun hb (D.cover g)
  have he := congrArg (fun y : WidthResidual (widthGroup G n) =>
    conjugationHom D.coordinate y.val.val) h
  change conjugationHom D.coordinate ((D.cover w).val.val*(D.cover g).val.val*(D.cover w).val.val⁻¹) =
    conjugationHom D.coordinate (nativeGateUnit a*(D.cover g).val.val*(nativeGateUnit a)⁻¹) at he
  change (conjugationHom D.coordinate (nativeGateUnit a))*D.canonical g*
    (conjugationHom D.coordinate (nativeGateUnit a))⁻¹ =
      D.canonical w*D.canonical g*(D.canonical w)⁻¹
  simpa only [map_mul,map_inv,D.compares] using he.symm

private theorem finrank_commutant_of_conjugacy
    {J : Type} [Group J] {n : ℕ} (u v : J →* AmbientGroup n) (C : AmbientGroup n)
    (hC : ∀ g, conjugationHom C (u g) = v g) :
    Module.finrank ℂ (commutant (matrixRepresentation u)) =
      Module.finrank ℂ (commutant (matrixRepresentation v)) := by
  let L := (Matrix.GeneralLinearGroup.toLin C).toLinearEquiv
  apply commutant_finrank_eq_of_equiv _ _
  refine Representation.Equiv.mk L (fun g => ?_)
  have he : C*u g=v g*C := by
    have h : C*u g*C⁻¹=v g := hC g
    rw [←h,inv_mul_cancel_right]
  have h := congrArg (fun A : AmbientGroup n => Matrix.toLinAlgEquiv' A.val) he
  change Matrix.toLinAlgEquiv' C.val * Matrix.toLinAlgEquiv' (u g).val =
    Matrix.toLinAlgEquiv' (v g).val * Matrix.toLinAlgEquiv' C.val
  simpa only [Units.val_mul,map_mul] using h

/-- The comparison also computes the commutant of the source actual
terminal group, with no choice of parameters in its statement. -/
theorem TetrahedralResidualConjugacy.actual_commutant_finrank
    {G : GateLibrary} {n : ℕ} {J : Type} [Group J] (D : TetrahedralResidualConjugacy G n J) :
    Module.finrank ℂ (commutant (matrixRepresentation
      ((widthGroup G n).subtype.comp (WidthResidual (widthGroup G n)).subtype))) =
      Module.finrank ℂ (commutant (matrixRepresentation D.canonical)) := by
  let N := (widthGroup G n).subtype.comp (WidthResidual (widthGroup G n)).subtype
  have h : commutant (matrixRepresentation N) = commutant (matrixRepresentation (N.comp D.cover)) := by
    ext T
    simp only [mem_commutant_iff]
    constructor
    · exact fun h g => h (D.cover g)
    · intro h g
      obtain ⟨x,rfl⟩ := D.covers g
      exact h x
  rw [h]
  exact finrank_commutant_of_conjugacy (N.comp D.cover) D.canonical D.coordinate D.compares

/-- The block comparison from the natural (F_4) support problem
provides the remaining data of the exact physical alignment. -/
theorem tetrahedral_alignment_of_ordinary_matches
    (G : GateLibrary) {k : ℕ} (hk : 4≤k) (hwidth : ∀ g, G.arity g < 3*k)
    (p : Placement 3 (3*k)) {L J : Type} [Group L] [Group J]
    (S : TetrahedralResidualConjugacy G k L) (D : TetrahedralResidualConjugacy G (3*k) J)
    (hU : FiniteMomentCommutant.IsUnitary S.canonical)
    (hFixedS : ∀ g, Fixed (matrixValue S.canonical g))
    (hFixedD : ∀ g, Fixed (matrixValue D.canonical g))
    (hDimS : Module.finrank ℂ (commutant (matrixRepresentation S.canonical))=12)
    (hDimD : Module.finrank ℂ (commutant (matrixRepresentation D.canonical))=12)
    (hCliffD : ∀ g, IsCliffordUnitary (matrixValue D.canonical g))
    [(WidthResidual (widthGroup G (3*k))).Normal]
    (hInner : ∀ x : widthGroup G (3*k), ∃ b : WidthResidual (widthGroup G (3*k)),
      MulAut.conj b = MulAut.conjNormal (H := WidthResidual (widthGroup G (3*k))) x)
    (hAlign : ∀ (T : Finset (Fin (3*k))) (hT : T.card=k) (g : L), ∃ h : L,
      project (conjugationHom D.coordinate (placementUnitHom (supportPlacement T)
        ((hT.symm ▸ ((widthGroup G k).subtype.comp
          ((WidthResidual (widthGroup G k)).subtype.comp S.cover))) g))) =
        project (placementUnitHom (supportPlacement T) ((hT.symm ▸ S.canonical) h))) :
    Nonempty (TetrahedralWeilAlignment G k L L J) := by
  let u := (widthGroup G k).subtype.comp ((WidthResidual (widthGroup G k)).subtype.comp S.cover)
  have hc : toMatrixUnit D.coordinate.val D.coordinateUnitary = D.coordinate := Units.ext rfl
  refine ⟨⟨hk,hwidth,p,D.coordinate.val,D.coordinateUnitary,D.canonical,hFixedD,hDimD,hCliffD,
    u,S.canonical,fun g => (S.cover g).val.property,hU,hFixedS,?_,hDimS,?_,?_⟩⟩
  · exact (finrank_commutant_of_conjugacy u S.canonical S.coordinate S.compares).trans hDimS
  · intro T hT g
    simpa only [hc] using hAlign T hT g
  · intro a
    obtain ⟨w,hw⟩ := D.native_normalizer hInner a
    exact ⟨w,fun g => by simpa only [hc] using congrArg project (hw g)⟩

/-- A single actual block width works for every width required by
the tetrahedral construction. -/
theorem exists_five_odd_weil_widths
    {F : Type} [Field F] [Finite F] {cutoff : ℕ}
    (remaining : LocalAlmostSimpleRemainingAbove cutoff) (hF : Nat.card F=4)
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (hno : homogeneousRaySet G=∅)
    (hG : ∀ g, Fixed (G.matrix g)) (hA : H G≤binaryTetrahedralGroup.map UnarySymmetryGroups.projectivize)
    (R : ℕ) :
    ∃ k : ℕ, R≤k ∧ 9≤k ∧ k%6=1 ∧ (∀ g, G.arity g<k) ∧
      ∀ m : ℕ, m+1=k ∨ m+1=3*k ∨ m+1=9*k ∨ m+1=3*k-2 ∨ m+1=9*k-6 →
        ∀ (hn : Odd (m+1)) [Fintype (widthGroup G (m+1))] (ζ : ℂ), ζ^3=1 →
          Nonempty (OddChargeWeilWitness F G m hn hG ζ) := by
  obtain ⟨hDensity,hW⟩ := eventually_oddCharge_weil_witnesses G remaining hF hf hp hm hexact hno hG hA
  obtain ⟨N,hN⟩ := eventually_atTop.mp hW
  let B := Finset.univ.sup G.arity
  obtain ⟨k,hk,hmod,_,_,h₁,h₂,h₃,h₄,h₅⟩ := exists_tetrahedral_good_centerful_widths
    (cyclicDegreeExceptions ∅) hDensity (max R (max 9 (max (N+7) (B+1))))
  have hR : R≤k := (le_max_left _ _).trans hk
  have hk9 : 9≤k := ((le_max_left _ _).trans (le_max_right R _)).trans hk
  have hkN : N+7≤k := by
    exact ((le_max_left _ _).trans ((le_max_right 9 _).trans (le_max_right R _))).trans hk
  have hkB : B+1≤k := by
    exact ((le_max_right _ _).trans ((le_max_right 9 _).trans (le_max_right R _))).trans hk
  have hArit (g : Fin G.size) : G.arity g<k := by
    have h := Finset.le_sup (f := G.arity) (Finset.mem_univ g)
    change G.arity g≤B at h
    omega
  refine ⟨k,hR,hk9,hmod,hArit,?_⟩
  intro m hwidth hn _ ζ hζ
  have hcut : N ≤ m := by rcases hwidth with h | h | h | h | h <;> omega
  have he : Even m := by
    obtain ⟨t,ht⟩ := hn
    exact ⟨t,by omega⟩
  have hgood : m ∉ cyclicDegreeExceptions ∅ := by
    rcases hwidth with h | h | h | h | h
    · rwa [show m=k-1 by omega]
    · rwa [show m=3*k-1 by omega]
    · rwa [show m=9*k-1 by omega]
    · rwa [show m=3*k-3 by omega]
    · rwa [show m=9*k-7 by omega]
  exact hN m hcut he hgood hn ζ hζ

/-- The framed alignment constructor receives the projective upper
containment provided by the actual algebraic tetrahedral frame. -/
def FramedTetrahedralAlignmentSupplier : Prop :=
  ∀ (G : GateLibrary), AllWidthsProjectivelyFinite G → (∀ n, Finite (widthGroup G n)) →
    ¬ SatisfiesProductCondition G → ¬ SatisfiesMonomialCondition G →
    HasExactUnaryCharacters G → homogeneousRaySet G=∅ → (∀ g, Fixed (G.matrix g)) →
    H G≤binaryTetrahedralGroup.map UnarySymmetryGroups.projectivize →
    ∃ k : ℕ, ∃ (L K J : Type) (_ : Group L) (_ : Group K) (_ : Group J) (_ : Group.IsPerfect J),
      Nonempty (TetrahedralWeilAlignment G k L K J)

theorem prepared_clifford_of_framed_tetrahedral_alignment
    (supplier : FramedTetrahedralAlignmentSupplier) (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hno : homogeneousRaySet G=∅)
    (e : K (preparedLibrary G)≃*alternatingGroup (Fin 4)) :
    SatisfiesCliffordCondition (preparedLibrary G) := by
  let I := preparedLibrary G
  let hfI := preparedFinite G hf
  let hmI := preparedNonmonomial G hm
  let heI := preparedLibrary_hasExactUnaryCharacters G
  have hpI : ¬ SatisfiesProductCondition I := fun h => hp
    ((TensorProductReflection.satisfiesProductCondition_tensorSquareLibrary_iff G).mp
      ((NativePhaseReflection.satisfiesProductCondition_normalizedLibrary_iff _).mp h))
  have hnoI : homogeneousRaySet I=∅ := (homogeneousRaySet_preparedLibrary G).trans hno
  obtain ⟨V,hV,hG,hProj⟩ := exists_algebraic_tetrahedral_frame_image_of_residual I hfI hmI heI e
  let J := frameLibrary I V hV
  have hFJ (n : ℕ) : Finite (widthGroup J n) := by
    change Finite (widthGroup (frameLibrary I V hV) n)
    rw [frameLibrary_widthGroup]
    letI : Finite (widthGroup I n) := prepared_widthGroup_finite G hf n
    let f := frameConjugation V n
    let q : widthGroup I n → (widthGroup I n).map f := fun g => ⟨f g,⟨g,g.property,rfl⟩⟩
    apply Finite.of_surjective q
    rintro ⟨y,g,hg,hy⟩
    exact ⟨⟨g,hg⟩,Subtype.ext hy⟩
  obtain ⟨k,L,K₀,J₀,hL,hK₀,hJ₀,hPerfect,⟨D⟩⟩ :=
    supplier J (frameLibrary_allWidthsProjectivelyFinite hV hfI) hFJ
      (fun h => hpI (product_of_frameLibrary I V hV h))
      (fun h => hmI (monomial_of_frameLibrary I V hV h))
      (hasExactUnaryCharacters_frameLibrary I V hV heI)
      (homogeneousRaySet_frameLibrary_eq_empty I V hV hnoI) hG hProj
  letI := hL
  letI := hK₀
  letI := hJ₀
  letI := hPerfect
  exact clifford_of_frameLibrary I V hV (clifford_of_tetrahedral_weil_alignment hG D)

end
end AdditiveDichotomyRebuild.NativeTetrahedral
