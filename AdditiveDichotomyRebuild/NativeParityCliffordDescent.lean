import AdditiveDichotomyRebuild.NativeParitySpectatorSigns
import AdditiveDichotomyRebuild.NativeParitySignedCliffordGenerators
import AdditiveDichotomyRebuild.NativeParityTranslatedSeed

/-! A local original gate can be tested on its two physical axis
conjugates. The equatorial conjugate is recovered with one spectator
inside a width where a second spectator gives faithful restriction. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower GlobalCommonDiagonal NativeLocalFrameDescent
open NativeParityTranspositionTrace NativeParitySectorWireAction NativeExtraspecialOperatorBasis
open NativeFiniteTowerCliffordAssemblyLocalAlgebras CommonUnaryFrame
open PauliSamplingCoordinates PauliNormalForm TensorFrameReflection
open OneSitePauliAlgebra (pauliZ)
open OneAxisNormalizerMonomial (inFrame_conjTranspose)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem place_siteOperator {k n : ℕ} (p : Placement k n) (i : Fin k) (A : UnaryMatrix) :
    place p (siteOperator i A) = siteOperator (p i) A := by
  rw [siteOperator_eq_place,siteOperator_eq_place,← place_trans]
  rfl

private theorem pull_signed_site_relation {k n : ℕ} (p : Placement k n)
    (i : Fin k) (A : QubitMatrix k) (X : UnaryMatrix) (c : ℂ)
    (h : place p A * siteOperator (p i) X = c • (siteOperator (p i) X * place p A)) :
    A * siteOperator i X = c • (siteOperator i X * A) := by
  apply placementLinear_injective p
  rw [LinearMap.map_smul]
  change place p (A * siteOperator i X) = c • place p (siteOperator i X * A)
  simpa only [place_mul,place_siteOperator] using h

private theorem sitePauli_pow_four {k : ℕ} (i : Fin k) (z : Bool) : (sitePauli z i)^4 = 1 := by
  have hs : (sitePauli z i)^2 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,pow_two]
    cases z
    · exact xPauli_mul_self i
    · exact zPauli_mul_self i
  rw [show (4 : ℕ) = 2*2 from rfl,pow_mul,hs,one_pow]

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
variable [Fact (∀ p : P, p*p=1)] {d : ℕ} {e : Bit}

section
variable (G : GateLibrary) (s : System P (parityLabels (d+1) e))
variable (hParity : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
variable (hA : representedPauli s ≤ parityProjectiveWidthGroup G (d+1) e hParity)
variable (hC : ((representedPauli s).subgroupOf (parityProjectiveWidthGroup G (d+1) e hParity)).Characteristic)
variable (V : UnaryFrame)
variable (hx : ∀ i j : Fin (d+1), i ≠ j → IsSectorPauliMatrix s
  (siteOperator i (frameEquatorialX V) * siteOperator j (frameEquatorialX V)))

omit [Fact (∀ p : P, p*p=1)] in
include hA hC hx in
private theorem equatorial_conjugate_padded_ray (g : Fin G.size)
    (p : Placement (G.arity g) (d+1)) (i : Fin (G.arity g))
    {j : Fin (d+1)} (hj : j ∉ Set.range p) :
    IsSectorPauliMatrix s (place p (G.matrix g * siteOperator i (frameEquatorialX V) *
      (G.matrix g).conjTranspose) * siteOperator j (frameEquatorialX V)) := by
  let X := frameEquatorialX V
  let u : GateApplication G (d+1) := ⟨g,p⟩
  have hne : p i ≠ j := fun he => hj ⟨i,he⟩
  have h := (hx (p i) j hne).placed_gate_conj G hParity hA hC u
  change IsSectorPauliMatrix s (place p (G.matrix g) *
    (siteOperator (p i) X * siteOperator j X) * (place p (G.matrix g)).conjTranspose) at h
  have hcomm := place_commutes_site p (G.matrix g).conjTranspose j hj X
  simp only [place_mul,place_siteOperator] at *
  rw [place_conjTranspose] at h
  simpa only [mul_assoc,← hcomm] using h

variable (hz : ∀ j : Fin (d+1), project (sectorZUnit e j) ∈ representedPauli s)

include hA hC hx hz in
private theorem local_equatorial_conjugate_signs (g : Fin G.size) (hw : G.arity g + 1 < d+1)
    (i j : Fin (G.arity g)) (b : Bool) :
    let T := G.matrix g * siteOperator i (frameEquatorialX V) * (G.matrix g).conjTranspose
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
      T * siteOperator j (physicalFrameAxis V b) =
        c • (siteOperator j (physicalFrameAxis V b) * T) := by
  classical
  let p := Fin.castLEEmb (show G.arity g ≤ d+1 by omega)
  let S := (Finset.univ : Finset (Fin (G.arity g))).map p
  have hS : Set.range p = (S : Set (Fin (d+1))) := by ext j; simp [S]
  have hcard : S.card = G.arity g := by simp [S]
  have hSlt : S.card < (Finset.univ : Finset (Fin (d+1))).card := by
    simpa only [Finset.card_univ,Fintype.card_fin,hcard] using
      (show G.arity g < d+1 by omega)
  obtain ⟨l,_,hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hSlt
  have hlt : (insert l S).card < (Finset.univ : Finset (Fin (d+1))).card := by
    simpa only [Finset.card_univ,Fintype.card_fin,Finset.card_insert_of_notMem hl,hcard] using hw
  obtain ⟨m,_,hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let T := G.matrix g * siteOperator i (frameEquatorialX V) * (G.matrix g).conjTranspose
  have hplace : place p T ∈ localSpace (S : Set (Fin (d+1))) := by
    rw [← hS,localSpace_range_placement]
    exact ⟨T,rfl⟩
  have hl' : l ∉ Set.range p := hS.symm ▸ hl
  have hRay := equatorial_conjugate_padded_ray G s hParity hA hC V hx g p i hl'
  obtain ⟨c,hc,he⟩ := signed_axes_of_paired_sectorRay s V S hl hm hplace hRay hz hx (p j) b
  exact ⟨c,hc,pull_signed_site_relation p j T (physicalFrameAxis V b) c he⟩

end

section
variable (G : GateLibrary) (s : System P (parityLabels (d+1) e))
variable (hParity : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
variable (hA : representedPauli s ≤ parityProjectiveWidthGroup G (d+1) e hParity)
variable (hC : ((representedPauli s).subgroupOf (parityProjectiveWidthGroup G (d+1) e hParity)).Characteristic)
variable (hz : ∀ i : Fin (d+1), project (sectorZUnit e i) ∈ representedPauli s)
variable (V : UnaryFrame) (hV : unaryConj V pauliZ = pauliZ)
variable (hFrame : ∀ t : NativeZIndex G, ∃ q : PauliSamplingCoordinates.Label (nativeZWidth G t),
  ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ inFrame V (nativeZMatrix G t) = (c : ℂ) • pauli q)
variable (hx : ∀ i j : Fin (d+1), i ≠ j → IsSectorPauliMatrix s
  (siteOperator i (frameEquatorialX V) * siteOperator j (frameEquatorialX V)))

include hA hC hz hV hFrame hx in
theorem inFrame_native_clifford_of_sectorPairs (g : Fin G.size)
    (hw : G.arity g + 1 < d+1) : IsCliffordUnitary (inFrame V (G.matrix g)) := by
  let U := inFrame V (G.matrix g)
  have hU : IsUnitary U := inFrame_isUnitary V (G.unitary g)
  let u := toMatrixUnit U hU
  refine ⟨hU,?_⟩
  apply normalizer_of_sites u
  intro i z
  cases z
  · let T := G.matrix g * siteOperator i (frameEquatorialX V) * (G.matrix g).conjTranspose
    have hT : (u * sitePauli false i * u⁻¹).val = inFrame V T := by
      change U * (sitePauli false i).val * U.conjTranspose = inFrame V T
      unfold T
      rw [GlobalCommonDiagonal.inFrame_mul,GlobalCommonDiagonal.inFrame_mul,inFrame_conjTranspose,
        inFrame_siteEquatorialX]
      rfl
    apply pauli_mem_of_signed_site_commutations
    · change (MulAut.conj u (sitePauli false i)) ^ 4 = 1
      rw [← map_pow,sitePauli_pow_four,map_one]
    · intro j b
      obtain ⟨c,hc,he⟩ := local_equatorial_conjugate_signs G s hParity hA hC V hx hz g hw i j b
      change T * siteOperator j (physicalFrameAxis V b) =
        c • (siteOperator j (physicalFrameAxis V b) * T) at he
      refine ⟨c,hc,?_⟩
      rw [hT]
      calc
        _ = inFrame V (T * siteOperator j (physicalFrameAxis V b)) := by
          rw [GlobalCommonDiagonal.inFrame_mul V T,inFrame_physicalFrameAxis V hV j b]
        _ = inFrame V (c • (siteOperator j (physicalFrameAxis V b) * T)) :=
          congrArg (inFrame V) he
        _ = _ := by
          rw [CommonUnaryFrame.inFrame_smul,
            GlobalCommonDiagonal.inFrame_mul V (siteOperator j (physicalFrameAxis V b)) T,
            inFrame_physicalFrameAxis V hV j b]
  · obtain ⟨p,c,hc,he⟩ := hFrame (some ⟨g,i⟩)
    apply (mem_pauliSubgroup_iff _).mpr
    have hc4 : (c : ℂ)^4 = 1 := by rcases hc with rfl | rfl <;> norm_num
    refine ⟨(c : ℂ) * pauliPhase p,fun j => xMask (p j),fun j => zMask (p j),?_,?_⟩
    · rw [mul_pow,hc4,pauliPhase_fourth,one_mul]
    let T := G.matrix g * zPauli i * (G.matrix g).conjTranspose
    have hZ : (u * sitePauli true i * u⁻¹).val = inFrame V T := by
      change U * (sitePauli true i).val * U.conjTranspose = _
      unfold T
      rw [GlobalCommonDiagonal.inFrame_mul,GlobalCommonDiagonal.inFrame_mul,inFrame_conjTranspose,
        inFrame_zPauli_of_unary_Z V hV]
      rfl
    change inFrame V T = (c : ℂ) • pauli (n := G.arity g) p at he
    rw [hZ]
    simpa only [pauli_normal,normalMatrix_smul] using he

end

/-- A sector with all physical Z rays determines a common diagonal
Clifford frame or computational monomiality of the original library. -/
theorem computational_monomial_or_diagonal_clifford_of_sectorZ
    (G : GateLibrary) (s : System P (parityLabels (d+1) e))
    (hParity : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (hA : representedPauli s ≤ parityProjectiveWidthGroup G (d+1) e hParity)
    (hC : ((representedPauli s).subgroupOf (parityProjectiveWidthGroup G (d+1) e hParity)).Characteristic)
    (hz : ∀ i : Fin (d+1), project (sectorZUnit e i) ∈ representedPauli s)
    (harity : ∀ g : Fin G.size, G.arity g + 1 < d+1)
    (hwidth : ∀ t u : NativeZIndex G, nativeZWidth G t + nativeZWidth G u < d+1) :
    (∀ g, IsMonomialUnitary (G.matrix g)) ∨
      ∃ V : UnaryFrame, CommonUnaryFrame.IsDiagonal V.matrix ∧
        ∀ g, IsCliffordUnitary (inFrame V (G.matrix g)) := by
  classical
  by_cases hm : ∀ g, IsMonomialUnitary (G.matrix g)
  · exact Or.inl hm
  have h := common_frame_of_nativeZ_sectorPaulis G s hParity hA hC hz hwidth
  rcases h with hD | hP
  · exact (hm (nativeZ_diagonal_implies_computational_monomial G hD)).elim
  obtain ⟨V,hDiag,hV,hFrame⟩ := exists_Z_aligned_nativePauli_frame G hP
  have hn (g : Fin G.size) : G.arity g < d+1 := by have := harity g; omega
  obtain ⟨g,j,p,q,c,i₀,j₀,hc,_,hi,hj,_,hEq⟩ :=
    exists_translated_nativeZ_seed_of_not_computational_monomial G hm V hV hFrame hn
  have hAop : IsSectorPauliMatrix s (place p (nativeZMatrix G (some ⟨g,j⟩))) :=
    nativeZMatrix_sectorPauli G s hParity hA hC hz (some ⟨g,j⟩) p
  have hPair : ∀ i j : Fin (d+1), i ≠ j → IsSectorPauliMatrix s
      (siteOperator i (frameEquatorialX V) * siteOperator j (frameEquatorialX V)) :=
    equatorial_pairs_of_framed_translated_ray V G hV hParity hA hC hz hAop q hc hEq i₀ j₀ hi hj
  exact Or.inr ⟨V,hDiag,fun a =>
    inFrame_native_clifford_of_sectorPairs G s hParity hA hC hz V hV hFrame hPair a (harity a)⟩

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
