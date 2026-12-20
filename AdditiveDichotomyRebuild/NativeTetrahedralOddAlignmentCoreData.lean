import AdditiveDichotomyRebuild.NativeTetrahedralOddAlignmentAssembly
import AdditiveDichotomyRebuild.NativeTetrahedralPermutationProjection
import AdditiveDichotomyRebuild.NativeTetrahedralCanonicalPermutationModel

/-! Select the actual centerful block and spectator cores and the
centerless tripled core at one common good width. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower Representation
open NativeDihedralSocleExtraction NativeTetrahedral.BlockAlignment
open NativeCyclicChargeNormalizer NativeCyclicWeilFusion
open NativeCanonicalWeilOrbits (StandardSU)
open NativeFiniteLocalMomentDegreesWithPairing NativeBulkMultiplicityRigidity
open NativeFiniteUnaryAlgebraicTetrahedralFrame UnarySymmetryGroups HomogeneousRayReflection
open TensorSquareReduction
open NativeWeilFusionCapacity CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open CFSG.RankThreeCoreUniqueness.Helpers
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- The canonical data and exact ordinary comparison on one original
odd width, including its faithful cover. -/
structure OddTetrahedralCoreMatch (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1)
    (G : GateLibrary) (m : ℕ) where
  canonical : CanonicalTetrahedralOddCore hF w hw m
  actual : TetrahedralResidualConjugacy G (m+1) (StandardSU F m)
  action_eq : actual.canonical=canonical.action

def OddTetrahedralCoreMatch.coverEquiv
    {hF : Nat.card F=4} {w : Fˣ} {hw : w≠1} {G : GateLibrary} {m : ℕ}
    (D : OddTetrahedralCoreMatch hF w hw G m) :
    StandardSU F m ≃* WidthResidual (widthGroup G (m+1)) :=
  MulEquiv.ofBijective D.actual.cover
    ⟨D.actual.cover_injective_of_canonical D.canonical D.action_eq,D.actual.covers⟩

/-- Place the selected ordinary residual matrices back in the original
width group. -/
def OddTetrahedralCoreMatch.originalWidthHom
    {hF : Nat.card F=4} {w : Fˣ} {hw : w≠1} {G : GateLibrary} {m : ℕ}
    (D : OddTetrahedralCoreMatch hF w hw G m) :
    StandardSU F m →* widthGroup G (m+1) :=
  (WidthResidual (widthGroup G (m+1))).subtype.comp D.actual.cover

theorem OddTetrahedralCoreMatch.originalWidthHom_injective
    {hF : Nat.card F=4} {w : Fˣ} {hw : w≠1} {G : GateLibrary} {m : ℕ}
    (D : OddTetrahedralCoreMatch hF w hw G m) : Function.Injective D.originalWidthHom :=
  Subtype.val_injective.comp (D.actual.cover_injective_of_canonical D.canonical D.action_eq)

/-- Preserve the parameters of the actual cover while replacing its
ordinary comparison by the one in the anchored natural coordinates. -/
theorem OddTetrahedralCoreMatch.exists_rebase_from_wire_anchor
    {hF : Nat.card F=4} {w : Fˣ} {hw : w≠1} {G : GateLibrary} {m : ℕ}
    (D : OddTetrahedralCoreMatch hF w hw G m) (hm : 5 ≤ m) (hn : Odd (m+1))
    (E : supportedSumZero (F:=F) (I:=Fin (m+1)) Finset.univ ≃ₗ[F] (Fin m→F))
    (hE : ∀ x y, hermitianDot (unitaryInvolution F 2 1) (E x) (E y) =
      wireSumZeroHermitian m x y) :
    ∃ D' : OddTetrahedralCoreMatch hF w hw G m,
      D'.actual.cover=D.actual.cover ∧ D'.canonical.gramMatrix=D.canonical.gramMatrix ∧
      D'.canonical.evenAction=D.canonical.evenAction ∧
      ∀ x : supportedSumZero (F:=F) (I:=Fin (m+1)) Finset.univ,
        D'.canonical.naturalFrame (Fin.snoc (E x) 0)=x.val := by
  obtain ⟨Q,hOne,hSum,hGram,hAnchor⟩ := exists_odd_natural_frame_from_sum_zero_anchor hF hn E hE
  obtain ⟨C,hC,hR,hρ,D',hD',hMatch⟩ := D.actual.exists_rebased_match
    hm D.canonical D.action_eq Q hOne hSum hGram
  exact ⟨⟨C,D',hMatch⟩,hD',hR,hρ,by simpa only [hC] using hAnchor⟩

/-- These are the three ordinary cores used by block descent. The other
two good widths are the ambient identity inputs for fusion. -/
structure OddTetrahedralAlignmentCoreData
    (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1) (G : GateLibrary) (m : ℕ) where
  minimumRank : 8 ≤ m
  minimumWidth : 20 ≤ m+1
  evenRank : Even m
  centerful : 3∣m
  nativeWidth : ∀ g, G.arity g < (m + 1)
  block : OddTetrahedralCoreMatch hF w hw G m
  spectator : OddTetrahedralCoreMatch hF w hw G (3*m)
  ambient : OddTetrahedralCoreMatch hF w hw G (3*m+2)
  ambientInner :
    let P := widthGroup G ((3*m+2)+1)
    letI : (WidthResidual P).Normal := oddAlignment_widthResidual_normal P
    ∀ x : P, ∃ u : WidthResidual P, MulAut.conj u=MulAut.conjNormal (H:=WidthResidual P) x

theorem OddTetrahedralAlignmentCoreData.ambientCenter
    {hF : Nat.card F=4} {w : Fˣ} {hw : w≠1} {G : GateLibrary} {m : ℕ}
    (D : OddTetrahedralAlignmentCoreData hF w hw G m) :
    Subgroup.center (WidthResidual (widthGroup G ((3*m+2)+1)))=⊥ := by
  have hMin := D.minimumRank
  apply binary_unitary_residual_center_eq_bot (r := 3*m+2) hF (by omega) _ D.ambient.coverEquiv
  apply (Nat.prime_three.coprime_iff_not_dvd.mpr ?_).symm.gcd_eq_one
  rintro ⟨q,hq⟩
  omega

/-- Choose the centerless actual projection and rebase its physical
model so that the projected original permutations act on the literal wires. -/
theorem OddTetrahedralAlignmentCoreData.exists_anchored_ambient
    {hF : Nat.card F=4} {w : Fˣ} {hw : w≠1} {G : GateLibrary} {m : ℕ}
    (D : OddTetrahedralAlignmentCoreData hF w hw G m) (hG : ∀ g, Fixed (G.matrix g)) :
    let s := 3*m
    let n := (s+2)+1
    let P := widthGroup G n
    ∃ A : OddTetrahedralCoreMatch hF w hw G (s+2), A.actual.cover=D.ambient.actual.cover ∧
      ∃ π : P →* WidthResidual P,
        (∀ u : WidthResidual P, π u.val=u) ∧
        (∀ (x : P) (u : WidthResidual P),
          x*u.val*x⁻¹=(π x).val*u.val*((π x).val)⁻¹) ∧
        (∀ p : Equiv.Perm (Fin n),
          project (A.canonical.action (A.coverEquiv.symm (π (physicalWidthPermutation G n p)))) =
            project (physicalPermutationHom n p)) ∧
        ∀ (p : Equiv.Perm (Fin n)) (x : Fin n→F) (i : Fin n),
          oddNaturalAction A.canonical.naturalFrame
            (A.canonical.prefixAction (A.coverEquiv.symm (π (physicalWidthPermutation G n p)))) x i =
            x (p⁻¹ i) := by
  have hMin := D.minimumRank
  let s := 3*m
  let n := (s+2)+1
  have hn : Odd n := by
    obtain ⟨t,ht⟩ := D.evenRank
    exact ⟨3*t+1,by dsimp [n,s]; omega⟩
  have hs : 5 ≤ s := by dsimp [s]; omega
  have hs₃ : 3∣s := dvd_mul_right 3 m
  have hDim : Module.finrank ℂ (FiniteMomentCommutant.commutant (FiniteMomentCommutant.matrixRepresentation
      ((widthGroup G n).subtype.comp (WidthResidual (widthGroup G n)).subtype)))=12 := by
    rw [D.ambient.actual.actual_commutant_finrank,D.ambient.action_eq]
    exact D.ambient.canonical.actionDim
  obtain ⟨π,hπ,_,hπi,hπConj⟩ := exists_tetrahedral_width_projection G (n := n) (by dsimp [n,s]; omega)
    hG hDim D.ambientCenter D.ambientInner
  obtain ⟨E,hE,hEact⟩ := D.ambient.canonical.exists_actual_permutation_coordinates G hs hs₃ hn
    D.spectator.originalWidthHom D.spectator.originalWidthHom_injective D.ambient.coverEquiv π hπ hπi
  obtain ⟨A,hCover,hGram,_,hFrame⟩ := D.ambient.exists_rebase_from_wire_anchor
    (by change 5 ≤ 3*m+2; omega) hn E hE
  have hCoverEq : A.coverEquiv=D.ambient.coverEquiv := by
    apply MulEquiv.ext
    intro g
    exact DFunLike.congr_fun hCover g
  have hPrefix (g : StandardSU F (s+2)) : A.canonical.prefixAction g=D.ambient.canonical.prefixAction g := by
    have hT : conjEquiv A.canonical.gramMatrix A.canonical.gram g =
        conjEquiv D.ambient.canonical.gramMatrix D.ambient.canonical.gram g := by
      apply Subtype.ext
      change A.canonical.gramMatrix*g.val*A.canonical.gramMatrix⁻¹ =
        D.ambient.canonical.gramMatrix*g.val*D.ambient.canonical.gramMatrix⁻¹
      rw [hGram]
    exact congrArg (fun y : SUid (unitaryInvolution F 2 1) (s+2) =>
      (Matrix.GeneralLinearGroup.toLin y.val).toLinearEquiv) hT
  have hA (p : Equiv.Perm (Fin n)) (x : supportedSumZero (F:=F) (I:=Fin n) Finset.univ) :
      A.canonical.prefixAction (A.coverEquiv.symm (π (physicalWidthPermutation G n p))) (E x) =
        E (wirePermutationNatural (s+2) p x) := by
    rw [hCoverEq,hPrefix]
    exact hEact p x
  refine ⟨A,hCover,π,hπ,hπConj,fun p => ?_,fun p x i => ?_⟩
  · exact A.canonical.project_eq_permutation_of_anchor hn E hFrame _ p (hA p)
  · exact anchored_oddNaturalAction_apply hn E A.canonical.naturalFrame A.canonical.ones hFrame
      p (A.canonical.prefixAction (A.coverEquiv.symm (π (physicalWidthPermutation G n p)))) (hA p) x i

private theorem odd_successor_of_even {m : ℕ} (he : Even m) : Odd (m+1) := by
  obtain ⟨j,hj⟩ := he
  exact ⟨j,by omega⟩

private theorem odd_triple {m : ℕ} (h : Odd m) : Odd (3*m) := by
  obtain ⟨j,hj⟩ := h
  exact ⟨3*j+1,by omega⟩

/-- Good widths supply the three actual matched ordinary cores and the
inner action on the ambient one. The local rank is divisible by three. -/
theorem exists_odd_tetrahedral_alignment_core_data {cutoff : ℕ}
    (remaining : LocalAlmostSimpleRemainingAbove cutoff) (hF : Nat.card F=4)
    (w : Fˣ) (hw : w≠1) (a : ℂ) (ha : IsPrimitiveRoot a 3)
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G) (hFin : ∀ n, Finite (widthGroup G n))
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (hno : homogeneousRaySet G=∅)
    (hG : ∀ g, Fixed (G.matrix g))
    (hA : H G≤binaryTetrahedralGroup.map UnarySymmetryGroups.projectivize) :
    ∃ m : ℕ, Nonempty (OddTetrahedralAlignmentCoreData hF w hw G m) := by
  obtain ⟨k,hk₂₀,hk,hmod,hArity,hSelect⟩ := exists_five_odd_weil_widths remaining hF G hf hp hm
    hexact hno hG hA 20
  let m := k-1
  have hmk : m+1=k := by dsimp [m]; omega
  have hm₈ : 8 ≤ m := by omega
  have hone : m%6=0 := by omega
  have hme : Even m := ⟨3*(m/6),by omega⟩
  have hm₃ : 3∣m := ⟨2*(m/6),by omega⟩
  let Good (j : ℕ) : Prop := j+1=k ∨ j+1=3*k ∨ j+1=9*k ∨ j+1=3*k-2 ∨ j+1=9*k-6
  have hWitness (j : ℕ) (hj : Good j) (ht : Good (3*(j+1)-1))
      (hn : Odd (j+1)) [Fintype (widthGroup G (j+1))] :
      ∃ M : ∀ i : Fin 3, OddChargeWeilWitness F G j hn hG (a^i.val),
        Nonempty (ClassifiedSector F (chargeMap G (odd_triple hn) hG 1) (3*(j+1)-1)) := by
    let j₃ := 3*(j+1)-1
    have hj₃ : j₃+1=3*(j+1) := by dsimp [j₃]; omega
    have hOdd₃ : Odd (j₃+1) := (congrArg Odd hj₃).mpr (odd_triple hn)
    letI : Finite (widthGroup G (j₃+1)) := hFin (j₃+1)
    letI : Fintype (widthGroup G (j₃+1)) := Fintype.ofFinite _
    have hPower (i : Fin 3) : (a^i.val)^3=1 := by
      rw [pow_right_comm,ha.pow_eq_one,one_pow]
    obtain ⟨W⟩ := hSelect j₃ ht hOdd₃ 1 (by simp)
    have hTransfer (n : ℕ) (h : n=3*(j+1)) (hOdd : Odd n) :
        ClassifiedSector F (chargeMap G hOdd hG 1) j₃ →
        ClassifiedSector F (chargeMap G (odd_triple hn) hG 1) j₃ := by
      subst n
      exact id
    exact ⟨fun i => (hSelect j hj hn (a^i.val) (hPower i)).some,
      ⟨hTransfer _ hj₃ hOdd₃ W.projectiveCore⟩⟩
  have build (j : ℕ) (hmin : 8≤j) (he : Even j)
      (hj : Good j) (hjt : Good (3*(j+1)-1)) :
      Nonempty (OddTetrahedralCoreMatch hF w hw G j) := by
    let hn := odd_successor_of_even he
    letI : Finite (widthGroup G (j+1)) := hFin (j+1)
    letI : Fintype (widthGroup G (j+1)) := Fintype.ofFinite _
    letI : Finite (widthGroup G (3*(j+1))) := hFin (3*(j+1))
    obtain ⟨M,⟨M₃⟩⟩ := hWitness j hj hjt hn
    obtain ⟨C,D,hD⟩ := exists_canonical_matched_odd_core hF G hmin he hn (odd_triple hn)
      hexact hG a ha M M₃ w hw
    exact ⟨⟨C,D,hD⟩⟩
  have hlocal : Good m := Or.inl hmk
  have hamb : Good (3*m+2) := Or.inr (Or.inl (by omega))
  have hamb₃ : Good (3*((3*m+2)+1)-1) := Or.inr (Or.inr (Or.inl (by omega)))
  have hsp : Good (3*m) := Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  have hsp₃ : Good (3*(3*m+1)-1) := Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  have hlocal₃ : Good (3*(m+1)-1) := Or.inr (Or.inl (by omega))
  have hambEven : Even (3*m+2) := by obtain ⟨q,hq⟩ := hme; exact ⟨3*q+1,by omega⟩
  have hspEven : Even (3*m) := by obtain ⟨q,hq⟩ := hme; exact ⟨3*q,by omega⟩
  obtain ⟨L⟩ := build m hm₈ hme hlocal hlocal₃
  obtain ⟨S⟩ := build (3*m) (by omega) hspEven hsp hsp₃
  obtain ⟨D⟩ := build (3*m+2) (by omega) hambEven hamb hamb₃
  refine ⟨m,⟨⟨hm₈,hmk.symm ▸ hk₂₀,hme,hm₃,fun g => hmk.symm ▸ hArity g,L,S,D,?_⟩⟩⟩
  let j := 3*m+2
  let hn := odd_successor_of_even hambEven
  letI : Finite (widthGroup G (j+1)) := hFin (j+1)
  letI : Fintype (widthGroup G (j+1)) := Fintype.ofFinite _
  letI : Finite (widthGroup G (3*(j+1))) := hFin (3*(j+1))
  obtain ⟨M,⟨M₃⟩⟩ := hWitness j hamb hamb₃ hn
  have hc : Nat.Coprime j 3 := by
    apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    rintro ⟨q,hq⟩
    dsimp [j] at hq
    omega
  exact actual_ambient_inner_from_odd_weil_witnesses hF G (m := j)
    (by change 16 ≤ 3*m+2; omega) hambEven hc
    hn (odd_triple hn) hG a ha M M₃

end
end AdditiveDichotomyRebuild.NativeTetrahedral

