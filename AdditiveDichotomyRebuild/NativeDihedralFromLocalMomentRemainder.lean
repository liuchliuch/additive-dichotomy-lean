import AdditiveDichotomyRebuild.NativeDihedralAlternatingClassification
import AdditiveDichotomyRebuild.NativeFiniteLocalMomentSupportedSocles
import AdditiveDichotomyRebuild.NativeDihedralWireAlternating

/-! The two original dihedral widths use the same remaining finite
fourth-moment theorem as the numerical reduction on the unary lift. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower TensorSquareReduction UnarySymmetryGroups HomogeneousRayReflection
open NativeFiniteFourthMomentAlmostSimple NativeFiniteLocalMomentDegreesWithPairing
open NativeDyadicMomentDegrees SparseDegreeArithmetic NativeExtraspecialOperatorBasis
open NativeMultiplicityMoments SourceFormNormalization NativeResidualAlmostSimple
open NativeBulkMultiplicityRigidity FiniteTowerPreparation Representation
open NativeParityOrthogonalGraph NativeClassTwoOperatorSystemRepresentatives

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem DihedralSectorAfterSocleExclusions.false_of_local_moment_remainder
    {Γ M : Type} [Group Γ] [Fintype Γ] [AddCommGroup M] [Module ℂ M]
    {cutoff : ℕ} (C : LocalAlmostSimpleRemainingAbove cutoff)
    {ρ : Representation ℂ Γ M} (h : DihedralSectorAfterSocleExclusions ρ)
    (hd : ∀ d (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ),
      Representation.Equiv ρ (MultiplicityBellForms.representation A) →
      Odd d ∧ max cutoff finiteMomentSocleCutoff ≤ d)
    (hw : ∀ d (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ),
      Representation.Equiv ρ (MultiplicityBellForms.representation A) →
      BigWireAlternating (sectorImage (matrixUnitHom A))) : False := by
  obtain ⟨d,h₅,A,⟨E⟩,h⟩ := h
  obtain ⟨_,hD⟩ := hd d A E
  have hAlt := hw d A E
  have hcut : cutoff ≤ Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
  have hfin : finiteMomentSocleCutoff ≤ Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
  rcases h with ⟨hm,B,hB⟩ | ⟨hm,s,hs,hSym,_,B,hB⟩
  · let L := A.range
    letI : Fintype L := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
    let σ := L.subtype
    have hM : FiniteMoment.fourthMoment (fun g => (σ g).val) = 2 :=
      (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
        (fun g : L => g.val.val)).symm.trans hm
    exact C.unitary σ Subtype.val_injective hcut (unitaryMoment_bigAlternating_range A hAlt) hM B
      (generalMomentSocleExclusions_of_no_oddSymplectic σ Subtype.val_injective hfin
        (Or.inl hM) B.projectiveGroup hB.oddSymplectic) hB.binaryUnitary
  · letI : Nonempty (Fin d) := index_nonempty s
    let σ := normalizedFormUnitary s
    have hM := image_fourthMoment s
    rw [hs] at hM
    have hM' : FiniteMoment.fourthMoment (fun g => (σ g).val) = 3 := hM.trans hm
    have hlt : FiniteMoment.fourthMoment (fun g => (σ g).val) < 4 := by rw [hM']; norm_num
    obtain ⟨T,_,hPres⟩ := normalized_symmetric_inverse_tensor s hSym hlt
    have hσ := normalizedFormUnitary_injective s
    have hAlt' : BigWireAlternating (sectorImage s.representation) := by
      rw [hs]
      exact hAlt
    exact C.form σ hσ hcut (normalizedForm_bigAlternating s hAlt') hM' T T.ne_zero hPres B
      (generalMomentSocleExclusions_of_no_oddSymplectic σ hσ hfin
        (Or.inr ⟨T,T.ne_zero,hPres,hM'⟩) B.projectiveGroup hB.oddSymplectic) hB.binaryUnitary

/-- There is no separate remaining dihedral classification to supply.
The actual already-processed unitary Weil case uses its own subgroup
argument, and the common remaining form degree is even. -/
theorem no_native_dihedral_of_local_moment_remainder
    {cutoff : ℕ} (C : LocalAlmostSimpleRemainingAbove cutoff)
    {F : Type} [Field F] [Finite F] [CharP F 2] (hF : Nat.card F = 4)
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hp : ¬ SatisfiesProductCondition G)
    (hr : homogeneousRaySet G = ∅) (e : H G ≃* D3Perm) : False := by
  let degreeWidth := 6 * max cutoff finiteMomentSocleCutoff + 8
  let cut := max degreeWidth wireAlternatingCutoff
  let q := preparedDihedralEquiv G e
  apply no_native_dihedral_of_classification_after_socle_exclusions G hf hm hp hr hF e 0 cut
  constructor
  · intro n hn hmod
    letI : Finite (widthGroup (preparedLibrary G) n) := prepared_widthGroup_finite G hf n
    letI : Fintype (widthGroup (preparedLibrary G) n) := Fintype.ofFinite _
    intro i h
    have hWidth := (le_max_left degreeWidth wireAlternatingCutoff).trans hn
    have hWire := (le_max_right degreeWidth wireAlternatingCutoff).trans hn
    have hEven : Even n := ⟨n / 2,by omega⟩
    have h₆ : 6 ≤ n := by dsimp [degreeWidth] at hWidth; omega
    exfalso
    apply h.false_of_local_moment_remainder C
    · intro d A E
      obtain ⟨hOdd,hD⟩ := preparedDihedralLocal_odd_degree_bound G hf hm q (by omega) hEven i A E
      have hN := Nat.lt_two_pow_self (n := n)
      exact ⟨hOdd,by dsimp [degreeWidth] at hWidth; omega⟩
    · intro d A E
      exact preparedDihedralLocal_wireAlternating G hf hm q h₆ hWire hEven i A E
  · intro k hk _
    letI : Finite (widthGroup (preparedLibrary G) (k+k)) := prepared_widthGroup_finite G hf (k+k)
    letI : Fintype (widthGroup (preparedLibrary G) (k+k)) := Fintype.ofFinite _
    intro h
    have hWidth := (le_max_left degreeWidth wireAlternatingCutoff).trans hk
    have hWire := (le_max_right degreeWidth wireAlternatingCutoff).trans hk
    have h₆ : 6 ≤ k+k := by dsimp [degreeWidth] at hWidth; omega
    exfalso
    apply h.false_of_local_moment_remainder C
    · intro d A E
      obtain ⟨hOdd,hD⟩ := preparedDihedralPaired_odd_degree_bound G hf hm q (by omega) 0 A E
      have hN := Nat.lt_two_pow_self (n := k+k)
      exact ⟨hOdd,by dsimp [degreeWidth] at hWidth; omega⟩
    · intro d A E
      exact preparedDihedralPaired_wireAlternating G hf hm q h₆ (by omega) 0 A E

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
