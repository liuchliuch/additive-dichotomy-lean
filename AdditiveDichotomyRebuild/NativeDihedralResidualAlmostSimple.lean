import AdditiveDichotomyRebuild.NativeDihedralPrimeCoreExclusion
import AdditiveDichotomyRebuild.NativeResidualAlmostSimpleRestriction

/-! For an arbitrary sector dimension, central prime cores and the
actual fourth moment force a simple socle. The alternatives on the
actual dihedral sectors then reduce to almost-simple groups. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower TensorSquareReduction
open FiniteTowerPreparation Representation
open NativeCharacteristicPCore NativeCentralFittingResidual NativeCentralFittingResidualSocle
open NativeSocleSimpleFactors NativeSocleSimpleFactorsProduct
open NativePrimitiveNormalRestrictionPreimage NativeNormalPRestrictionIsotypic
open NativeNormalPRestrictionCoordinates FiniteMomentCommutant
open NativeResidualMultiTensorCoordinates NativeResidualMultiTensorCoordinatesAmbient
open NativeResidualMultiTensorCoordinatesObstruction NativeResidualAlmostSimple
open NativePermutedTensorObstructionFinite

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
attribute [local instance] Classical.propDecidable

section General

variable {Γ ι : Type*} [Group Γ] [Fintype Γ] [Fintype ι] [DecidableEq ι]

/-- The almost-simple realization with the irreducible action on the
full preimage of its actual socle. -/
structure AlmostSimpleMomentImage (ρ : Γ →* Matrix.unitaryGroup ι ℂ) where
  projectiveGroup : AlmostSimpleData (Γ ⧸ Subgroup.center Γ)
  irreducible : IsIrreducible (restriction ρ (fullPreimage projectiveGroup.simpleSubgroup))

private theorem almostSimpleMomentImage_of_central_cores
    (ρ : Γ →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι) (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hcores : ∀ p : ℕ, p.Prime → pCore p Γ ≤ Subgroup.center Γ)
    (hIrred : ∀ (T : Subgroup (Γ ⧸ Subgroup.center Γ)) [T.Normal],
      ¬ IsMulCommutative T → IsIrreducible (restriction ρ (fullPreimage T)))
    (hTensor : ∀ (T : Subgroup (Γ ⧸ Subgroup.center Γ)) [T.Normal],
      CommonFactorCoordinateData (MultiplicityBellForms.representation ρ) T → Subsingleton (Factor T)) :
    Nonempty (AlmostSimpleMomentImage ρ) := by
  let : Nontrivial (Γ ⧸ Subgroup.center Γ) := projective_nontrivial_of_small_moment ρ hd hM
  have hR := residual_of_central_prime_cores hcores
  obtain ⟨T, hT, hne, hmin, _, hnonab⟩ := hR.2.2.2.2
  let : T.Normal := hT
  have hminimal : MinimalNormal T := ⟨hT, hne, hmin⟩
  let : IsIrreducible (restriction ρ (fullPreimage T)) := hIrred T hnonab
  let σ := MultiplicityBellForms.representation ρ
  have hσ : Function.Injective σ := by
    intro x y h
    apply hf
    apply Subtype.ext
    exact Matrix.toLin'.injective h
  let : IsIrreducible (σ.comp (fullPreimage T).subtype) := by
    change IsIrreducible (restriction ρ (fullPreimage T))
    infer_instance
  have hz : Subgroup.center T = ⊥ := minimal_normal_center_eq_bot hR.2.2.2.1 T hminimal
  obtain ⟨C⟩ := preimage_common_factor_coordinates σ hσ T hminimal hz
  let : Subsingleton (Factor T) := hTensor T C
  have hs := simple_of_subsingleton_factors (residual_minimal_normal_factorization hR T hminimal)
  refine ⟨⟨almostSimpleData_of_preimage_irreducible σ hσ T hminimal hs hnonab, ?_⟩⟩
  change IsIrreducible (restriction ρ (fullPreimage T))
  exact hIrred T hnonab

/-- Arbitrary-dimensional faithful moment two with all prime cores
central yields the actual almost-simple projective image. -/
theorem momentTwo_almostSimple_of_central_cores
    (ρ : Γ →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι) (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (hcores : ∀ p : ℕ, p.Prime → pCore p Γ ≤ Subgroup.center Γ) :
    Nonempty (AlmostSimpleMomentImage ρ) := by
  apply almostSimpleMomentImage_of_central_cores ρ hf hd (by rw [hM]; norm_num)
    hcores (fun T _ hn => moment_two_preimage_restriction_irreducible ρ hf hd hM T hn)
  intro T hT C
  classical
  let : Fintype (Factor T) := Fintype.ofFinite _
  by_contra hn
  let : Nontrivial (Factor T) := not_subsingleton_iff_nontrivial.mp hn
  let : NeZero C.dimension := ⟨by have := C.dimension_ge_two; omega⟩
  let : Nontrivial (Fin C.dimension) := Fin.nontrivial_iff_two_le.mpr C.dimension_ge_two
  apply moment_two_no_permuted_products_of_equiv ρ
    (coordinateMatrices (MultiplicityBellForms.representation ρ) C.basis)
    (basisCoordinateEquiv (MultiplicityBellForms.representation ρ) C.basis) hM
  intro g
  exact ambient_isPermutedTensor (MultiplicityBellForms.representation ρ) T
    C.basis C.matrices C.restriction C.irreducible g

/-- The preserved-form case uses the actual form and moment at the
dimension-five boundary of the permuted-tensor obstruction. -/
theorem momentThree_almostSimple_of_central_cores
    (ρ : Γ →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 5 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (hcores : ∀ p : ℕ, p.Prime → pCore p Γ ≤ Subgroup.center Γ) :
    Nonempty (AlmostSimpleMomentImage ρ) := by
  apply almostSimpleMomentImage_of_central_cores ρ hf (by omega) (by rw [hM]; norm_num)
    hcores (fun T _ hn => moment_three_preimage_restriction_irreducible ρ hf
      (by omega) B hBn hB hM T hn)
  intro T hT C
  classical
  let : Fintype (Factor T) := Fintype.ofFinite _
  by_contra hn
  let : Nontrivial (Factor T) := not_subsingleton_iff_nontrivial.mp hn
  let : NeZero C.dimension := ⟨by have := C.dimension_ge_two; omega⟩
  let : Nontrivial (Fin C.dimension) := Fin.nontrivial_iff_two_le.mpr C.dimension_ge_two
  apply moment_three_no_permuted_products_of_equiv ρ
    (coordinateMatrices (MultiplicityBellForms.representation ρ) C.basis)
    (basisCoordinateEquiv (MultiplicityBellForms.representation ρ) C.basis) hd B hBn hB hM
  intro g
  exact ambient_isPermutedTensor (MultiplicityBellForms.representation ρ) T
    C.basis C.matrices C.restriction C.irreducible g

/-- The actual image inherits the source moment under the surjective
range map, so the hypothesis can be checked on the original action. -/
theorem momentTwo_image_almostSimple_of_central_cores
    (A : Γ →* Matrix.unitaryGroup ι ℂ) (hd : 2 ≤ Fintype.card ι)
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (hcores : ∀ p : ℕ, p.Prime → pCore p A.range ≤ Subgroup.center A.range) :
    Nonempty (AlmostSimpleMomentImage A.range.subtype) := by
  let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  apply momentTwo_almostSimple_of_central_cores A.range.subtype Subtype.val_injective hd _ hcores
  exact (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
    (fun g : A.range => g.val.val)).symm.trans hM

end General

section Dihedral

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G)

/-- The moment-two local sectors on good widths are actually almost
simple after quotienting their faithful ordinary image by scalars. -/
theorem preparedDihedralLocalMomentTwo_almostSimple
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {n : ℕ} (hn : 0 < n) (he : Even n) (i : Fin 3)
    (hgood : ¬ DihedralNonBinaryDegree (preparedDihedralPrimeCandidates G) 0 (decide (i = 2)) n)
    {d : ℕ} (hd : 2 ≤ d) [Fintype (widthGroup (preparedLibrary G) n)]
    (A : widthGroup (preparedLibrary G) n →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralLocalAction G hf hm e n i)
      (MultiplicityBellForms.representation A))
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 2) :
    Nonempty (AlmostSimpleMomentImage A.range.subtype) := by
  apply momentTwo_image_almostSimple_of_central_cores A (by simpa using hd) hM
  let : Finite A.range := Finite.of_surjective A.rangeRestrict A.rangeRestrict_surjective
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  exact preparedDihedralLocal_normal_pSubgroup_le_center G hf hm e hn he i hgood hd A E hM hp
    (pCore p A.range) (pCore_isPGroup p A.range)

/-- The same conclusion on the literal paired sector at width k+k. -/
theorem preparedDihedralPairedMomentTwo_almostSimple
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm) {k : ℕ} (hk : 0 < k) (i : Fin 3)
    (hgood : ¬ DihedralNonBinaryDegree (preparedDihedralPrimeCandidates G) 0
      (decide (i = 2)) (k + k))
    {d : ℕ} (hd : 2 ≤ d) [Fintype (widthGroup (preparedLibrary G) (k + k))]
    (A : widthGroup (preparedLibrary G) (k + k) →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralPairedAction G hf hm e k i)
      (MultiplicityBellForms.representation A))
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 2) :
    Nonempty (AlmostSimpleMomentImage A.range.subtype) := by
  apply momentTwo_image_almostSimple_of_central_cores A (by simpa using hd) hM
  let : Finite A.range := Finite.of_surjective A.rangeRestrict A.rangeRestrict_surjective
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  exact preparedDihedralPaired_normal_pSubgroup_le_center G hf hm e hk i hgood hd A E hM hp
    (pCore p A.range) (pCore_isPGroup p A.range)

end Dihedral

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
