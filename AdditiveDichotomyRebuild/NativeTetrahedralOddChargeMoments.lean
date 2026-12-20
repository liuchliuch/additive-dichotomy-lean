import AdditiveDichotomyRebuild.NativeTetrahedralOddChargeScalars
import AdditiveDichotomyRebuild.NativePhysicalV4MomentAlternatives

/-! Isometric compression of the original first and second full-width
commutants to the actual tetrahedral cubic charges. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower UnarySymmetryGroups TensorSquareReduction
open NativePhysicalV4Sector NativeFullCommutantNoRays NativeUnaryBulkExclusion
open NativeUnaryBootstrapAssembly NativeExtraspecialOperatorBasis
open NativeBellCharacterBridge NativeBellMultiplicityAdapter NativeFiniteLiftSecondBulkSpan
open NativeFiniteUnaryLift FiniteCharacterUnaryAdapter RestrictedBulkCommutant
open NativeMultiplicityMoments MultiplicitySliceCompression
open DesignCommutantGenerators HomogeneousRayReflection Filter Representation
open ActualUnaryBulkExclusion (compressedMatrixCommutant compressedMatrixRaySpan)
open NativePauliEvenToUnary
  (finrank_matrix_commutant_eq_one_of_scalars eventually_full_pairCommutant_eq_lift_source)
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem eventually_full_first_commutant_le_lift (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (hno : homogeneousRaySet G = ∅) :
    ∀ᶠ n in atTop,
      compressedMatrixCommutant (fun g : widthGroup G n => (g.val.val : QubitMatrix n)) 1 ≤
        Submodule.span ℂ (Set.range (liftPower G n)) := by
  filter_upwards [full_first_commutant_eq G hf hm hexact hno] with n hn
  have he : compressedMatrixCommutant (fun g : widthGroup G n => (g.val.val : QubitMatrix n)) 1 =
      compressedMatrixRaySpan n 1 (fun a : characterLift G hf hm => normalizedUnaryRay a.val) := hn
  rw [he]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  simp only [one_mul,mul_one]
  rw [normalizedUnaryRay_matrixPower]
  apply Submodule.smul_mem
  let v := pullbackLiftEquiv (lift G) a
  change liftPower G n v ∈ _
  exact Submodule.subset_span ⟨v,rfl⟩

private theorem charge_moment_alternatives (G : GateLibrary) {n : ℕ} {ζ : ℂ}
    (hn : Odd n) (hG : ∀ g, Fixed (G.matrix g))
    (hA : H G ≤ binaryTetrahedralGroup.map projectivize)
    (hexact : HasExactUnaryCharacters G) [Fintype (widthGroup G n)]
    (hd : 3 ≤ Module.finrank ℂ (oddLogicalChargeSpace hn ζ))
    (hFirst : compressedMatrixCommutant (fun g : widthGroup G n => (g.val.val : QubitMatrix n)) 1 ≤
      Submodule.span ℂ (Set.range (liftPower G n)))
    (hSecond : pairCommutant (fun g : widthGroup G n => (g.val.val : QubitMatrix n)) ≤
      Submodule.span ℂ (Set.range (sourceGenerator (liftPower G n)
        (fun B : NativeBellForm G => bellVector B n)))) :
    let σ := oddLogicalActualChargeUnitary G hn hG ζ
    IsIrreducible (FiniteMomentCommutant.matrixRepresentation (matrixUnits σ)) ∧
      (FiniteMoment.fourthMoment (fun g => (σ g).val) = 2 ∨
        (FiniteMoment.fourthMoment (fun g => (σ g).val) = 3 ∧
          NormalizedFiniteFormImage σ ∧ Nonempty (NativeBellForm G))) := by
  dsimp only
  let I := Fin (Module.finrank ℂ (oddLogicalChargeSpace hn ζ))
  have hIcard : 3 ≤ Fintype.card I := by simpa [I] using hd
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let ρ := widthUnitaryRepresentation G n
  let σ := oddLogicalActualChargeUnitary G hn hG ζ
  let B := oddLogicalChargeBasis hn ζ
  let J := oddLogicalChargeInclusion B
  have hJ : J.conjTranspose * J = 1 := oddLogicalChargeInclusion_isometry B
  have hInter : ∀ g, (ρ g).val * J = J * (σ g).val :=
    oddLogicalChargeInclusion_intertwines G hn hG B
  have hLift : ∀ a : lift G, ∃ c : ℂ, compress J (liftPower G n a) = c • (1 : Mat I) :=
    oddLogicalCharge_compress_liftPower B G hA
  have hI : IsIrreducible (FiniteMomentCommutant.matrixRepresentation (matrixUnits σ)) := by
    apply SmallMomentIrreducibility.isIrreducible_of_finrank_commutant_eq_one
    apply finrank_matrix_commutant_eq_one_of_scalars
    exact scalar_commutant_of_isometric_axes ρ σ J hJ hInter (liftPower G n) hFirst hLift
  have he : MultiplicityBellForms.representation σ =
      FiniteMomentCommutant.matrixRepresentation (matrixUnits σ) := by
    ext g x i
    rfl
  let : IsIrreducible (MultiplicityBellForms.representation σ) := he ▸ hI
  refine ⟨hI,?_⟩
  have hb : bulkBellVector (G := G) (1 : QubitMatrix n) =
      (fun B : NativeBellForm G => bellVector B n) := by
    funext B
    simp [bulkBellVector,Matrix.one_mulVec]
  have hSpan : pairCommutant (fun g => (ρ g).val) ≤
      Submodule.span ℂ (Set.range (sourceGenerator (liftPower G n)
        (bulkBellVector (G := G) (1 : QubitMatrix n)))) := by
    rw [hb]
    exact hSecond
  obtain ⟨ξ,hU | ⟨F,hF,hForm,hUnit,hType,_,hC⟩⟩ :=
    native_pairCommutant_eq_unitary_or_form G hexact n ρ σ (1 : QubitMatrix n)
      (fun g => by simp [ρ]) J hJ hInter (liftPower G n) hLift hSpan
  · exact Or.inl (fourthMoment_of_unitarySpan σ
      (Nat.le_trans (by decide : 2 ≤ 3) hIcard) hU)
  · have hM := fourthMoment_of_formSpan σ hIcard _ hF hC
    obtain ⟨b,hb⟩ := hUnit
    refine Or.inr ⟨hM,normalizedFiniteFormImage_of_tensor σ b ξ ?_ ?_ hM,⟨F⟩⟩
    · rw [hb]
      exact hForm
    · rw [hb]
      exact hType

/-- All actual cubic charges obey the original commutant alternatives on
the same eventual set of physical widths. -/
theorem eventually_oddCharge_moment_alternatives (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅) (hG : ∀ g, Fixed (G.matrix g))
    (hA : H G ≤ binaryTetrahedralGroup.map projectivize) :
    ∀ᶠ n in atTop, ∀ (hn : Odd n) [Fintype (widthGroup G n)] (ζ : ℂ),
      3 ≤ Module.finrank ℂ (oddLogicalChargeSpace hn ζ) →
      let σ := oddLogicalActualChargeUnitary G hn hG ζ
      IsIrreducible (FiniteMomentCommutant.matrixRepresentation (matrixUnits σ)) ∧
        (FiniteMoment.fourthMoment (fun g => (σ g).val) = 2 ∨
          (FiniteMoment.fourthMoment (fun g => (σ g).val) = 3 ∧
            NormalizedFiniteFormImage σ ∧ Nonempty (NativeBellForm G))) := by
  filter_upwards [eventually_full_first_commutant_le_lift G hf hm hexact hno,
    eventually_full_pairCommutant_eq_lift_source G hf hp hm hexact hno] with n hFirst hSecond
  intro hn _ ζ hd
  exact charge_moment_alternatives G hn hG hA hexact hd hFirst hSecond.le

end
end AdditiveDichotomyRebuild.NativeTetrahedral
