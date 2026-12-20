import AdditiveDichotomyRebuild.NativePhysicalV4JointMoments

/-! Both actual V4 carriers are irreducible from the original first
commutant. Their exact second commutants then yield the form alternatives. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativeParityTranspositionTrace
open NativeExtraspecialOperatorBasis NativePauliEvenToUnary
open NativeFullCommutantNoRays NativeUnaryBootstrapAssembly NativeUnaryBulkExclusion
open NativeBellCharacterBridge NativeBellMultiplicityAdapter NativeFiniteLiftSecondBulkSpan
open NativeFiniteUnaryLift UnarySymmetryGroups TensorSquareReduction
open FiniteCharacterUnaryAdapter RestrictedBulkCommutant ActualUnaryBulkExclusion
open NativeBulkCoordinates NativeMultiplicityMoments MultiplicitySliceCompression
open DesignCommutantGenerators HomogeneousRayReflection Filter Representation
open scoped BigOperators Matrix

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

local instance v4MomentEuclideanInner (i : Type*) [Fintype i] :
    InnerProductSpace ℂ (EuclideanSpace ℂ i) := PiLp.innerProductSpace (fun _ : i => ℂ)

/-- The first physical commutant is spanned by the literal four global
Pauli operators, by the published native full first-commutant theorem. -/
theorem eventually_full_first_commutant_le_v4 (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (hno : homogeneousRaySet G = ∅)
    (hA : PhysicalV4AxisCover G) :
    ∀ᶠ n in atTop,
      compressedMatrixCommutant (fun g : widthGroup G n => (g.val.val : QubitMatrix n)) 1 ≤
        Submodule.span ℂ (Set.range (globalPauli n)) := by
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
  obtain ⟨t,c,hc⟩ := liftPower_scalar_globalPauli G hA n v
  rw [hc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,rfl⟩)

/-- Extension by zero for the first commutant along an actual isometric
intertwiner. Works in the original full width, with arbitrary coordinates
on the isometric subspace. -/
theorem scalar_commutant_of_isometric_axes {n : ℕ} {Γ j α : Type*} [Group Γ]
    [Fintype j] [DecidableEq j]
    (ρ : Γ →* Matrix.unitaryGroup (Bits n) ℂ) (σ : Γ →* Matrix.unitaryGroup j ℂ)
    (J : Matrix (Bits n) j ℂ) (hJ : J.conjTranspose * J = 1)
    (hInter : ∀ g, (ρ g).val * J = J * (σ g).val)
    (A : α → QubitMatrix n)
    (hSpan : compressedMatrixCommutant (fun g => (ρ g).val) 1 ≤
      Submodule.span ℂ (Set.range A))
    (hAxis : ∀ a, ∃ c : ℂ, compress J (A a) = c • (1 : Mat j))
    (T : Mat j) (hT : ∀ g, Commute T (σ g).val) :
    ∃ c : ℂ, T = c • 1 := by
  have he : extend J T ∈ compressedMatrixCommutant (fun g => (ρ g).val) 1 := by
    refine (mem_compressedMatrixCommutant _ _ _).mpr ⟨?_,one_mul _,mul_one _⟩
    intro g
    simp only [MultiplicitySliceCompression.extend,Matrix.mul_assoc,adjoint_intertwines ρ σ J hInter g]
    rw [← Matrix.mul_assoc (ρ g).val J, hInter g]
    rw [Matrix.mul_assoc J (σ g).val,← Matrix.mul_assoc (σ g).val T J.conjTranspose,← (hT g).eq,Matrix.mul_assoc T]
  let W : Submodule ℂ (Mat j) := ℂ ∙ (1 : Mat j)
  have hLe : Submodule.span ℂ (Set.range A) ≤ W.comap (compress J) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    obtain ⟨c,hc⟩ := hAxis a
    exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
  have hc : compress J (extend J T) ∈ W := hLe (hSpan he)
  rw [compress_extend J hJ] at hc
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hc
  exact ⟨c,hc.symm⟩

/-- The actual choice of H in the V4 physical frame, together with the
real isometric carrier, suffices to derive the fourth-moment alternatives
from the original native first and second commutants. -/
theorem v4_slice_moment_alternatives (G : GateLibrary) {n : ℕ}
    (hexact : HasExactUnaryCharacters G) [Fintype (widthGroup G n)]
    {j : Type*} [Fintype j] [DecidableEq j] [Nonempty j]
    (σ : widthGroup G n →* Matrix.unitaryGroup j ℂ) (hd : 3 ≤ Fintype.card j)
    (J : Matrix (Bits n) j ℂ) (hJ : J.conjTranspose * J = 1)
    (hInter : ∀ g, (widthUnitaryRepresentation G n g).val * J = J * (σ g).val)
    (hFirst : compressedMatrixCommutant (fun g : widthGroup G n => (g.val.val : QubitMatrix n)) 1 ≤
      Submodule.span ℂ (Set.range (globalPauli n)))
    (hSecond : pairCommutant (fun g : widthGroup G n => (g.val.val : QubitMatrix n)) ≤
      Submodule.span ℂ (Set.range (sourceGenerator (liftPower G n)
        (fun B : NativeBellForm G => bellVector B n))))
    (hAxis : ∀ t : Fin 4, ∃ c : ℂ, compress J (globalPauli n t) = c • (1 : Mat j))
    (hLift : ∀ a : lift G, ∃ c : ℂ, compress J (liftPower G n a) = c • (1 : Mat j)) :
    IsIrreducible (FiniteMomentCommutant.matrixRepresentation (matrixUnits σ)) ∧
      (FiniteMoment.fourthMoment (fun g => (σ g).val) = 2 ∨
        (FiniteMoment.fourthMoment (fun g => (σ g).val) = 3 ∧
          NormalizedFiniteFormImage σ ∧ Nonempty (NativeBellForm G))) := by
  let ρ := widthUnitaryRepresentation G n
  have hI : IsIrreducible (FiniteMomentCommutant.matrixRepresentation (matrixUnits σ)) := by
    apply SmallMomentIrreducibility.isIrreducible_of_finrank_commutant_eq_one
    apply finrank_matrix_commutant_eq_one_of_scalars
    intro T hT
    exact scalar_commutant_of_isometric_axes ρ σ J hJ hInter (globalPauli n) hFirst hAxis T hT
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
  obtain ⟨ξ,hU | ⟨B,hB,hForm,hUnit,hType,_,hC⟩⟩ :=
    native_pairCommutant_eq_unitary_or_form G hexact n ρ σ (1 : QubitMatrix n)
      (fun g => by simp [ρ]) J hJ hInter (liftPower G n) hLift hSpan
  · exact Or.inl (fourthMoment_of_unitarySpan σ (by omega) hU)
  · have hM := fourthMoment_of_formSpan σ hd _ hB hC
    obtain ⟨b,hb⟩ := hUnit
    refine Or.inr ⟨hM,normalizedFiniteFormImage_of_tensor σ b ξ ?_ ?_ hM,⟨B⟩⟩
    · rw [hb]
      exact hForm
    · rw [hb]
      exact hType

theorem eventually_oddLogical_moment_alternatives (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅) (hG : libraryCommutesWithGlobals G)
    (hA : PhysicalV4AxisCover G) :
    ∀ᶠ k in atTop, Odd k → ∀ [Fintype (widthGroup G k)],
      3 ≤ Fintype.card (parityLabels k 0) →
      let σ := oddLogicalUnitary G hG k
      IsIrreducible (FiniteMomentCommutant.matrixRepresentation
        (parityWidthRepresentation G k 0 (widthGroup_preserves_evenParity G hG k))) ∧
        (FiniteMoment.fourthMoment (fun g => (σ g).val) = 2 ∨
          (FiniteMoment.fourthMoment (fun g => (σ g).val) = 3 ∧
            NormalizedFiniteFormImage σ ∧ Nonempty (NativeBellForm G))) := by
  filter_upwards [eventually_full_first_commutant_le_v4 G hf hm hexact hno hA,
    eventually_full_pairCommutant_eq_lift_source G hf hp hm hexact hno] with k hFirst hSecond
  intro hk _ hd
  let : Nonempty (parityLabels k 0) := ⟨⟨fun _ => 0,by simp [NumberConservingTower.weight]⟩⟩
  let σ := oddLogicalUnitary G hG k
  let J := oddEvenInclusion k
  have hAxes (t : Fin 4) : ∃ c : ℂ, compress J (globalPauli k t) = c • 1 := by
    rw [show compress J (globalPauli k t) = tensorZParityRestriction 0 (globalPauli k t) from
      inclusionMatrix_compress (parityCoordinateEmbedding k 0) _]
    exact oddEven_restrict_globalPauli_scalar hk t
  have hM := v4_slice_moment_alternatives G hexact σ hd J (inclusionMatrix_isometry _)
    (oddEvenInclusion_intertwines G hG k) hFirst hSecond.le hAxes (oddEven_liftPower_scalar G hA hk)
  rwa [show matrixUnits σ = _ from oddLogicalUnitary_matrixUnits G hG k] at hM

theorem eventually_jointSector_moment_alternatives (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅) (hG : libraryCommutesWithGlobals G)
    (hA : PhysicalV4AxisCover G) :
    ∀ᶠ n in atTop, Even n → ∀ [Fintype (widthGroup G n)] (a b : Bit)
      (ι : Type) [Fintype ι] [DecidableEq ι] (B : OrthonormalBasis ι ℂ (jointSector n a b)),
      3 ≤ Fintype.card ι →
      let σ := jointSectorUnitary G hG B
      IsIrreducible (FiniteMomentCommutant.matrixRepresentation
        (jointWidthRepresentation G hG B.toBasis)) ∧
        (FiniteMoment.fourthMoment (fun g => (σ g).val) = 2 ∨
          (FiniteMoment.fourthMoment (fun g => (σ g).val) = 3 ∧
            NormalizedFiniteFormImage σ ∧ Nonempty (NativeBellForm G))) := by
  filter_upwards [eventually_full_first_commutant_le_v4 G hf hm hexact hno hA,
    eventually_full_pairCommutant_eq_lift_source G hf hp hm hexact hno] with n hFirst hSecond
  intro hn _ a b ι _ _ B hd
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let σ := jointSectorUnitary G hG B
  let J := subspaceMatrix (jointSector n a b) B
  have hAxes (t : Fin 4) : ∃ c : ℂ, compress J (globalPauli n t) = c • 1 := by
    obtain ⟨c,hc⟩ := globalPauli_mul_jointProjector_scalar hn a b t
    exact ⟨c,compress_joint_of_mul_projector hn B _ _ hc⟩
  have hM := v4_slice_moment_alternatives G hexact σ hd J (subspaceMatrix_isometry _ _)
    (jointSectorMatrix_intertwines G hG B) hFirst hSecond.le hAxes (joint_liftPower_scalar G hA hn B)
  rwa [show matrixUnits σ = _ from jointSectorUnitary_matrixUnits G hG B] at hM

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
