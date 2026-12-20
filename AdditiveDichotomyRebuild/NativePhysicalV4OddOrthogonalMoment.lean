import AdditiveDichotomyRebuild.NativePhysicalV4MomentAlternatives
import AdditiveDichotomyRebuild.NativeFullCommutantRayCountsBellForms

/-! When the physical V4 tower has a native Bell form, the actual odd
logical block is orthogonal of fourth moment three. A diagonal Bell
coordinate distinguishes the symmetric form, without assuming its type. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NumberConservingTower
open NativeExtraspecialOperatorBasis NativePauliEvenToUnary
open NativeBellCharacterBridge NativeFullCommutantRayCounts UnaryCharacterExactification
open NativeMultiplicityMoments MultiplicitySliceCompression DesignCommutantGenerators
open TensorSquareReduction HomogeneousRayReflection FormConventionBridge Filter Representation
open scoped BigOperators Matrix Kronecker

noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

private theorem exact_physicalX_of_libraryCommutes (G : GateLibrary)
    (hG : libraryCommutesWithGlobals G) :
    ExactUnarySymmetry G (physicalAxisFrame 1) := by
  intro g
  change G.matrix g * globalX (G.arity g) * (G.matrix g).conjTranspose =
    (1 : ℂ) • globalX (G.arity g)
  rw [one_smul,(hG g).1.eq,Matrix.mul_assoc,(G.unitary g).2,Matrix.mul_one]

/-- An actual member of the literal native Bell family has a nonzero
top-left entry. Multiplication by the exact physical X handles a zero
entry, using the first column's unit norm. -/
theorem nativeBell_exists_nonzero_topLeft (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    (hb : Nonempty (NativeBellForm G)) :
    ∃ B : NativeBellForm G, B.frame.matrix 0 0 ≠ 0 := by
  classical
  obtain ⟨B⟩ := hb
  by_cases h : B.frame.matrix 0 0 = 0
  · let C := exactMulNativeForm (physicalAxisFrame 1) (exact_physicalX_of_libraryCommutes G hG) B
    refine ⟨C,?_⟩
    have hC : C.frame.matrix 0 0 = B.frame.matrix 1 0 := by
      change (OneSitePauliAlgebra.pauliX * B.frame.matrix) 0 0 = _
      simp [Matrix.mul_apply,Fin.sum_univ_two,OneSitePauliAlgebra.pauliX]
    rw [hC]
    intro h₁
    have he := congrArg (fun M : UnaryMatrix => M 0 0) B.frame.unitary.1
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,h,h₁] at he
  · exact ⟨B,h⟩

private theorem oddEven_compressedBell_entries {G : GateLibrary} {k : ℕ} (B : NativeBellForm G) :
    compressedBell (oddEvenInclusion k) (bellVector B k) =
      BellPauliVectorization.rootTwo⁻¹ ^ k •
        tensorZParityRestriction 0 (tensorPower B.frame.matrix k) := by
  ext i j
  rw [bellVector_eq]
  simp [compressedBell,Matrix.mulVec,dotProduct,pairInclusion,
    Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,oddEvenInclusion,inclusionMatrix,
    parityCoordinateEmbedding,Fintype.sum_prod_type,apply_ite,ite_mul,vec,
    tensorZParityRestriction,Matrix.submatrix_apply]

private def evenVacuum (k : ℕ) : parityLabels k 0 :=
  ⟨fun _ => 0,by simp [weight]⟩

private theorem oddEven_compressedBell_nonzero_diag {G : GateLibrary} (k : ℕ)
    (B : NativeBellForm G) (hB : B.frame.matrix 0 0 ≠ 0) :
    compressedBell (oddEvenInclusion k) (bellVector B k) (evenVacuum k) (evenVacuum k) ≠ 0 := by
  rw [oddEven_compressedBell_entries]
  change BellPauliVectorization.rootTwo⁻¹ ^ k *
    (∏ _ : Fin k, B.frame.matrix 0 0) ≠ 0
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero BellPauliVectorization.rootTwo_ne_zero))
    (pow_ne_zero _ hB)

section OrthogonalImage

variable {Γ ι : Type*} [Group Γ] [Fintype Γ] [Fintype ι] [DecidableEq ι]

/-- A nonzero compressed Bell tensor forces the form moment, by the
linear independence of identity, flip, and its contraction. -/
theorem fourthMoment_three_of_nonzero_tensor (σ : Γ →* Matrix.unitaryGroup ι ℂ)
    (ξ : Γ →* ℂˣ) (hd : 3 ≤ Fintype.card ι) {T : Mat ι}
    (hT : T ∈ MultiplicityBellForms.tensorSpace σ ξ) (hn : T ≠ 0)
    (hM : FiniteMoment.fourthMoment (fun g => (σ g).val) = 2 ∨
      FiniteMoment.fourthMoment (fun g => (σ g).val) = 3) :
    FiniteMoment.fourthMoment (fun g => (σ g).val) = 3 := by
  have hL : formSpan (vec T) ≤ pairCommutant (fun g => (σ g).val) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact fun g => identity_commutes (σ g).val
    · exact fun g => flip_commutes (σ g).val
    · exact contraction_commutes_character σ ξ hT
  have hD := Submodule.finrank_mono hL
  rw [finrank_formSpan hd _ ((vec_eq_zero_iff T).not.mpr hn)] at hD
  have hm := fourthMoment_eq_finrank_pairCommutant (matrixUnits σ) (matrixUnits_isUnitary σ)
  change FiniteMoment.fourthMoment (fun g => (σ g).val) =
    (Module.finrank ℂ (pairCommutant (fun g => (σ g).val)) : ℝ) at hm
  have h₃ : 3 ≤ FiniteMoment.fourthMoment (fun g => (σ g).val) := by
    rw [hm]
    exact_mod_cast hD
  exact hM.resolve_left (fun h₂ => by rw [h₂] at h₃; norm_num at h₃)

/-- Construct the literal normalized symmetric-form image from the actual
nonzero tensor. The form is the symmetric inverse in the covariant convention. -/
theorem symmetricImage_of_nonzero_tensor [Nonempty ι] (σ : Γ →* Matrix.unitaryGroup ι ℂ)
    [IsIrreducible (MultiplicityBellForms.representation σ)]
    (ξ : Γ →* ℂˣ) {T : Mat ι} (hT : T ∈ MultiplicityBellForms.tensorSpace σ ξ)
    (hn : T ≠ 0) (hSym : T.transpose = T)
    (hM : FiniteMoment.fourthMoment (fun g => (σ g).val) = 3) :
    ∃ s : SourceFormNormalization.SourceData Γ ι,
      s.representation = matrixUnits σ ∧ FiniteMoment.IsSymmetricForm s.form ∧
      FiniteMoment.IsNondegenerateForm s.form ∧
      FiniteMoment.fourthMoment (SourceFormNormalization.imageMatrix s) = 3 := by
  obtain ⟨t,rfl⟩ := MultiplicityBellForms.tensor_isUnit σ ξ hT hn
  let s := tensorSourceData σ t ξ hT
  refine ⟨s,rfl,symmetric_inverse t hSym,?_,(SourceFormNormalization.image_fourthMoment s).trans hM⟩
  change Matrix.det ((t⁻¹ : MatUnit ι) : Mat ι) ≠ 0
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (t⁻¹).isUnit).ne_zero

end OrthogonalImage

/-- With a Bell form, the actual odd-width block reaches moment three,
and the symmetric isometry model has the identical source representation. -/
theorem eventually_oddLogical_orthogonal_moment (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅) (hG : libraryCommutesWithGlobals G)
    (hA : PhysicalV4AxisCover G) (hb : Nonempty (NativeBellForm G)) :
    ∀ᶠ k in atTop, Odd k → ∀ [Fintype (widthGroup G k)],
      3 ≤ Fintype.card (parityLabels k 0) →
      let σ := oddLogicalUnitary G hG k
      FiniteMoment.fourthMoment (fun g => (σ g).val) = 3 ∧
        ∃ s : SourceFormNormalization.SourceData (widthGroup G k) (parityLabels k 0),
          s.representation = parityWidthRepresentation G k 0 (widthGroup_preserves_evenParity G hG k) ∧
          FiniteMoment.IsSymmetricForm s.form ∧ FiniteMoment.IsNondegenerateForm s.form ∧
          FiniteMoment.fourthMoment (SourceFormNormalization.imageMatrix s) = 3 := by
  obtain ⟨B,hB⟩ := nativeBell_exists_nonzero_topLeft G hG hb
  filter_upwards [eventually_oddLogical_moment_alternatives G hf hp hm hexact hno hG hA]
    with k hAlt
  intro hk _ hd
  let : Nonempty (parityLabels k 0) := ⟨evenVacuum k⟩
  let σ := oddLogicalUnitary G hG k
  let J := oddEvenInclusion k
  let T := compressedBell J (bellVector B k)
  have hI := (hAlt hk hd).1
  rw [← oddLogicalUnitary_matrixUnits G hG k] at hI
  have he : MultiplicityBellForms.representation σ =
      FiniteMomentCommutant.matrixRepresentation (matrixUnits σ) := by
    ext g x i
    rfl
  let : IsIrreducible (MultiplicityBellForms.representation σ) := he ▸ hI
  obtain ⟨ξ,hξ⟩ := exists_common_widthCharacter hexact k
  have hT : T ∈ MultiplicityBellForms.tensorSpace σ ξ :=
    compressedBell_mem (widthUnitaryRepresentation G k) σ ξ J
      (oddEvenInclusion_intertwines G hG k) (bellVector B k) (hξ B)
  have hDiag : T (evenVacuum k) (evenVacuum k) ≠ 0 :=
    oddEven_compressedBell_nonzero_diag k B hB
  have hn : T ≠ 0 := fun he => hDiag (by rw [he]; rfl)
  have hSym : T.transpose = T := by
    rcases MultiplicityBellForms.tensor_transpose_eq_or_neg σ ξ hT hn with hs | ha
    · exact hs
    · have hd' := congrArg (fun M : Mat (parityLabels k 0) => M (evenVacuum k) (evenVacuum k)) ha
      change T (evenVacuum k) (evenVacuum k) = -T (evenVacuum k) (evenVacuum k) at hd'
      exact (hDiag (by linear_combination hd' / 2)).elim
  have hM := fourthMoment_three_of_nonzero_tensor σ ξ hd hT hn
    ((hAlt hk hd).2.imp_right fun h => h.1)
  refine ⟨hM,?_⟩
  obtain ⟨s,hs,hSym,hNondeg,hImg⟩ := symmetricImage_of_nonzero_tensor σ ξ hT hn hSym hM
  exact ⟨s,hs.trans (oddLogicalUnitary_matrixUnits G hG k),hSym,hNondeg,hImg⟩

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
