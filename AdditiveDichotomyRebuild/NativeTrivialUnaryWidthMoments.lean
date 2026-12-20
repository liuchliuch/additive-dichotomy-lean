import AdditiveDichotomyRebuild.NativeFullCommutantRayCountsDimension
import AdditiveDichotomyRebuild.NativeFullCommutantRayCountsBellForms
import AdditiveDichotomyRebuild.NativeMultiplicityMoments
import AdditiveDichotomyRebuild.NativeUnaryBootstrapAssembly
import AdditiveDichotomyRebuild.ProjectorRealignmentExclusions

/-! The full physical block and ambient widths in the trivial unary
symmetry branch carry the required ordinary or symmetric-form moment. -/
namespace AdditiveDichotomyRebuild.NativeTrivialUnaryWidthMoments

open GateSemantics ProjectiveTower HomogeneousRayReflection TensorSquareReduction
open UnarySymmetryGroups UnaryCharacterExactification NativeUnaryBootstrapAssembly
open NativeBellCharacterBridge NativeMultiplicityMoments
open MultiplicityBellForms (tensorSpace mem_tensorSpace)
open NativeFullCommutantRayCounts NativeTwoReplicaBulkExclusion ActualTwoReplicaBulkExclusion
open DesignCommutantGenerators Filter
open scoped Matrix Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem physical_fourthMoment_eq_full_second_commutant (G : GateLibrary)
    (n : ℕ) [Fintype (widthGroup G n)] :
    FiniteMoment.fourthMoment (fun g => (widthUnitaryRepresentation G n g).val) =
      (Module.finrank ℂ (nativeCompressedCommutant G n 1) : ℝ) := by
  let σ := widthUnitaryRepresentation G n
  let E := nativeTwoMatrixEquiv n
  have hP : compressedTwoMatrixCommutant (nativeWidthRepresentation G n) 1 =
      pairCommutant (fun g => (σ g).val) := by
    ext X
    change ((∀ g : widthGroup G n, (nativeWidthRepresentation G n g ⊗ₖ
        nativeWidthRepresentation G n g) * X =
        X * (nativeWidthRepresentation G n g ⊗ₖ nativeWidthRepresentation G n g)) ∧
        ((1 : QubitMatrix n) ⊗ₖ (1 : QubitMatrix n)) * X = X ∧
        X * ((1 : QubitMatrix n) ⊗ₖ (1 : QubitMatrix n)) = X) ↔
      ∀ g, X * tensorSquareMatrix (σ g).val = tensorSquareMatrix (σ g).val * X
    rw [show (1 : QubitMatrix n) ⊗ₖ (1 : QubitMatrix n) = 1 from Matrix.one_kronecker_one]
    simp only [one_mul, mul_one, and_true]
    exact forall_congr' (fun g => eq_comm)
  have he : (nativeCompressedCommutant G n 1).map E.toLinearMap =
      pairCommutant (fun g => (σ g).val) := by
    change ((compressedTwoMatrixCommutant (nativeWidthRepresentation G n) 1).comap
      E.toLinearMap).map E.toLinearMap = _
    rw [Submodule.map_comap_eq_of_surjective E.surjective, hP]
  have hdim := (E.ofSubmodules _ _ he).finrank_eq
  have hM := fourthMoment_eq_finrank_pairCommutant (matrixUnits σ) (matrixUnits_isUnitary σ)
  change FiniteMoment.fourthMoment (fun g => (σ g).val) =
    (Module.finrank ℂ (pairCommutant (fun g => (σ g).val)) : ℝ) at hM
  rw [← hdim] at hM
  exact hM

private theorem unaryTensor_transpose (A : OneSitePauliAlgebra.UnaryMatrix) (n : ℕ) :
    (GateSemantics.tensorPower A n).transpose = GateSemantics.tensorPower A.transpose n := rfl

private theorem bell_transpose_sign_of_trivial_exact_symmetry
    {G : GateLibrary} (hexact : HasExactUnaryCharacters G) (hK : Nat.card (K G) = 1)
    (B : NativeBellForm G) :
    B.frame.matrix.transpose = B.frame.matrix ∨ B.frame.matrix.transpose = -B.frame.matrix := by
  let A := B.frame.matrix
  let C : UnaryFrame := ⟨A.transpose * A.conjTranspose,
    (ProjectorRealignmentExclusions.transpose_isUnitary B.frame.unitary).mul
      (TensorFrameReflection.conjTranspose_isUnitary B.frame.unitary)⟩
  have hC : ProjectiveUnarySymmetry G C := by
    intro g
    let β := nativeMultiplier B g
    refine ⟨β * star β, mul_ne_zero (nativeMultiplier_ne_zero B g)
      (star_ne_zero.mpr (nativeMultiplier_ne_zero B g)), ?_⟩
    have hA := nativeMultiplier_equation B g
    have ht := congrArg Matrix.transpose hA
    have hAt : G.matrix g * GateSemantics.tensorPower A.transpose (G.arity g) *
        (G.matrix g).transpose = β • GateSemantics.tensorPower A.transpose (G.arity g) := by
      simpa only [A, β, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
        unaryTensor_transpose, mul_assoc] using ht
    change conjugate (G.matrix g) (GateSemantics.tensorPower (A.transpose * A.conjTranspose)
      (G.arity g)) = _
    rw [TensorFrameReflection.tensorPower_mul, TensorFrameReflection.tensorPower_conjTranspose]
    exact form_ratio_covariance _ _ _ (G.unitary g) β β hAt hA
  have hmem : projectivize (ofFrame C) ∈ K G := by
    rw [← H_eq_K_of_exact hexact]
    exact (frame_mem_H_iff G C).mpr hC
  let : Subsingleton (K G) := (Nat.card_eq_one_iff_unique.mp hK).1
  have hone : projectivize (ofFrame C) = 1 :=
    congrArg Subtype.val (Subsingleton.elim (⟨_, hmem⟩ : K G) 1)
  obtain ⟨z, hz⟩ := (projectivize_eq_one_iff (ofFrame C)).mp hone
  change A.transpose * A.conjTranspose = z • (1 : OneSitePauliAlgebra.UnaryMatrix) at hz
  have hA : A.transpose = z • A := by
    have hU : A.conjTranspose * A = 1 := B.frame.unitary.1
    have h := congrArg (fun M : OneSitePauliAlgebra.UnaryMatrix => M * A) hz
    simpa only [Matrix.mul_assoc, hU, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul] using h
  have hNe : A ≠ 0 := unitary_ne_zero B.frame.unitary
  have hz2 : z*z = 1 := by
    apply smul_left_injective ℂ hNe
    have h := congrArg Matrix.transpose hA
    rw [Matrix.transpose_transpose, Matrix.transpose_smul, hA, smul_smul] at h
    simpa only [one_smul] using h.symm
  rcases mul_self_eq_one_iff.mp hz2 with hz | hz
  · exact Or.inl (by simpa only [hz, one_smul] using hA)
  · exact Or.inr (by simpa only [hz, neg_one_smul] using hA)

private theorem symmetric_even_bell_tensor {G : GateLibrary} (hexact : HasExactUnaryCharacters G)
    (hK : Nat.card (K G) = 1) (B : NativeBellForm G) {n : ℕ} (hn : Even n) :
    (GateSemantics.tensorPower B.frame.matrix n).transpose =
      GateSemantics.tensorPower B.frame.matrix n := by
  rw [unaryTensor_transpose]
  rcases bell_transpose_sign_of_trivial_exact_symmetry hexact hK B with h | h
  · rw [h]
  · rw [h, ← neg_one_smul ℂ, tensorPower_smul, hn.neg_one_pow, one_smul]

private theorem actual_bell_tensor_mem {G : GateLibrary} (hexact : HasExactUnaryCharacters G)
    (B : NativeBellForm G) (n : ℕ) :
    ∃ ξ : widthGroup G n →* ℂˣ,
      GateSemantics.tensorPower B.frame.matrix n ∈ tensorSpace (widthUnitaryRepresentation G n) ξ := by
  obtain ⟨ξ, hξ⟩ := exists_common_widthCharacter hexact n
  refine ⟨ξ, (mem_tensorSpace _ _ _).mpr ?_⟩
  intro g
  let T := GateSemantics.tensorPower B.frame.matrix n
  let c := BellPauliVectorization.rootTwo⁻¹ ^ n
  have hc : c ≠ 0 := pow_ne_zero _ (inv_ne_zero BellPauliVectorization.rootTwo_ne_zero)
  have h := hξ B g
  rw [bellVector_eq] at h
  change (tensorSquareMatrix ((widthUnitaryRepresentation G n g).val)).mulVec (c • vec T) =
    (ξ g : ℂ) • (c • vec T) at h
  rw [Matrix.mulVec_smul, tensorSquareMatrix_mulVec_vec, smul_comm (ξ g : ℂ) c] at h
  have hVec := smul_right_injective (PairVector (Bits n)) hc h
  ext i j
  exact congrFun hVec (i, j)

/-- Both width moments and the literal symmetric tensor survive in the
trivial unary symmetry branch. The cutoff applies to block and ambient
widths of any sufficiently large dyadic choice. -/
theorem eventually_trivial_unary_width_moments (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hK : Nat.card (K G) = 1) (hno : homogeneousRaySet G = ∅) :
    (∀ᶠ n : ℕ in atTop, ∀ [Fintype (widthGroup G n)],
      FiniteMoment.fourthMoment (fun g => (widthUnitaryRepresentation G n g).val) = 2) ∨
    (∀ᶠ n : ℕ in atTop, Even n → ∀ [Fintype (widthGroup G n)],
      let σ := widthUnitaryRepresentation G n
      FiniteMoment.fourthMoment (fun g => (σ g).val) = 3 ∧
        NormalizedFiniteFormImage σ ∧
        ∃ (B : (QubitMatrix n)ˣ) (ξ : widthGroup G n →* ℂˣ),
          (B : QubitMatrix n).transpose = B ∧ (B : QubitMatrix n) ∈ tensorSpace σ ξ) := by
  rcases full_second_commutant_finrank_cases G hf hp hm (H_eq_K_of_exact hexact) hno with
    ⟨hB, hdim⟩ | ⟨_, hdim⟩
  · obtain ⟨B⟩ := nativeForm_nonempty_of_bellNativeRays_nonempty hB
    refine Or.inr (hdim.mono ?_)
    intro n hdim hn _
    let σ := widthUnitaryRepresentation G n
    have hm₃ : FiniteMoment.fourthMoment (fun g => (σ g).val) = 3 := by
      rw [physical_fourthMoment_eq_full_second_commutant G n, hdim, hK]
      norm_num
    let X := GateSemantics.tensorPower B.frame.matrix n
    have hX : IsUnitary X := TensorFrameReflection.tensorPower_isUnitary B.frame.unitary n
    let U := GateSemantics.toMatrixUnit X hX
    obtain ⟨ξ, hξ⟩ := actual_bell_tensor_mem hexact B n
    have ht : (U : QubitMatrix n).transpose = U :=
      symmetric_even_bell_tensor hexact hK B hn
    exact ⟨hm₃, normalizedFiniteFormImage_of_tensor σ U ξ hξ (Or.inl ht) hm₃, U, ξ, ht, hξ⟩
  · refine Or.inl (hdim.mono ?_)
    intro n hdim _
    rw [physical_fourthMoment_eq_full_second_commutant G n, hdim, hK]
    norm_num

end
end AdditiveDichotomyRebuild.NativeTrivialUnaryWidthMoments
