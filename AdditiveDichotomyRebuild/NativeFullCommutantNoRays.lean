import AdditiveDichotomyRebuild.NativeUnaryBootstrapAssembly
import AdditiveDichotomyRebuild.NativeMultiplicityMoments
import AdditiveDichotomyRebuild.NativeArbitraryVacuumDecay

/-! When there are no homogeneous product eigenrays, the native zero sets
admit the finite regular covers. Applying localization on the entire
physical Hilbert space gives the uncompressed commutants. -/
namespace AdditiveDichotomyRebuild.NativeFullCommutantNoRays

open GateSemantics ProjectiveTower ReplicaTensorEquations HomogeneousRayReflection
open SingularUnarySolutions SingularProjectorClassification ProjectorRealignmentExclusions
open SingularTensorCover FiniteSingularTensorCover ResidualNativeBulkAssembly
open TwoReplicaUnitaryRigidity SingularTensorProjectors NativePolynomialJacobianBridge
open NativeArbitraryVacuumDecay (tensorEquationPolynomial_isHomogeneous)
open NativeUnaryZeroGeometry NativeUnaryBootstrapAssembly FiniteCharacterUnaryAdapter
open ActualUnaryBootstrap ActualUnaryBulkExclusion RestrictedBulkCommutant
open BulkDensitySpectrum BulkUnaryOverlap
open CoherentSphereResolution CoherentFiniteZeroCaps
open UnarySymmetryGroups TensorSquareReduction
open Filter
open scoped Topology Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem no_common_ray {G : GateLibrary} (h : homogeneousRaySet G = ∅) {v : UnaryState}
    (hv : CommonHomogeneousEigenray G v) : False := by
  have he : Submodule.span ℂ ({v} : Set UnaryState) ∈ homogeneousRaySet G := ⟨v,hv,rfl⟩
  rw [h] at he
  exact he

theorem unary_isUnit {G : GateLibrary} (h : homogeneousRaySet G = ∅)
    {A : LocalMatrix 1} (hA : A ≠ 0) (hN : NativeTensorEquations G 1 A) : IsUnit A := by
  by_contra hn
  obtain ⟨_,_,_,_,_,he⟩ := (nonzero_nonunit_native_tensor_solution_iff G A).mp ⟨hA,hn,hN⟩
  exact no_common_ray h (sameNativeEigenphases_common he).1

private theorem rank_one_supports_bell {G : GateLibrary} (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (h : homogeneousRaySet G = ∅)
    {P : QubitLegFlattenings.PairMatrix} (hP : OrthogonalProjector P) (hr : Matrix.rank P = 1)
    (hN : NativeTensorEquations G 2 (encodePairMatrix P)) :
    ∃ B : UnaryMatrix, IsUnitary B ∧ P = bellProjector B := by
  rcases residual_rank_one_projector_alternatives hf hm hP hr hN with hprod | hbell
  · obtain ⟨v,_,hv,_⟩ := hprod
    exact (no_common_ray h hv).elim
  · exact hbell

theorem twoReplica_regular {G : GateLibrary} (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (h : homogeneousRaySet G = ∅) {A : LocalMatrix 2} (hA : A ≠ 0)
    (hN : NativeTensorEquations G 2 A) : IsUnit A ∨ BellToBell (decodePairMatrix A) := by
  by_cases hu : IsUnit A
  · exact Or.inl hu
  right
  let M := decodePairMatrix A
  have hM : M ≠ 0 := decodePairMatrix_ne_zero hA
  have hnative : NativeTensorEquations G 2 (encodePairMatrix M) := by
    simpa only [M,encode_decodePairMatrix] using hN
  have hpos := QubitLegFlattenings.rank_pos_of_ne_zero hM
  have hle : Matrix.rank M ≤ 4 := Matrix.rank_le_card_height M
  have hn4 : Matrix.rank M ≠ 4 := by
    intro hr
    apply hu
    have hU : IsUnit (encodePairMatrix M) :=
      (reindex_isUnit_iff bitsTwoEquiv M).mpr (isUnit_of_pair_rank_four hr)
    simpa only [M,encode_decodePairMatrix] using hU
  have hr : Matrix.rank M = 1 ∨ Matrix.rank M = 2 ∨ Matrix.rank M = 3 := by omega
  rcases hr with h₁ | h₂ | h₃
  · obtain ⟨B,hB,ho⟩ := rank_one_supports_bell hf hm h
      (outputSupport_orthogonal M) (by rw [outputSupport_rank,h₁]) (native_outputSupport hnative)
    obtain ⟨C,hC,hi⟩ := rank_one_supports_bell hf hm h
      (inputSupport_orthogonal M) (by rw [inputSupport_rank,h₁]) (native_inputSupport hnative)
    exact bell_supports_are_bellToBell hM hB hC ho hi
  · rcases residual_rank_two_classification hf hm (outputSupport_orthogonal M)
      (by rw [outputSupport_rank,h₂]) (native_outputSupport hnative) with ⟨v,hv,_⟩ | ⟨v,hv,_⟩
    all_goals exact (no_common_ray h hv).elim
  · exact (rank_three_native_impossible hf hm hp h₃ hnative).elim

theorem orthogonalProjectionMatrix_top {r : Type*} [Fintype r] [DecidableEq r] :
    orthogonalProjectionMatrix (⊤ : Submodule ℂ (EuclideanSpace ℂ r)) = 1 := by
  unfold orthogonalProjectionMatrix
  rw [Submodule.starProjection_top]
  apply Matrix.toEuclideanLin.injective
  rw [LinearEquiv.apply_symm_apply]
  exact (Matrix.toLpLin_one 2).symm

theorem full_first_commutant_eq (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (h : homogeneousRaySet G = ∅) :
    ∀ᶠ n in atTop,
      compressedMatrixCommutant (fun u => NativeUnaryBulkExclusion.widthRepresentation G n u) 1 =
        compressedMatrixRaySpan n 1 (fun a : characterLift G hf hm => normalizedUnaryRay a.val) := by
  let L := NativeFiniteUnaryLift.lift G
  have hL : L.map projectivize = K G := NativeFiniteUnaryLift.lift_projective_image_K hexact
  let z := fun a : characterLift G hf hm => normalizedUnaryRay a.val
  let U := NativeUnaryBulkExclusion.widthRepresentation G
  have hcov (a : ComplexSphere (Fin 2 × Fin 2))
      (ha : ∀ e, MvPolynomial.eval a.val.ofLp (nativePolynomials G e) = 0) :
      ∃ i, a ∈ phaseRay (z i) := by
    have hN := (nativeMatrix_equations_iff G a.val).mpr ha
    have hn : nativeMatrix a.val ≠ 0 := by
      intro hzero
      have hz : a.val = 0 := nativeMatrix_injective (hzero.trans nativeMatrix_zero.symm)
      have hh := mem_sphere_zero_iff_norm.mp a.property
      rw [hz,norm_zero] at hh
      exact zero_ne_one hh
    exact sphere_zero_phaseRay_of_unit hf hm L hL a hN (unary_isUnit h hn hN)
  have hh := analytic_bulk_unary_all_zeros_regular U
    (fun _ u => (widthGroup_isUnitary u.property).1)
    (fun n σ => ⟨⟨physicalPermutationHom n σ,physicalPermutation_mem_widthGroup G σ⟩,rfl⟩)
    (fun _ => ⊤) (fun _ _ _ _ => Submodule.mem_top)
    (fun e : EquationIndex G 1 => G.arity e.1) (nativePolynomials G)
    (fun j => (tensorEquationPolynomial_isHomogeneous G 1 j).rename_isHomogeneous)
    (NativeUnaryBulkExclusion.native_unary_commonKernel G) z
    (fun a => normalizedUnaryRay_norm a.val) (lift_zero L hL)
    (lift_regular hf hm L hL) hcov
  simpa only [orthogonalProjectionMatrix_top,z,U] using hh

theorem full_second_commutant_eq (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (h : homogeneousRaySet G = ∅) :
    ∀ᶠ n in atTop, NativeTwoReplicaBulkExclusion.nativeCompressedCommutant G n 1 =
      NativeTwoReplicaBulkExclusion.nativeCompressedRaySpan n 1 (normalizedRegularVector (G := G)) := by
  let : Fintype (RegularRay G) := (residual_regularNativeRays_finite hf hp hm).fintype
  have hcov (a : ComplexSphere (Bits 2 × Bits 2))
      (ha : ∀ e, MvPolynomial.eval a.val.ofLp (tensorEquationPolynomial G 2 e) = 0) :
      ∃ i, a ∈ phaseRay (normalizedRegularVector (G := G) i) := by
    let A := (matrixEuclideanEquiv 2).symm a.val
    have hn : A ≠ 0 := sphere_matrix_ne_zero a
    have hN := (nativeTensorEquations_iff_polynomials G 2 A).mpr ha
    have hr := (mem_regularNativeRays_iff hn).mpr ⟨hN,twoReplica_regular hf hp hm h hn hN⟩
    exact ⟨⟨_,hr⟩,sphere_mem_phaseRay_of_matrix_ray a ⟨_,hr⟩ rfl⟩
  have hh := NativeTwoReplicaBulkExclusion.native_analytic_bulk_twoReplica_all_zeros_regular G
    (fun _ => ⊤) (fun _ _ _ _ => Submodule.mem_top) normalizedRegularVector
    normalizedRegularVector_norm normalizedRegularVector_zero
    (normalizedRegularVector_jacobian hf hp hm) hcov
  simpa only [orthogonalProjectionMatrix_top] using hh

end
end AdditiveDichotomyRebuild.NativeFullCommutantNoRays
