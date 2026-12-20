import AdditiveDichotomyRebuild.FiniteSingularTensorCover
import AdditiveDichotomyRebuild.NativePolynomialJacobianBridge
import AdditiveDichotomyRebuild.NativeTwoReplicaBulkExclusion

/-!
# The two-replica commutant on invariant subspaces of exponential dimension

Assume the projective tower is finite and the library satisfies neither
the product condition nor the monomial condition. These hypotheses give
the finite set of regular solution rays, the covering of the solution
locus and the injectivity of the chart Jacobians used in the analytic argument.

Let `B n` be invariant and suppose every nonzero invariant subspace of
`B n` has dimension at least `exp (κ * n)` for a fixed `κ > 0`. For all
sufficiently large widths, the compressed two-replica commutant equals
the span of the compressed tensor powers of the regular representatives.
-/
namespace AdditiveDichotomyRebuild.ResidualNativeBulkAssembly

open GateSemantics ProjectiveTower ReplicaTensorEquations TensorSolutionFlows
open TwoReplicaUnitaryRigidity SingularTensorCover FiniteSingularTensorCover
open NativePolynomialJacobianBridge NativeTwoReplicaBulkExclusion
open ArbitraryVacuumExcitationDecay CoherentSphereResolution CoherentFiniteZeroCaps
open BulkPhysicalOverlap BulkReplicaCommutant BulkMatrixDensity
open BulkTensorGeometry hiding Bits
open ActualUnaryBulkExclusion BulkDensitySpectrum RankOneSchmidtNeighborhood Filter
open scoped Topology Matrix.Norms.Elementwise

noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev RegularRay (G : GateLibrary) := {L // L ∈ regularNativeRays G}

/-- A chosen actual nonzero native representative of each listed ray.
Choice is only mathematical; no effective enumeration is claimed. -/
def regularRepresentative {G : GateLibrary} (i : RegularRay G) : LocalMatrix 2 :=
  Classical.choose (regularNativeRays_representative i.property)

theorem regularRepresentative_spec {G : GateLibrary} (i : RegularRay G) :
    regularRepresentative i ≠ 0 ∧ NativeTensorEquations G 2 (regularRepresentative i) ∧
      (IsUnit (regularRepresentative i) ∨ BellToBell (decodePairMatrix (regularRepresentative i))) ∧
      i.val = matrixRay (regularRepresentative i) :=
  Classical.choose_spec (regularNativeRays_representative i.property)

def regularVector {G : GateLibrary} (i : RegularRay G) :
    EuclideanSpace ℂ (Bits 2 × Bits 2) :=
  matrixEuclideanEquiv 2 (regularRepresentative i)

theorem regularVector_ne_zero {G : GateLibrary} (i : RegularRay G) : regularVector i ≠ 0 := by
  intro hz
  apply (regularRepresentative_spec i).1
  exact (matrixEuclideanEquiv 2).injective (hz.trans (map_zero _).symm)

def normalizationScalar {G : GateLibrary} (i : RegularRay G) : ℂ :=
  ((‖regularVector i‖ : ℝ) : ℂ)⁻¹

theorem normalizationScalar_ne_zero {G : GateLibrary} (i : RegularRay G) :
    normalizationScalar i ≠ 0 := by
  apply inv_ne_zero
  exact_mod_cast (norm_ne_zero_iff.mpr (regularVector_ne_zero i))

def normalizedRegularVector {G : GateLibrary} (i : RegularRay G) :
    EuclideanSpace ℂ (Bits 2 × Bits 2) :=
  normalizationScalar i • regularVector i

theorem normalizedRegularVector_norm {G : GateLibrary} (i : RegularRay G) :
    ‖normalizedRegularVector i‖ = 1 := by
  simp [normalizedRegularVector, normalizationScalar, norm_smul,
    abs_of_nonneg (norm_nonneg _), norm_ne_zero_iff.mpr (regularVector_ne_zero i)]

theorem normalizedRegularMatrix {G : GateLibrary} (i : RegularRay G) :
    (matrixEuclideanEquiv 2).symm (normalizedRegularVector i) =
      normalizationScalar i • regularRepresentative i := by
  rw [normalizedRegularVector, map_smul]
  exact congrArg (fun A => normalizationScalar i • A)
    ((matrixEuclideanEquiv 2).symm_apply_apply _)

theorem normalizedRegularMatrix_native {G : GateLibrary} (i : RegularRay G) :
    NativeTensorEquations G 2 ((matrixEuclideanEquiv 2).symm (normalizedRegularVector i)) := by
  rw [normalizedRegularMatrix]
  exact nativeTensorEquations_smul (regularRepresentative_spec i).2.1 _

theorem normalizedRegularMatrix_ray {G : GateLibrary} (i : RegularRay G) :
    matrixRay ((matrixEuclideanEquiv 2).symm (normalizedRegularVector i)) = i.val := by
  rw [normalizedRegularMatrix, matrixRay_smul (normalizationScalar_ne_zero i)]
  exact (regularRepresentative_spec i).2.2.2.symm

theorem normalizedRegularMatrix_ne_zero {G : GateLibrary} (i : RegularRay G) :
    (matrixEuclideanEquiv 2).symm (normalizedRegularVector i) ≠ 0 := by
  rw [normalizedRegularMatrix]
  exact smul_ne_zero (normalizationScalar_ne_zero i) (regularRepresentative_spec i).1

theorem normalizedRegularVector_zero {G : GateLibrary} (i : RegularRay G)
    (e : EquationIndex G 2) :
    MvPolynomial.eval (normalizedRegularVector i).ofLp (tensorEquationPolynomial G 2 e) = 0 :=
  (nativeTensorEquations_iff_polynomials G 2 _).mp (normalizedRegularMatrix_native i) e

/-- The original geometric chart conclusion is transported to the original
polynomial's Hermitian tangent complement, rather than postulated anew. -/
theorem normalizedRegularVector_jacobian {G : GateLibrary}
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (i : RegularRay G) :
    ProjectiveJacobianInjective (tensorEquationPolynomial G 2) (normalizedRegularVector i) := by
  let A := (matrixEuclideanEquiv 2).symm (normalizedRegularVector i)
  have hA : A ≠ 0 := normalizedRegularMatrix_ne_zero i
  have hex : ∃ y x, A y x ≠ 0 := by
    by_contra h
    push_neg at h
    apply hA
    ext y x
    exact h y x
  obtain ⟨y, x, hentry⟩ := hex
  have hmem : matrixRay A ∈ regularNativeRays G := by
    rw [normalizedRegularMatrix_ray]
    exact i.property
  exact polynomial_projectiveJacobian_of_native_chart G 2 (normalizedRegularVector i)
    (normalizedRegularVector_norm i) (normalizedRegularMatrix_native i) hentry
    (residual_regular_chartJacobian_injective hf hp hm hA hmem hentry)

/-- The geometric and analytic modules name the same four literal legs. -/
def physicalLeg : QubitLegFlattenings.Leg → ReplicaLeg
  | .outputFirst => .outputFirst
  | .outputSecond => .outputSecond
  | .inputFirst => .inputFirst
  | .inputSecond => .inputSecond

theorem native_leg_matrix (z : EuclideanSpace ℂ (Bits 2 × Bits 2))
    (leg : QubitLegFlattenings.Leg) :
    legMatrix (sourceTwoSiteEquiv.trans (fourLegEquiv (physicalLeg leg))) z =
      QubitLegFlattenings.flatten (decodePairMatrix ((matrixEuclideanEquiv 2).symm z)) leg := by
  cases leg <;> rfl

/-- An actual sphere vector cannot represent the zero matrix. -/
theorem sphere_matrix_ne_zero (a : ComplexSphere (Bits 2 × Bits 2)) :
    (matrixEuclideanEquiv 2).symm a.val ≠ 0 := by
  intro h
  have hz : a.val = 0 := (matrixEuclideanEquiv 2).symm.injective (h.trans (map_zero _).symm)
  have hn := mem_sphere_zero_iff_norm.mp a.property
  rw [hz, norm_zero] at hn
  norm_num at hn

/-- Equality of actual matrix rays becomes equality up to a unit phase
once both Euclidean representatives have unit norm. -/
theorem sphere_mem_phaseRay_of_matrix_ray {G : GateLibrary}
    (a : ComplexSphere (Bits 2 × Bits 2)) (i : RegularRay G)
    (he : matrixRay ((matrixEuclideanEquiv 2).symm a.val) = i.val) :
    a ∈ phaseRay (normalizedRegularVector i) := by
  have he' : matrixRay ((matrixEuclideanEquiv 2).symm a.val) =
      matrixRay ((matrixEuclideanEquiv 2).symm (normalizedRegularVector i)) :=
    he.trans (normalizedRegularMatrix_ray i).symm
  obtain ⟨c, hc, hscalar⟩ := CompactBellRayGeometry.eq_nonzero_smul_of_span_eq
    (sphere_matrix_ne_zero a) he'
  have hv : a.val = c • normalizedRegularVector i := by
    have hh := congrArg (matrixEuclideanEquiv 2) hscalar
    simpa only [map_smul, ContinuousLinearEquiv.apply_symm_apply] using hh
  refine ⟨c, ?_, hv⟩
  have hn := mem_sphere_zero_iff_norm.mp a.property
  rw [hv, norm_smul, normalizedRegularVector_norm, mul_one] at hn
  exact hn

/-- All zero-geometry inputs of the native analytic theorem are obtained
from the original residual classification, with the actual four flattenings. -/
theorem residual_native_sphere_cover {G : GateLibrary}
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G)
    (a : ComplexSphere (Bits 2 × Bits 2))
    (hzero : ∀ e, MvPolynomial.eval a.val.ofLp (tensorEquationPolynomial G 2 e) = 0) :
    a ∈ rankOneLegLocus (fun leg : ReplicaLeg => sourceTwoSiteEquiv.trans (fourLegEquiv leg)) ∨
      ∃ i : RegularRay G, a ∈ phaseRay (normalizedRegularVector i) := by
  have hN : NativeTensorEquations G 2 ((matrixEuclideanEquiv 2).symm a.val) :=
    (nativeTensorEquations_iff_polynomials G 2 _).mpr hzero
  rcases residual_native_finite_or_rank_one_leg hf hp hm (sphere_matrix_ne_zero a) hN
    with hregular | ⟨leg, hleg⟩
  · exact Or.inr ⟨⟨_, hregular⟩, sphere_mem_phaseRay_of_matrix_ray a ⟨_, hregular⟩ rfl⟩
  · apply Or.inl
    refine ⟨physicalLeg leg, ?_⟩
    rw [native_leg_matrix]
    exact hleg.le

/-- The native two-replica bulk span, with finite zero geometry, original
polynomial Jacobians and native common-kernel identities all discharged.
The two-sided physical projection support is retained in the commutant.
The bulk growth hypothesis is the original analytic proposition's hypothesis,
not a substitute claim that the full native Hilbert space has such growth. -/
theorem residual_native_twoReplica_bulk_span
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (B : ∀ n, Submodule ℂ (EuclideanSpace ℂ (Bits n)))
    (hBinv : ∀ n, Invariant (fun g => (flattening (nativeWidthRepresentation G n g)).toLinearMap) (B n))
    (κ : ℝ) (hκ : 0 < κ)
    (hbulk : ∀ n (S : Submodule ℂ (EuclideanSpace ℂ (Bits n))),
      S ≤ B n → S ≠ ⊥ →
      Invariant (fun g => (flattening (nativeWidthRepresentation G n g)).toLinearMap) S →
      Real.exp (κ * n) ≤ (Module.finrank ℂ S : ℝ)) :
    ∀ᶠ n in atTop,
      nativeCompressedCommutant G n (orthogonalProjectionMatrix (B n)) =
        nativeCompressedRaySpan n (orthogonalProjectionMatrix (B n))
          (normalizedRegularVector (G := G)) := by
  letI : Fintype (RegularRay G) := (residual_regularNativeRays_finite hf hp hm).fintype
  exact native_analytic_bulk_twoReplica_original_matrices G B hBinv normalizedRegularVector
    normalizedRegularVector_norm normalizedRegularVector_zero
    (normalizedRegularVector_jacobian hf hp hm)
    (rankOneLegLocus (fun leg : ReplicaLeg => sourceTwoSiteEquiv.trans (fourLegEquiv leg)))
    (residual_native_sphere_cover hf hp hm) Set.Subset.rfl κ hκ hbulk

end
end AdditiveDichotomyRebuild.ResidualNativeBulkAssembly
