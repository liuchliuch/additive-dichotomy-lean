import AdditiveDichotomyRebuild.BellPairCoordinateKernel
import AdditiveDichotomyRebuild.BellNativeSiteAdapter
import AdditiveDichotomyRebuild.TwoReplicaUnitaryRigidity
import AdditiveDichotomyRebuild.ProjectiveIsolationFromJacobian

/-!
# Projective Jacobians at Bell crosspoints

Assume projective finiteness at every width and exclude the
product-preserving and common-frame monomial classes. For unitary
Bell forms `B` and `C`, consider a nonzero multiple of their crosspoint
satisfying the native tensor equations. Every vector in the kernel of
the native derivative is radial. Thus the chart Jacobian is injective
at every nonzero pivot and the solution is projectively isolated.

The two forms may differ. No equality of their characters is assumed.
-/

namespace AdditiveDichotomyRebuild.BellResidualProjectiveJacobian

open GateSemantics ReplicaTensorEquations InvertibleTensorLinearization
open InvertibleUnarySolutions TensorMonomialReflection TensorFrameReflection
open TwoReplicaUnitaryRigidity TensorSolutionFlows ProjectiveIsolationFromJacobian
open BellProjectorTangentCore BellPauliVectorization BellNativeFormEquation
open BellJacobianTransport BellTensorPauliTransport BellPairCoordinateKernel
open BellNativeScalarKernel BellScalarRayTransport BellNativeSiteAdapter
open scoped BigOperators Topology Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Literal computational-word encoding is the checked finite pullback. -/
theorem encodePairMatrix_eq_pull (A : PairMatrix) :
    encodePairMatrix A = pull bitsTwoEquiv A := rfl

/-- The two actual replica definitions agree entry by entry. -/
theorem replicated_eq_pull_siteNative {n : ℕ} (U : GateSemantics.QubitMatrix n) :
    replicated 2 U = pull (tensorEquiv bitsTwoEquiv n) (siteNative U) := by
  ext y x
  simp only [replicated_apply, Fin.prod_univ_two, pull, siteNative, regroup,
    BellPauliVectorization.pairAction, siteSplit, tensorEquiv,
    Equiv.piCongrRight_apply, bitsTwoEquiv]
  rfl

theorem tangent_eq_tensorDerivative {t : ℕ} (A H : LocalMatrix t) (n : ℕ) :
    BellProjectorTangentCore.tangent A n H = tensorDerivative A n H := by
  ext y x
  rw [BellProjectorTangentCore.tangent_apply, tensorDerivative_apply]

/-- The original native equation is not replaced by an abstract certificate. -/
theorem nativeTensorEquations_pairSite_iff (G : GateLibrary) (A : PairMatrix) :
    NativeTensorEquations G 2 (encodePairMatrix A) ↔
      ∀ g, siteNative (G.matrix g) * BellProjectorTangentCore.tensorPower A (G.arity g) =
        BellProjectorTangentCore.tensorPower A (G.arity g) * siteNative (G.matrix g) := by
  have hp (n : ℕ) : homogeneous (encodePairMatrix A) n =
      pull (tensorEquiv bitsTwoEquiv n) (BellProjectorTangentCore.tensorPower A n) := rfl
  constructor
  · intro h g
    have he := h g
    rw [replicated_eq_pull_siteNative, hp, ← pull_mul, ← pull_mul] at he
    exact pull_injective (tensorEquiv bitsTwoEquiv _) he
  · intro h g
    rw [replicated_eq_pull_siteNative, hp, ← pull_mul, ← pull_mul, h g]

theorem nativeDerivative_eq_zero_iff_core {G : GateLibrary} {t : ℕ}
    (A H : LocalMatrix t) : nativeDerivative G t A H = 0 ↔
      ∀ g, BellJacobianTransport.linearResidual (G.arity g) (replicated t (G.matrix g)) A H = 0 := by
  rw [nativeDerivative_eq_zero_iff]
  simp only [InvertibleTensorLinearization.residualDerivative_apply,
    BellJacobianTransport.linearResidual, tangent_eq_tensorDerivative]

/-- All independent structural endpoints are now derived from the original
library hypotheses, including the source's all-width finiteness premise. -/
theorem residual_structural_exclusions {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hp : ¬ SatisfiesProductCondition G) :
    ConservationExcluded G.arity G.matrix ∧ SiteSpaceExcluded G.arity G.matrix := by
  exact ⟨physical_collective_zero_residual (noUnaryConservation_of_not_monomial hf hm),
    physical_siteSpace_impossible_residual hm hp⟩

/-- Scalar-only tangent kernel at the source's actual unnormalized Bell crosspoint. -/
theorem residual_bellCross_scalar_kernel {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hp : ¬ SatisfiesProductCondition G)
    (B C : GateSemantics.UnaryMatrix) (hB : IsUnitary B) (hC : IsUnitary C)
    (hsol : NativeTensorEquations G 2 (encodePairMatrix (QubitLegFlattenings.bellCross B C))) :
    ScalarKernel G.arity (fun g => replicated 2 (G.matrix g))
      (encodePairMatrix (QubitLegFlattenings.bellCross B C)) := by
  have hx := residual_structural_exclusions hf hm hp
  have hk := unnormalized_crosspoint_scalar_kernel G.arity G.matrix
    (fun g => (G.unitary g).1) (fun g => (G.unitary g).2) hx.1 hx.2 B C hB.1 hB.2 hC.1 hC.2
    ((nativeTensorEquations_pairSite_iff G _).mp hsol)
  have he := scalar_kernel_pull bitsTwoEquiv G.arity (fun g => siteNative (G.matrix g)) _ hk
  simpa only [← encodePairMatrix_eq_pull, ← replicated_eq_pull_siteNative] using he

/-- Every nonzero representative of every native Bell-to-Bell ray is covered. -/
theorem residual_bellCross_ray_scalar_kernel {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hp : ¬ SatisfiesProductCondition G)
    (B C : GateSemantics.UnaryMatrix) (hB : IsUnitary B) (hC : IsUnitary C)
    (z : ℂ) (hz : z ≠ 0)
    (hsol : NativeTensorEquations G 2 (z • encodePairMatrix (QubitLegFlattenings.bellCross B C))) :
    ScalarKernel G.arity (fun g => replicated 2 (G.matrix g))
      (z • encodePairMatrix (QubitLegFlattenings.bellCross B C)) := by
  have hb : NativeTensorEquations G 2 (encodePairMatrix (QubitLegFlattenings.bellCross B C)) := by
    have he := nativeTensorEquations_smul hsol z⁻¹
    simpa only [smul_smul, inv_mul_cancel₀ hz, one_smul] using he
  exact scalar_kernel_smul G.arity _ _ (residual_bellCross_scalar_kernel hf hm hp B C hB hC hb) z hz

theorem residual_bellCross_ray_nativeDerivative_scalar {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hp : ¬ SatisfiesProductCondition G)
    (B C : GateSemantics.UnaryMatrix) (hB : IsUnitary B) (hC : IsUnitary C)
    (z : ℂ) (hz : z ≠ 0)
    (hsol : NativeTensorEquations G 2 (z • encodePairMatrix (QubitLegFlattenings.bellCross B C)))
    (H : LocalMatrix 2)
    (hH : nativeDerivative G 2 (z • encodePairMatrix (QubitLegFlattenings.bellCross B C)) H = 0) :
    ∃ c : ℂ, H = c • (z • encodePairMatrix (QubitLegFlattenings.bellCross B C)) :=
  residual_bellCross_ray_scalar_kernel hf hm hp B C hB hC z hz hsol H
    ((nativeDerivative_eq_zero_iff_core _ _).mp hH)

/-- The actual projective chart Jacobian, not a stand-in tangent map. -/
theorem chartJacobian_injective_of_native_scalar_kernel {G : GateLibrary} {t : ℕ}
    (A : LocalMatrix t)
    (hk : ∀ H : LocalMatrix t, nativeDerivative G t A H = 0 → ∃ c : ℂ, H = c • A)
    {y x : GateSemantics.Bits t} (ha : A y x ≠ 0) :
    Function.Injective (chartJacobian G t A y x) := by
  intro H K hHK
  have hzero : nativeDerivative G t A ((H : LocalMatrix t) - (K : LocalMatrix t)) = 0 := by
    rw [← fderiv_nativeEquationMap, map_sub]
    exact sub_eq_zero.mpr hHK
  obtain ⟨c, hc⟩ := hk _ hzero
  have hH : (H : LocalMatrix t) y x = 0 := H.property
  have hK : (K : LocalMatrix t) y x = 0 := K.property
  have hentry := congrArg (fun D : LocalMatrix t => D y x) hc
  have hca : c * A y x = 0 := by
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hH, hK, sub_self] using hentry.symm
  have hc0 : c = 0 := (mul_eq_zero.mp hca).resolve_right ha
  apply Subtype.ext
  apply sub_eq_zero.mp
  simpa only [hc0, zero_smul] using hc

theorem residual_bellCross_ray_chartJacobian_injective {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hp : ¬ SatisfiesProductCondition G)
    (B C : GateSemantics.UnaryMatrix) (hB : IsUnitary B) (hC : IsUnitary C)
    (z : ℂ) (hz : z ≠ 0)
    (hsol : NativeTensorEquations G 2 (z • encodePairMatrix (QubitLegFlattenings.bellCross B C)))
    {y x : GateSemantics.Bits 2}
    (ha : (z • encodePairMatrix (QubitLegFlattenings.bellCross B C)) y x ≠ 0) :
    Function.Injective (chartJacobian G 2 (z • encodePairMatrix (QubitLegFlattenings.bellCross B C)) y x) :=
  chartJacobian_injective_of_native_scalar_kernel _
    (residual_bellCross_ray_nativeDerivative_scalar hf hm hp B C hB hC z hz hsol) ha

/-- Stable source-facing crosspoint endpoint for the singular finite-ray cover. -/
theorem residual_bellCross_ray_projectivelyIsolated {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hp : ¬ SatisfiesProductCondition G)
    (B C : GateSemantics.UnaryMatrix) (hB : IsUnitary B) (hC : IsUnitary C)
    (z : ℂ) (hz : z ≠ 0)
    (hsol : NativeTensorEquations G 2 (z • encodePairMatrix (QubitLegFlattenings.bellCross B C))) :
    ProjectivelyIsolated G 2 (z • encodePairMatrix (QubitLegFlattenings.bellCross B C)) := by
  have hb : encodePairMatrix (QubitLegFlattenings.bellCross B C) ≠ 0 := by
    intro he
    apply bellCross_ne_zero B C hB.1 hC.1
    exact pull_injective bitsTwoEquiv he
  have hn := smul_ne_zero hz hb
  obtain ⟨y, x, ha⟩ : ∃ y x,
      (z • encodePairMatrix (QubitLegFlattenings.bellCross B C)) y x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hn (Matrix.ext h)
  exact projectivelyIsolated_of_chartJacobian_injective hsol ha
    (residual_bellCross_ray_chartJacobian_injective hf hm hp B C hB hC z hz hsol ha)

theorem residual_bellCross_projectivelyIsolated {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hp : ¬ SatisfiesProductCondition G)
    (B C : GateSemantics.UnaryMatrix) (hB : IsUnitary B) (hC : IsUnitary C)
    (hsol : NativeTensorEquations G 2 (encodePairMatrix (QubitLegFlattenings.bellCross B C))) :
    ProjectivelyIsolated G 2 (encodePairMatrix (QubitLegFlattenings.bellCross B C)) := by
  simpa only [one_smul] using residual_bellCross_ray_projectivelyIsolated hf hm hp B C hB hC
    1 one_ne_zero (by simpa only [one_smul] using hsol)

end
end AdditiveDichotomyRebuild.BellResidualProjectiveJacobian
