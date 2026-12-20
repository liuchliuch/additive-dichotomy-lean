import AdditiveDichotomyRebuild.ActualUnaryBootstrap
import AdditiveDichotomyRebuild.FiniteUnarySymmetry
import AdditiveDichotomyRebuild.NativePolynomialJacobianBridge
import AdditiveDichotomyRebuild.FiniteCharacterUnaryAdapter

/-!
# Original native unary zero geometry for an actual lift of K

The actual native polynomials, their projective Jacobians and their unit
sphere zero cover are obtained from unary tensor classification and the
literal projective image of the supplied ordinary lift. No zero-cover or
regularity premise is supplied by the caller.
-/
namespace AdditiveDichotomyRebuild.NativeUnaryZeroGeometry

open GateSemantics ProjectiveTower ReplicaTensorEquations TensorSolutionFlows
open SingularUnarySolutions InvertibleUnarySolutions FiniteUnarySymmetry
open UnarySymmetryGroups FiniteCharacterUnaryAdapter
open NativePolynomialJacobianBridge NativeBulkCoordinateTransport TensorCoordinateRelabeling
open ActualUnaryBootstrap RestrictedBulkCommutant BulkUnaryOverlap
open CoherentSphereResolution CoherentFiniteZeroCaps ArbitraryVacuumExcitationDecay
open BulkTensorGeometry hiding Bits
open RankOneSchmidtNeighborhood
open scoped Topology Matrix.Norms.Elementwise

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The actual site-major unary vector corresponding to physical 2 by 2 coordinates. -/
def nativeVector (z : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    EuclideanSpace ℂ (Bits 1 × Bits 1) :=
  (coordinateReindex sourceUnarySiteEquiv).symm z

def nativeMatrix (z : EuclideanSpace ℂ (Fin 2 × Fin 2)) : LocalMatrix 1 :=
  (matrixEuclideanEquiv 1).symm (nativeVector z)

theorem nativeMatrix_injective : Function.Injective nativeMatrix :=
  (matrixEuclideanEquiv 1).symm.injective.comp
    (coordinateReindex sourceUnarySiteEquiv).symm.injective

@[simp] theorem nativeMatrix_apply (z : EuclideanSpace ℂ (Fin 2 × Fin 2))
    (y x : Bits 1) : nativeMatrix z y x = z (y 0, x 0) := by
  change nativeVector z (y, x) = _
  rw [nativeVector, ← coordinateReindex_symm_apply, coordinateReindex_apply]
  rfl

theorem nativeMatrix_eq_encode (z : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    nativeMatrix z = encodeUnaryMatrix (legMatrix (Equiv.refl _) z) := by
  ext y x
  rw [nativeMatrix_apply]
  rfl

@[simp] theorem nativeMatrix_zero : nativeMatrix 0 = 0 := by
  ext y x
  simp [nativeMatrix_apply]
@[simp] theorem nativeMatrix_smul (c : ℂ) (z : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    nativeMatrix (c • z) = c • nativeMatrix z := by
  ext y x
  simp [nativeMatrix_apply]

@[simp] theorem nativeMatrix_normalized (a : FiniteCharacterAsymptotics.U2) :
    nativeMatrix (normalizedUnaryRay a) =
      (1 / (Real.sqrt 2 : ℂ)) • encodeUnaryMatrix (FiniteCharacterAsymptotics.matrix a) := by
  ext y x
  rw [nativeMatrix_apply]
  rfl

theorem nativeMatrix_normalized_isUnit (a : FiniteCharacterAsymptotics.U2) :
    IsUnit (nativeMatrix (normalizedUnaryRay a)) := by
  rw [nativeMatrix_normalized]
  apply isUnit_smul _ unaryNormalization_ne_zero
  apply (reindex_isUnit_iff bitsOneEquiv _).mpr
  have hu := FiniteCharacterAsymptotics.matrix_isUnitary a
  exact ⟨⟨_, _, hu.2, hu.1⟩, rfl⟩

/-- Evaluation after the physical coordinate rename is exactly the original
native matrix equation, including zero-arity native gates. -/
theorem nativeMatrix_equations_iff (G : GateLibrary)
    (z : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    NativeTensorEquations G 1 (nativeMatrix z) ↔
      ∀ j, MvPolynomial.eval z.ofLp (nativePolynomials G j) = 0 := by
  rw [nativeTensorEquations_iff_polynomials]
  apply forall_congr'
  intro j
  have h := eval_coordinateReindex sourceUnarySiteEquiv
    (tensorEquationPolynomial G 1 j) (nativeVector z)
  rw [show coordinateReindex sourceUnarySiteEquiv (nativeVector z) = z from
    (coordinateReindex sourceUnarySiteEquiv).apply_symm_apply z] at h
  change MvPolynomial.eval (nativeVector z).ofLp (tensorEquationPolynomial G 1 j) = 0 ↔ _
  rw [← h]

/-- The chosen lift's literal projective image puts every representative in K. -/
theorem lift_native {G : GateLibrary} (L : Subgroup UnarySymmetryGroups.U2)
    (hL : L.map projectivize = K G) (a : pullbackLift L) :
    NativeTensorEquations G 1 (nativeMatrix (normalizedUnaryRay a.val)) := by
  have hK : projectivize (unaryUnitaryEquiv a.val) ∈ K G := by
    rw [← hL]
    exact Subgroup.mem_map.mpr ⟨unaryUnitaryEquiv a.val, a.property, rfl⟩
  have hN := (exactUnarySymmetry_iff_native G (toFrame (unaryUnitaryEquiv a.val))).mp
    ((projectivize_mem_K_iff G _).mp hK)
  rw [nativeMatrix_normalized]
  exact nativeTensorEquations_smul hN _

theorem lift_zero {G : GateLibrary} (L : Subgroup UnarySymmetryGroups.U2)
    (hL : L.map projectivize = K G) (a : pullbackLift L) (j : EquationIndex G 1) :
    MvPolynomial.eval (normalizedUnaryRay a.val).ofLp (nativePolynomials G j) = 0 :=
  (nativeMatrix_equations_iff G _).mp (lift_native L hL a) j

/-- Actual native chart injectivity implies the polynomial Hermitian-tangent
Jacobian used by the analytic unary bootstrap. -/
theorem lift_regular {G : GateLibrary}
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (L : Subgroup UnarySymmetryGroups.U2) (hL : L.map projectivize = K G)
    (a : pullbackLift L) :
    ProjectiveJacobianInjective (nativePolynomials G) (normalizedUnaryRay a.val) := by
  let z := nativeVector (normalizedUnaryRay a.val)
  have hz : ‖z‖ = 1 := ((coordinateReindex sourceUnarySiteEquiv).symm.norm_map _).trans
    (normalizedUnaryRay_norm a.val)
  have hunit := nativeMatrix_normalized_isUnit a.val
  have hN := lift_native L hL a
  obtain ⟨y, x, ha⟩ : ∃ y x, nativeMatrix (normalizedUnaryRay a.val) y x ≠ 0 := by
    by_contra h
    push Not at h
    exact hunit.ne_zero (Matrix.ext h)
  have hj := polynomial_projectiveJacobian_of_native_chart G 1 z hz hN ha
    (residual_unary_chartJacobian_injective hf hm hunit hN ha)
  have h := projectiveJacobian_reindex sourceUnarySiteEquiv
    (tensorEquationPolynomial G 1) z hj
  simpa only [z, nativeVector, LinearIsometryEquiv.apply_symm_apply] using h

/-- A noninvertible physical unary matrix has one of the actual qubit-leg
flattenings of rank at most one. -/
theorem singular_mem_rankOneLegLocus (a : ComplexSphere (Fin 2 × Fin 2))
    (hA : ¬ IsUnit (nativeMatrix a.val)) :
    a ∈ rankOneLegLocus (fun leg : UnaryLeg => unaryLegEquiv leg) := by
  refine ⟨.output, ?_⟩
  let X : UnaryMatrix := legMatrix (Equiv.refl _) a.val
  change Matrix.rank X ≤ 1
  have hle : Matrix.rank X ≤ 2 := by
    simpa using Matrix.rank_le_card_width X
  by_contra h
  have hr : Matrix.rank X = Fintype.card Bit := by simp only [Fintype.card_fin]; omega
  have hu : IsUnit X := Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr)
  apply hA
  rw [nativeMatrix_eq_encode]
  exact (reindex_isUnit_iff bitsOneEquiv X).mpr hu

/-- Every invertible native zero is the phase ray of an actual lift element. -/
theorem sphere_zero_phaseRay_of_unit {G : GateLibrary}
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (L : Subgroup UnarySymmetryGroups.U2) (hL : L.map projectivize = K G)
    (a : ComplexSphere (Fin 2 × Fin 2))
    (hN : NativeTensorEquations G 1 (nativeMatrix a.val))
    (hu : IsUnit (nativeMatrix a.val)) :
    ∃ l : pullbackLift L, a ∈ phaseRay (normalizedUnaryRay l.val) := by
  obtain ⟨c, hc, u, huK, he⟩ :=
    (residual_invertible_native_iff_scalar_K hf hm (nativeMatrix a.val)).mp ⟨hu, hN⟩
  rw [← hL] at huK
  obtain ⟨v, hv, hproj⟩ := Subgroup.mem_map.mp huK
  obtain ⟨d, hd, hdu⟩ := (projectivize_eq_iff v u).mp hproj
  let l : pullbackLift L := ⟨unaryUnitaryEquiv.symm v, by
    change unaryUnitaryEquiv (unaryUnitaryEquiv.symm v) ∈ L
    simpa using hv⟩
  let k : ℂ := 1 / (Real.sqrt 2 : ℂ)
  let s : ℂ := (c * d) * k⁻¹
  have hz : a.val = s • normalizedUnaryRay l.val := by
    apply nativeMatrix_injective
    rw [nativeMatrix_smul, nativeMatrix_normalized]
    have hmat : FiniteCharacterAsymptotics.matrix l.val = UnarySymmetryGroups.matrix v := rfl
    rw [hmat, he, hdu]
    change c • (d • encodeUnaryMatrix (UnarySymmetryGroups.matrix v)) =
      s • (k • encodeUnaryMatrix (UnarySymmetryGroups.matrix v))
    rw [smul_smul, smul_smul]
    dsimp [s]
    rw [mul_assoc, inv_mul_cancel₀ unaryNormalization_ne_zero, mul_one]
  refine ⟨l, s, ?_, hz⟩
  have hn := mem_sphere_zero_iff_norm.mp a.property
  rw [hz, norm_smul, normalizedUnaryRay_norm, mul_one] at hn
  exact hn

/-- Actual scalar-K classification and actual projective lift coverage give
the sphere cover by lift phase rays and the true rank-one leg locus. -/
theorem sphere_zero_cover {G : GateLibrary}
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (L : Subgroup UnarySymmetryGroups.U2) (hL : L.map projectivize = K G)
    (a : ComplexSphere (Fin 2 × Fin 2))
    (hzero : ∀ j, MvPolynomial.eval a.val.ofLp (nativePolynomials G j) = 0) :
    a ∈ rankOneLegLocus (fun leg : UnaryLeg => unaryLegEquiv leg) ∨
      ∃ l : pullbackLift L, a ∈ phaseRay (normalizedUnaryRay l.val) := by
  have hN := (nativeMatrix_equations_iff G a.val).mpr hzero
  by_cases hu : IsUnit (nativeMatrix a.val)
  · exact Or.inr (sphere_zero_phaseRay_of_unit hf hm L hL a hN hu)
  · exact Or.inl (singular_mem_rankOneLegLocus a hu)

end
end AdditiveDichotomyRebuild.NativeUnaryZeroGeometry
