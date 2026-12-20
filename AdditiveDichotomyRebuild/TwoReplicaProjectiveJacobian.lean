import AdditiveDichotomyRebuild.TwoReplicaCollectiveScalar
import AdditiveDichotomyRebuild.ProjectiveIsolationFromJacobian
import Mathlib.Analysis.Matrix.Normed

/-!
# Jacobian kernels and projective isolation of two-replica solutions

Assume `NoUnaryConservation` and suppose the library lies outside the
product-preserving and common-frame monomial classes. Decomposition
into Hermitian parts extends the scalarity result for collective
conservation laws to complex matrices. At each invertible native
solution `A`, the kernel of `nativeDerivative` is the complex line
spanned by `A`. Hence `chartJacobian` is injective in any chart
defined by a nonzero entry of `A`, and `A` is projectively isolated.

For libraries outside the common-frame monomial class, projective
finiteness at every width implies `NoUnaryConservation`. The final
theorems apply this implication. The elementwise matrix norm is used
only for finite-dimensional calculus.
-/

namespace AdditiveDichotomyRebuild.TwoReplicaProjectiveJacobian

open GateSemantics TensorMonomialReflection TensorFrameReflection
open ReplicaTensorEquations InvertibleTensorLinearization TensorSolutionFlows
open InvertibleUnarySolutions TwoReplicaCorrelationRange TwoReplicaCollectiveScalar
open ProjectiveIsolationFromJacobian
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

/-! ## Every complex tangent is a sum of two actual Hermitian parts -/

/-- The second Hermitian part is the Hermitian part of `-i Z`, so the
reconstruction uses the actual adjoint, not an assumed real form. -/
theorem matrix_eq_hermitian_parts {α : Type*} [Fintype α]
    (Z : Matrix α α ℂ) :
    Z = hermitianPart Z + Complex.I • hermitianPart (-Complex.I • Z) := by
  ext y x
  apply Complex.ext <;>
    simp [hermitianPart, Matrix.conjTranspose_apply, Complex.mul_re, Complex.mul_im] <;>
    ring

/-- Unitary native gates make the collective commutant adjoint-stable.
Consequently both Hermitian parts of every complex collective tangent
obey the same literal collective equations. -/
theorem collectiveCommutes_hermitianPart {G : GateLibrary} {t : ℕ}
    {Z : LocalMatrix t} (hZ : CollectiveCommutes G t Z) :
    CollectiveCommutes G t (hermitianPart Z) :=
  collectiveCommutes_smul
    (collectiveCommutes_add hZ (collectiveCommutes_adjoint hZ)) (1 / 2 : ℂ)

/-- Scalarity of the full complex two-replica collective commutant,
without a projective-finiteness or projective-isolation premise. -/
theorem two_replica_collective_scalar {G : GateLibrary}
    (hG : NoUnaryConservation G) (hP : ¬ SatisfiesProductCondition G)
    (hM : ¬ SatisfiesMonomialCondition G)
    {Z : LocalMatrix 2} (hZ : CollectiveCommutes G 2 Z) :
    ∃ c : ℂ, Z = c • (1 : LocalMatrix 2) := by
  obtain ⟨a, ha⟩ := hermitian_two_replica_collective_scalar hG hP hM
    (hermitianPart_hermitian Z) (collectiveCommutes_hermitianPart hZ)
  obtain ⟨b, hb⟩ := hermitian_two_replica_collective_scalar hG hP hM
    (hermitianPart_hermitian (-Complex.I • Z))
    (collectiveCommutes_hermitianPart (collectiveCommutes_smul hZ (-Complex.I)))
  refine ⟨a + Complex.I * b, ?_⟩
  calc
    Z = hermitianPart Z + Complex.I • hermitianPart (-Complex.I • Z) :=
      matrix_eq_hermitian_parts Z
    _ = (a + Complex.I * b) • (1 : LocalMatrix 2) := by
      rw [ha, hb, smul_smul, add_smul]

/-! ## The literal native derivative, not an abstract tangent space -/

/-- At every actual invertible two-replica solution, the kernel of the
already defined native derivative is exactly the scalar line. The proof
uses the actual inverse coordinate `H = A * Z` from general linearization. -/
theorem two_replica_nativeDerivative_kernel {G : GateLibrary}
    (hG : NoUnaryConservation G) (hP : ¬ SatisfiesProductCondition G)
    (hM : ¬ SatisfiesMonomialCondition G)
    {A : LocalMatrix 2} (hA : IsUnit A) (hsol : NativeTensorEquations G 2 A)
    (H : LocalMatrix 2) :
    nativeDerivative G 2 A H = 0 ↔ ∃ c : ℂ, H = c • A := by
  rw [← fderiv_nativeEquationMap]
  constructor
  · intro h
    obtain ⟨Z, rfl, hZ⟩ := (native_jacobian_kernel_iff_exists hA hsol H).mp h
    obtain ⟨c, rfl⟩ := two_replica_collective_scalar hG hP hM hZ
    exact ⟨c, by rw [mul_smul_comm, mul_one]⟩
  · rintro ⟨c, rfl⟩
    exact scalar_tangent_in_native_jacobian_kernel hA hsol c

/-- The same exact kernel statement for Mathlib's complex Fréchet
derivative of the existing native polynomial equation map. -/
theorem two_replica_native_jacobian_kernel {G : GateLibrary}
    (hG : NoUnaryConservation G) (hP : ¬ SatisfiesProductCondition G)
    (hM : ¬ SatisfiesMonomialCondition G)
    {A : LocalMatrix 2} (hA : IsUnit A) (hsol : NativeTensorEquations G 2 A)
    (H : LocalMatrix 2) :
    (fderiv ℂ (nativeEquationMap G 2) A) H = 0 ↔ ∃ c : ℂ, H = c • A := by
  simpa only [fderiv_nativeEquationMap] using
    two_replica_nativeDerivative_kernel hG hP hM hA hsol H

/-- Equality of actual submodules, in addition to the pointwise kernel
characterization. No quotient or substitute equation family is introduced. -/
theorem two_replica_nativeDerivative_ker_eq_span {G : GateLibrary}
    (hG : NoUnaryConservation G) (hP : ¬ SatisfiesProductCondition G)
    (hM : ¬ SatisfiesMonomialCondition G)
    {A : LocalMatrix 2} (hA : IsUnit A) (hsol : NativeTensorEquations G 2 A) :
    (nativeDerivative G 2 A).ker = Submodule.span ℂ {A} := by
  ext H
  change nativeDerivative G 2 A H = 0 ↔ H ∈ Submodule.span ℂ {A}
  rw [two_replica_nativeDerivative_kernel hG hP hM hA hsol,
    Submodule.mem_span_singleton]
  exact exists_congr (fun c => eq_comm)

/-- The pre-existing projective chart derivative is injective in every
nonzero-entry chart at every invertible two-replica solution. -/
theorem two_replica_chartJacobian_injective {G : GateLibrary}
    (hG : NoUnaryConservation G) (hP : ¬ SatisfiesProductCondition G)
    (hM : ¬ SatisfiesMonomialCondition G)
    {A : LocalMatrix 2} (hA : IsUnit A) (hsol : NativeTensorEquations G 2 A)
    {y x : Bits 2} (ha : A y x ≠ 0) :
    Function.Injective (chartJacobian G 2 A y x) := by
  intro H K hHK
  have hzero : (fderiv ℂ (nativeEquationMap G 2) A)
      ((H : LocalMatrix 2) - (K : LocalMatrix 2)) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hHK
  obtain ⟨c, hc⟩ := (two_replica_native_jacobian_kernel hG hP hM hA hsol _).mp hzero
  have hH : (H : LocalMatrix 2) y x = 0 := H.property
  have hK : (K : LocalMatrix 2) y x = 0 := K.property
  have hentry := congrArg (fun B : LocalMatrix 2 => B y x) hc
  have hca : c * A y x = 0 := by
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hH, hK, sub_self]
      using hentry.symm
  have hc0 : c = 0 := (mul_eq_zero.mp hca).resolve_right ha
  apply Subtype.ext
  apply sub_eq_zero.mp
  simpa only [hc0, zero_smul] using hc

/-! ## Genuine neighborhoods of the actual native solution set -/

/-- The projective isolation conclusion is topological: the actual native
polynomial map augmented by a nonzero matrix entry has an injective
derivative, so its actual fiber is locally a singleton. -/
theorem two_replica_invertible_projectivelyIsolated {G : GateLibrary}
    (hG : NoUnaryConservation G) (hP : ¬ SatisfiesProductCondition G)
    (hM : ¬ SatisfiesMonomialCondition G)
    {A : LocalMatrix 2} (hA : IsUnit A) (hsol : NativeTensorEquations G 2 A) :
    ProjectivelyIsolated G 2 A := by
  obtain ⟨y, x, ha⟩ : ∃ y x, A y x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hA.ne_zero (Matrix.ext h)
  exact projectivelyIsolated_of_chartJacobian_injective hsol ha
    (two_replica_chartJacobian_injective hG hP hM hA hsol ha)

/-- Every sufficiently close native solution, with no invertibility
assumption on that nearby solution, lies on the same nonzero scalar ray. -/
theorem two_replica_invertible_eventually_scalar {G : GateLibrary}
    (hG : NoUnaryConservation G) (hP : ¬ SatisfiesProductCondition G)
    (hM : ¬ SatisfiesMonomialCondition G)
    {A : LocalMatrix 2} (hA : IsUnit A) (hsol : NativeTensorEquations G 2 A) :
    ∀ᶠ B in 𝓝 A, NativeTensorEquations G 2 B →
      ∃ c : ℂ, c ≠ 0 ∧ B = c • A :=
  eventually_scalar_of_projectivelyIsolated
    (two_replica_invertible_projectivelyIsolated hG hP hM hA hsol)

/-! ## The manuscript's original residual assumptions -/

/-- Original all-width residual assumptions imply the stronger hypothesis
above through the existing collective-conservation theorem. -/
theorem residual_two_replica_nativeDerivative_kernel {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hP : ¬ SatisfiesProductCondition G) (hM : ¬ SatisfiesMonomialCondition G)
    {A : LocalMatrix 2} (hA : IsUnit A) (hsol : NativeTensorEquations G 2 A)
    (H : LocalMatrix 2) :
    nativeDerivative G 2 A H = 0 ↔ ∃ c : ℂ, H = c • A :=
  two_replica_nativeDerivative_kernel
    (noUnaryConservation_of_not_monomial hf hM) hP hM hA hsol H

theorem residual_two_replica_chartJacobian_injective {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hP : ¬ SatisfiesProductCondition G) (hM : ¬ SatisfiesMonomialCondition G)
    {A : LocalMatrix 2} (hA : IsUnit A) (hsol : NativeTensorEquations G 2 A)
    {y x : Bits 2} (ha : A y x ≠ 0) :
    Function.Injective (chartJacobian G 2 A y x) :=
  two_replica_chartJacobian_injective
    (noUnaryConservation_of_not_monomial hf hM) hP hM hA hsol ha

theorem residual_two_replica_invertible_projectivelyIsolated {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hP : ¬ SatisfiesProductCondition G) (hM : ¬ SatisfiesMonomialCondition G)
    {A : LocalMatrix 2} (hA : IsUnit A) (hsol : NativeTensorEquations G 2 A) :
    ProjectivelyIsolated G 2 A :=
  two_replica_invertible_projectivelyIsolated
    (noUnaryConservation_of_not_monomial hf hM) hP hM hA hsol

theorem residual_two_replica_invertible_eventually_scalar {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hP : ¬ SatisfiesProductCondition G) (hM : ¬ SatisfiesMonomialCondition G)
    {A : LocalMatrix 2} (hA : IsUnit A) (hsol : NativeTensorEquations G 2 A) :
    ∀ᶠ B in 𝓝 A, NativeTensorEquations G 2 B →
      ∃ c : ℂ, c ≠ 0 ∧ B = c • A :=
  two_replica_invertible_eventually_scalar
    (noUnaryConservation_of_not_monomial hf hM) hP hM hA hsol

end

end AdditiveDichotomyRebuild.TwoReplicaProjectiveJacobian
