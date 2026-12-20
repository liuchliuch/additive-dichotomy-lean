import AdditiveDichotomyRebuild.PolynomialFrechetJacobian
import AdditiveDichotomyRebuild.ProjectiveIsolationFromJacobian

/-!
# Native matrix Jacobians in Euclidean coordinates

Matrix entries identify the Fréchet derivative of the native equations
with the derivative of their coordinate polynomials. At a unit solution,
injectivity in a chart defined by a nonzero entry forces the full kernel
to be the scalar line. This gives injectivity on the orthogonal tangent
space for singular and invertible solutions alike.
-/
namespace AdditiveDichotomyRebuild.NativePolynomialJacobianBridge

open GateSemantics ReplicaTensorEquations InvertibleTensorLinearization
open TensorSolutionFlows ProjectiveIsolationFromJacobian
open PolynomialDirectionalDerivative PolynomialFrechetJacobian
open ArbitraryVacuumExcitationDecay
open scoped Matrix.Norms.Elementwise

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Literal matrix entries, without transpose or conjugation. -/
def matrixCoordinates (t : ℕ) : LocalMatrix t ≃ₗ[ℂ] (Bits t × Bits t → ℂ) where
  toFun A b := A b.1 b.2
  invFun z y x := z (y, x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def matrixCoordinatesContinuous (t : ℕ) :
    LocalMatrix t ≃L[ℂ] (Bits t × Bits t → ℂ) :=
  (matrixCoordinates t).toContinuousLinearEquiv

/-- Actual Hilbert--Schmidt coefficient vector, with the Euclidean norm. -/
def matrixEuclideanEquiv (t : ℕ) :
    LocalMatrix t ≃L[ℂ] EuclideanSpace ℂ (Bits t × Bits t) :=
  (matrixCoordinatesContinuous t).trans
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Bits t × Bits t => ℂ)).symm

@[simp] theorem matrixCoordinatesContinuous_apply (t : ℕ) (A : LocalMatrix t)
    (b : Bits t × Bits t) : matrixCoordinatesContinuous t A b = A b.1 b.2 := rfl

@[simp] theorem matrixEuclideanEquiv_apply (t : ℕ) (A : LocalMatrix t)
    (b : Bits t × Bits t) : matrixEuclideanEquiv t A b = A b.1 b.2 := rfl

@[simp] theorem matrixEuclideanEquiv_symm_apply (t : ℕ)
    (z : EuclideanSpace ℂ (Bits t × Bits t)) (y x : Bits t) :
    (matrixEuclideanEquiv t).symm z y x = z (y, x) := rfl

/-- Each coordinate of the existing native Frechet derivative equals the
literal partial-derivative sum of the original native equation polynomial. -/
theorem native_fderiv_eq_polynomial_derivative (G : GateLibrary) (t : ℕ)
    (A H : LocalMatrix t) (e : EquationIndex G t) :
    (fderiv ℂ (nativeEquationMap G t) A) H e =
      derivativeAt (tensorEquationPolynomial G t e)
        (fun b => A b.1 b.2) (fun b => H b.1 b.2) := by
  let C := matrixCoordinatesContinuous t
  have hC (B : LocalMatrix t) : C B = (fun b => B b.1 b.2) := rfl
  have hp := (hasFDerivAt_eval (tensorEquationPolynomial G t e) (C A)).comp A C.hasFDerivAt
  have hpoly : HasFDerivAt (fun B : LocalMatrix t => nativeEquationMap G t B e)
      ((derivativeCLM (tensorEquationPolynomial G t e) (C A)).comp C.toContinuousLinearMap) A := by
    simpa only [Function.comp_def, nativeEquationMap_eq_polynomial_eval, hC]
      using hp
  have hn := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : EquationIndex G t => ℂ) e).hasFDerivAt.comp A
    (hasFDerivAt_nativeEquationMap G t A)
  have he := congrArg (fun L : LocalMatrix t →L[ℂ] ℂ => L H) (hpoly.unique hn)
  rw [fderiv_nativeEquationMap]
  exact he.symm

/-- Radial tangents lie in the actual Jacobian kernel at every native zero,
without an invertibility assumption. This follows by differentiating the
literal scalar solution curve. -/
theorem native_radial_derivative_zero {G : GateLibrary} {t : ℕ} {A : LocalMatrix t}
    (hA : NativeTensorEquations G t A) :
    (fderiv ℂ (nativeEquationMap G t) A) A = 0 := by
  have hline : HasDerivAt (fun s : ℂ => s • A) A 1 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℂ)).smul_const A
  have hn := (hasFDerivAt_nativeEquationMap G t A).comp_hasDerivAt_of_eq
    (1 : ℂ) hline (one_smul ℂ A).symm
  change HasDerivAt (fun s : ℂ => nativeEquationMap G t (s • A))
    (nativeDerivative G t A A) (1 : ℂ) at hn
  have he : (fun s : ℂ => nativeEquationMap G t (s • A)) = fun _ => 0 := by
    funext s
    exact (nativeEquationMap_eq_zero_iff G t (s • A)).mpr (nativeTensorEquations_smul hA s)
  rw [he] at hn
  rw [fderiv_nativeEquationMap]
  exact hn.unique (hasDerivAt_const (1 : ℂ) (0 : EquationIndex G t → ℂ))

/-- An injective nonzero-entry chart gives exactly the scalar full kernel
at any native solution, including a singular Bell crosspoint. -/
theorem native_scalar_kernel_of_chart {G : GateLibrary} {t : ℕ} {A : LocalMatrix t}
    (hA : NativeTensorEquations G t A) {y x : Bits t} (ha : A y x ≠ 0)
    (hJ : Function.Injective (chartJacobian G t A y x)) (H : LocalMatrix t)
    (hH : (fderiv ℂ (nativeEquationMap G t) A) H = 0) :
    ∃ c : ℂ, H = c • A := by
  let c : ℂ := H y x / A y x
  have hentry : (H - c • A) y x = 0 := by
    change H y x - c * A y x = 0
    simp [c, ha]
  let V : chartTangent y x := ⟨H - c • A, hentry⟩
  have hV : chartJacobian G t A y x V = chartJacobian G t A y x 0 := by
    change (fderiv ℂ (nativeEquationMap G t) A) (H - c • A) =
      (fderiv ℂ (nativeEquationMap G t) A) 0
    rw [map_sub, map_smul, hH, native_radial_derivative_zero hA, smul_zero,
      sub_self, map_zero]
  have he := congrArg Subtype.val (hJ hV)
  exact ⟨c, sub_eq_zero.mp he⟩

/-- The original polynomial Jacobian on the Hermitian orthogonal tangent
space follows from a scalar kernel of the actual native matrix derivative.
This is an interface conversion, not a new scalar-kernel assumption in any
source-facing theorem. -/
theorem polynomial_projectiveJacobian_of_native_scalar_kernel
    (G : GateLibrary) (t : ℕ) (z : EuclideanSpace ℂ (Bits t × Bits t))
    (hz : ‖z‖ = 1)
    (hker : ∀ H : LocalMatrix t,
      (fderiv ℂ (nativeEquationMap G t) ((matrixEuclideanEquiv t).symm z)) H = 0 →
        ∃ c : ℂ, H = c • (matrixEuclideanEquiv t).symm z) :
    ProjectiveJacobianInjective (tensorEquationPolynomial G t) z := by
  intro v hv hd
  have hD : (fderiv ℂ (nativeEquationMap G t) ((matrixEuclideanEquiv t).symm z))
      ((matrixEuclideanEquiv t).symm v) = 0 := by
    funext e
    rw [native_fderiv_eq_polynomial_derivative]
    exact hd e
  obtain ⟨c, hc⟩ := hker _ hD
  have hvc : v = c • z := by
    have he := congrArg (matrixEuclideanEquiv t) hc
    simpa only [ContinuousLinearEquiv.apply_symm_apply, map_smul] using he
  rw [hvc] at hv ⊢
  have hc0 : c = 0 := by
    simpa [inner_smul_right, inner_self_eq_norm_sq_to_K, hz] using hv
  simp only [hc0, zero_smul]

/-- The exact Jacobian hypothesis used by native analytic bulk exclusion is
now derived from the existing genuine matrix chart theorem. There is no
invertibility, positivity, character, or extra regularity hypothesis. -/
theorem polynomial_projectiveJacobian_of_native_chart
    (G : GateLibrary) (t : ℕ) (z : EuclideanSpace ℂ (Bits t × Bits t))
    (hz : ‖z‖ = 1)
    (hN : NativeTensorEquations G t ((matrixEuclideanEquiv t).symm z))
    {y x : Bits t} (ha : z (y, x) ≠ 0)
    (hJ : Function.Injective
      (chartJacobian G t ((matrixEuclideanEquiv t).symm z) y x)) :
    ProjectiveJacobianInjective (tensorEquationPolynomial G t) z := by
  apply polynomial_projectiveJacobian_of_native_scalar_kernel G t z hz
  intro H hH
  exact native_scalar_kernel_of_chart hN ha hJ H hH

end
end AdditiveDichotomyRebuild.NativePolynomialJacobianBridge
