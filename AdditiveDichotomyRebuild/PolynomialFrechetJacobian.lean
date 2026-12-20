import AdditiveDichotomyRebuild.ArbitraryVacuumExcitationDecay
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Literal polynomial partials coincide with the analytic complex Frechet
 derivative. This identifies the existing projective tangent-complement
 condition with the actual analytic Jacobian, without a derivative oracle. -/
namespace AdditiveDichotomyRebuild.PolynomialFrechetJacobian
open PolynomialDirectionalDerivative ArbitraryVacuumExcitationDecay
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
variable {α ν : Type*} [Fintype α] [DecidableEq α]

/-- The continuous form of the literal polynomial directional derivative. -/
def derivativeCLM (f : MvPolynomial α ℂ) (z : α → ℂ) : (α → ℂ) →L[ℂ] ℂ :=
  (derivativeLinear f z).toContinuousLinearMap

@[simp] theorem derivativeCLM_apply (f : MvPolynomial α ℂ) (z v : α → ℂ) :
    derivativeCLM f z v = derivativeAt f z v := rfl

/-- The algebraic partial derivative sum is the actual Frechet derivative. -/
theorem hasFDerivAt_eval (f : MvPolynomial α ℂ) (z : α → ℂ) :
    HasFDerivAt (fun w : α → ℂ => MvPolynomial.eval w f) (derivativeCLM f z) z := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have he : derivativeCLM (MvPolynomial.C c) z = 0 := by
      ext v
      simp
    simpa [he] using (hasFDerivAt_const c z)
  | add f g hf hg =>
    have he : derivativeCLM (f + g) z = derivativeCLM f z + derivativeCLM g z := by
      ext v
      exact derivativeAt_add f g z v
    rw [he]
    convert! hf.add hg using 1
    funext w
    simp
  | mul_X f j hf =>
    have hj : HasFDerivAt (fun w : α → ℂ => w j) (ContinuousLinearMap.proj j) z :=
      (ContinuousLinearMap.proj j : (α → ℂ) →L[ℂ] ℂ).hasFDerivAt
    have he : derivativeCLM (f * MvPolynomial.X j) z =
        MvPolynomial.eval z f • (ContinuousLinearMap.proj j) + z j • derivativeCLM f z := by
      ext v
      simp only [derivativeCLM_apply, derivativeAt_mul, derivativeAt_X,
        MvPolynomial.eval_X, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    rw [he]
    convert! hf.mul hj using 1
    funext w
    simp

/-- The actual derivative in the Euclidean norm used by coherent tensors. -/
def euclideanDerivativeCLM (f : MvPolynomial α ℂ) (z : EuclideanSpace ℂ α) :
    EuclideanSpace ℂ α →L[ℂ] ℂ :=
  (derivativeCLM f z.ofLp).comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : α => ℂ)).toContinuousLinearMap

@[simp] theorem euclideanDerivativeCLM_apply (f : MvPolynomial α ℂ)
    (z v : EuclideanSpace ℂ α) :
    euclideanDerivativeCLM f z v = derivativeAt f z.ofLp v.ofLp := rfl

theorem hasFDerivAt_euclidean_eval (f : MvPolynomial α ℂ) (z : EuclideanSpace ℂ α) :
    HasFDerivAt (fun w : EuclideanSpace ℂ α => MvPolynomial.eval w.ofLp f)
      (euclideanDerivativeCLM f z) z := by
  exact (hasFDerivAt_eval f z.ofLp).comp z
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : α => ℂ)).hasFDerivAt

theorem fderiv_euclidean_eval (f : MvPolynomial α ℂ) (z v : EuclideanSpace ℂ α) :
    fderiv ℂ (fun w : EuclideanSpace ℂ α => MvPolynomial.eval w.ofLp f) z v =
      derivativeAt f z.ofLp v.ofLp := by
  rw [(hasFDerivAt_euclidean_eval f z).fderiv]
  rfl

/-- The projective tangent-complement condition is the genuine analytic
Jacobian condition, not an independent polynomial-derivative hypothesis. -/
theorem projectiveJacobianInjective_iff_fderiv
    (F : ν → MvPolynomial α ℂ) (z : EuclideanSpace ℂ α) :
    ProjectiveJacobianInjective F z ↔
      ∀ v : EuclideanSpace ℂ α, inner ℂ z v = 0 →
        (∀ j, fderiv ℂ (fun w : EuclideanSpace ℂ α => MvPolynomial.eval w.ofLp (F j))
          z v = 0) → v = 0 := by
  simp only [ProjectiveJacobianInjective, fderiv_euclidean_eval]
/-- Euler's identity gives the actual analytic radial derivative. -/
theorem homogeneous_radial_derivative (f : MvPolynomial α ℂ) (r : ℕ)
    (hf : f.IsHomogeneous r) (z : EuclideanSpace ℂ α) :
    euclideanDerivativeCLM f z z = (r : ℂ) * MvPolynomial.eval z.ofLp f := by
  have h := congrArg (MvPolynomial.eval z.ofLp) hf.sum_X_mul_pderiv
  simpa [derivativeAt] using h

/-- At a homogeneous common zero the tangent-complement Jacobian is
injective exactly when the full analytic derivative kernel is the radial line. -/
theorem projectiveJacobianInjective_iff_radial_kernel
    (d : ν → ℕ) (F : ν → MvPolynomial α ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (d j))
    (z : EuclideanSpace ℂ α) (hz : ‖z‖ = 1)
    (hzero : ∀ j, MvPolynomial.eval z.ofLp (F j) = 0) :
    ProjectiveJacobianInjective F z ↔
      ∀ v : EuclideanSpace ℂ α,
        (∀ j, euclideanDerivativeCLM (F j) z v = 0) ↔ ∃ c : ℂ, v = c • z := by
  have hr (j : ν) : euclideanDerivativeCLM (F j) z z = 0 := by
    rw [homogeneous_radial_derivative (F j) (d j) (hF j), hzero j, mul_zero]
  constructor
  · intro hjac v
    constructor
    · intro hv
      let c : ℂ := inner ℂ z v
      have horth : inner ℂ z (v - c • z) = 0 := by
        simp [c, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hz]
      have hw : v - c • z = 0 := hjac _ horth (fun j => by
        change euclideanDerivativeCLM (F j) z (v - c • z) = 0
        simp only [map_sub, map_smul, hv j, hr j, smul_zero, sub_self])
      exact ⟨c, sub_eq_zero.mp hw⟩
    · rintro ⟨c, rfl⟩ j
      simp only [map_smul, hr j, smul_zero]
  · intro h v hv hder
    obtain ⟨c, rfl⟩ := (h v).mp hder
    have hc : c = 0 := by
      simpa [inner_smul_right, inner_self_eq_norm_sq_to_K, hz] using hv
    simp [hc]


end
end AdditiveDichotomyRebuild.PolynomialFrechetJacobian
