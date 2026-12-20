import AdditiveDichotomyRebuild.BellScalarRayTransport
import AdditiveDichotomyRebuild.QubitLegFlattenings

/-! The source's unnormalized Bell crosspoints and computational word coordinates. -/
namespace AdditiveDichotomyRebuild.BellPairCoordinateKernel

open BellProjectorTangentCore BellPauliVectorization BellPauliExcitation BellNativeFormEquation
open BellJacobianTransport BellFormTransport BellNativeScalarKernel BellCrosspointKernel
open BellTensorPauliTransport BellScalarRayTransport
open scoped BigOperators Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Scalar kernels transport through a literal finite reindexing. -/
theorem scalar_kernel_pull {J : Type*} (e : α ≃ β) (arity : J → ℕ)
    (R : (g : J) → TensorMat β (arity g)) (A : Mat β) (hA : ScalarKernel arity R A) :
    ScalarKernel arity (fun g => pull (tensorEquiv e (arity g)) (R g)) (pull e A) := by
  intro H hH
  let H' := pull e.symm H
  have hi : pull e H' = H := by ext y x; simp [H', pull]
  have hk : ∀ g, linearResidual (arity g) (R g) A H' = 0 := by
    intro g
    apply pull_injective (tensorEquiv e (arity g))
    change pull (tensorEquiv e (arity g))
      (R g * tangent A (arity g) H' - tangent A (arity g) H' * R g) = 0
    have hp : pull (tensorEquiv e (arity g))
        (R g * tangent A (arity g) H' - tangent A (arity g) H' * R g) =
      linearResidual (arity g) (pull (tensorEquiv e (arity g)) (R g)) (pull e A) H := by
      change pull (tensorEquiv e (arity g)) (R g * tangent A (arity g) H') -
        pull (tensorEquiv e (arity g)) (tangent A (arity g) H' * R g) = _
      rw [pull_mul, pull_mul, pull_tangent, hi]
      rfl
    rw [hp]
    exact hH g
  obtain ⟨c, hc⟩ := hA H' hk
  refine ⟨c, ?_⟩
  simpa only [hi, pull_smul] using congrArg (pull e) hc

theorem bellCross_eq_twice (B C : OneSitePauliAlgebra.UnaryMatrix) :
    QubitLegFlattenings.bellCross B C = (2 : ℂ) • formCrosspoint B C := by
  have hn : (2 : ℂ) * (rootTwo⁻¹ * rootTwo⁻¹) = 1 := by
    rw [← mul_inv, ← pow_two, rootTwo_sq]
    norm_num
  ext y x
  simp only [QubitLegFlattenings.bellCross, formCrosspoint, outer, formVector,
    Pi.smul_apply, smul_eq_mul, vec, star_mul, star_inv₀, star_rootTwo, Matrix.smul_apply]
  calc
    B y.1 y.2 * star (C x.1 x.2) = 1 * (B y.1 y.2 * star (C x.1 x.2)) := by ring
    _ = _ := by rw [← hn]; ring

theorem formCrosspoint_ne_zero (B C : OneSitePauliAlgebra.UnaryMatrix)
    (hB : B.conjTranspose * B = 1) (hC : C.conjTranspose * C = 1) : formCrosspoint B C ≠ 0 := by
  intro h
  have he := congrArg (fun A : Mat TwoBits => A.mulVec (formVector C)) h
  rw [formCrosspoint, outer_mulVec, formVector_normalized C hC, one_smul,
    Matrix.zero_mulVec] at he
  have hv := formVector_normalized B hB
  rw [he] at hv
  simpa [pair] using hv

theorem bellCross_ne_zero (B C : OneSitePauliAlgebra.UnaryMatrix)
    (hB : B.conjTranspose * B = 1) (hC : C.conjTranspose * C = 1) :
    QubitLegFlattenings.bellCross B C ≠ 0 := by
  rw [bellCross_eq_twice]
  exact smul_ne_zero (by norm_num) (formCrosspoint_ne_zero B C hB hC)

/-- Actual unnormalized source crosspoint, with no form equation premise. -/
theorem unnormalized_crosspoint_scalar_kernel {J : Type*} (arity : J → ℕ)
    (U : (g : J) → QubitMatrix (arity g))
    (hl : ∀ g, (U g).conjTranspose * U g = 1) (hr : ∀ g, U g * (U g).conjTranspose = 1)
    (hcon : ConservationExcluded arity U) (hrig : SiteSpaceExcluded arity U)
    (B C : OneSitePauliAlgebra.UnaryMatrix)
    (hBl : B.conjTranspose * B = 1) (hBr : B * B.conjTranspose = 1)
    (hCl : C.conjTranspose * C = 1) (hCr : C * C.conjTranspose = 1)
    (hsol : ∀ g, siteNative (U g) * tensorPower (QubitLegFlattenings.bellCross B C) (arity g) =
      tensorPower (QubitLegFlattenings.bellCross B C) (arity g) * siteNative (U g)) :
    ScalarKernel arity (fun g => siteNative (U g)) (QubitLegFlattenings.bellCross B C) := by
  rw [bellCross_eq_twice] at hsol ⊢
  apply scalar_kernel_smul arity _ _ ?_ 2 (by norm_num)
  apply crosspoint_scalar_kernel arity U hl hr hcon hrig B C hBl hBr hCl hCr
  intro g
  exact commutes_tensorPower_of_smul 2 (by norm_num) _ _ _ (hsol g)

end
end AdditiveDichotomyRebuild.BellPairCoordinateKernel
