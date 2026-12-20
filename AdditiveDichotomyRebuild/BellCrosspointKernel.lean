import AdditiveDichotomyRebuild.BellNativeScalarKernel

/-!
# Native Bell crosspoints have scalar tangent kernels

The crosspoint equation implies equality of the characters and the
projector equations. In the native application the two structural
exclusions follow from projective finiteness at all widths and failure
of the product and common-frame monomial conditions.
-/

namespace AdditiveDichotomyRebuild.BellCrosspointKernel

open BellProjectorTangentCore BellPauliVectorization BellPauliExcitation BellNativeFormEquation
open BellJacobianTransport BellFormTransport BellNativeScalarKernel
open scoped BigOperators Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem outer_product (v w a b : α → ℂ) : outer v w * outer a b = pair w a • outer v b := by
  ext y x
  simp only [Matrix.mul_apply, outer, pair, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z hz
  ring

theorem unitary_commutes_adjoint (R A : Mat α)
    (hl : R.conjTranspose * R = 1) (hr : R * R.conjTranspose = 1)
    (h : R * A = A * R) : R * A.conjTranspose = A.conjTranspose * R := by
  have he := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul] at he
  calc
    _ = R * (A.conjTranspose * R.conjTranspose) * R := by
      simp only [mul_assoc, hl, mul_one]
    _ = R * (R.conjTranspose * A.conjTranspose) * R := by rw [he]
    _ = _ := by simp only [← mul_assoc, hr, one_mul]

theorem crosspoint_commutes_supports (R : Mat α) (v w : α → ℂ)
    (hl : R.conjTranspose * R = 1) (hr : R * R.conjTranspose = 1)
    (hv : pair v v = 1) (hw : pair w w = 1)
    (h : R * outer v w = outer v w * R) :
    R * outer v v = outer v v * R ∧ R * outer w w = outer w w * R := by
  have ha := unitary_commutes_adjoint R (outer v w) hl hr h
  have hm (A B : Mat α) (hA : R * A = A * R) (hB : R * B = B * R) :
      R * (A * B) = (A * B) * R := by
    rw [← mul_assoc, hA, mul_assoc, hB, ← mul_assoc]
  have ho := hm _ _ h ha
  have hi := hm _ _ ha h
  simpa only [outer_adjoint, outer_product, hv, hw, one_smul] using And.intro ho hi

/-- Both normalized support vectors have the SAME actual native eigenvalue. -/
theorem crosspoint_common_eigenvalue (R : Mat α) (v w : α → ℂ)
    (hl : R.conjTranspose * R = 1) (hr : R * R.conjTranspose = 1)
    (hv : pair v v = 1) (hw : pair w w = 1)
    (h : R * outer v w = outer v w * R) :
    ∃ β : ℂ, R.mulVec v = β • v ∧ R.mulVec w = β • w := by
  have hs := crosspoint_commutes_supports R v w hl hr hv hw h
  obtain ⟨β, hβ⟩ := eigenvalue_of_projector_commutes R v hv hs.1
  obtain ⟨γ, hγ⟩ := eigenvalue_of_projector_commutes R w hw hs.2
  have he := congrArg (fun A : Mat α => A.mulVec w) h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, outer_mulVec, hw,
    one_smul, hβ, hγ, Matrix.mulVec_smul, outer_mulVec, hw, one_smul] at he
  have hvne : v ≠ 0 := by
    intro hz
    rw [hz] at hv
    simpa [pair] using hv
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hvne
  have hc : β = γ := mul_right_cancel₀ hi (congrFun he i)
  exact ⟨β, hβ, by simpa only [hc] using hγ⟩

theorem regroup_one (n : ℕ) : regroup (1 : Mat (Bits n × Bits n)) = 1 := by
  ext y x
  simp [regroup, Matrix.one_apply]

theorem siteNative_unitary {n : ℕ} (U : QubitMatrix n)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1) :
    (siteNative U).conjTranspose * siteNative U = 1 ∧
    siteNative U * (siteNative U).conjTranspose = 1 := by
  simp only [siteNative, ← regroup_adjoint, pairAction_adjoint, ← regroup_mul,
    pairAction_mul, hl, hr, pairAction_one, regroup_one, and_self]

theorem form_equation_of_eigenvector {n : ℕ} (U : QubitMatrix n)
    (B : OneSitePauliAlgebra.UnaryMatrix) (β : ℂ)
    (h : (siteNative U).mulVec (tensorVector (formVector B) n) =
      β • tensorVector (formVector B) n) :
    U * unaryTensor B n * U.transpose = β • unaryTensor B n := by
  rw [tensorVector_formVector, Matrix.mulVec_smul, siteNative_vecSite] at h
  have hvec : vecSite (U * unaryTensor B n * U.transpose) = β • vecSite (unaryTensor B n) := by
    apply smul_right_injective _ (pow_ne_zero n (inv_ne_zero rootTwo_ne_zero))
    simpa only [smul_comm β (rootTwo⁻¹ ^ n)] using h
  ext y x
  exact congrFun hvec ((siteSplit n).symm (y, x))

/-- Native crosspoint equations themselves imply both support equations and
an equal character for their actual unitary forms. -/
theorem native_crosspoint_data {n : ℕ} (U : QubitMatrix n)
    (B C : OneSitePauliAlgebra.UnaryMatrix)
    (hUl : U.conjTranspose * U = 1) (hUr : U * U.conjTranspose = 1)
    (hBl : B.conjTranspose * B = 1) (hCl : C.conjTranspose * C = 1)
    (hsol : siteNative U * tensorPower (formCrosspoint B C) n =
      tensorPower (formCrosspoint B C) n * siteNative U) :
    (siteNative U * tensorPower (formProjector B) n = tensorPower (formProjector B) n * siteNative U) ∧
    (siteNative U * tensorPower (formProjector C) n = tensorPower (formProjector C) n * siteNative U) ∧
    ∃ β : ℂ, U * unaryTensor B n * U.transpose = β • unaryTensor B n ∧
      U * unaryTensor C n * U.transpose = β • unaryTensor C n := by
  have hU := siteNative_unitary U hUl hUr
  have hv : pair (tensorVector (formVector B) n) (tensorVector (formVector B) n) = 1 := by
    rw [pair_tensorVector, formVector_normalized B hBl, one_pow]
  have hw : pair (tensorVector (formVector C) n) (tensorVector (formVector C) n) = 1 := by
    rw [pair_tensorVector, formVector_normalized C hCl, one_pow]
  rw [formCrosspoint, tensorPower_outer] at hsol
  have hs := crosspoint_commutes_supports _ _ _ hU.1 hU.2 hv hw hsol
  obtain ⟨β, hB, hC⟩ := crosspoint_common_eigenvalue _ _ _ hU.1 hU.2 hv hw hsol
  refine ⟨?_, ?_, β, form_equation_of_eigenvector U B β hB,
    form_equation_of_eigenvector U C β hC⟩
  · simpa only [formProjector, tensorPower_outer] using hs.1
  · simpa only [formProjector, tensorPower_outer] using hs.2

/-- Source-facing finite-matrix endpoint: no equal-character, block-invariance,
Pauli dictionary, image-equality, or injective-Jacobian premise occurs. -/
theorem crosspoint_scalar_kernel {J : Type*} (arity : J → ℕ)
    (U : (g : J) → QubitMatrix (arity g))
    (hl : ∀ g, (U g).conjTranspose * U g = 1) (hr : ∀ g, U g * (U g).conjTranspose = 1)
    (hcon : ConservationExcluded arity U) (hrig : SiteSpaceExcluded arity U)
    (B C : OneSitePauliAlgebra.UnaryMatrix)
    (hBl : B.conjTranspose * B = 1) (hBr : B * B.conjTranspose = 1)
    (hCl : C.conjTranspose * C = 1) (hCr : C * C.conjTranspose = 1)
    (hsol : ∀ g, siteNative (U g) * tensorPower (formCrosspoint B C) (arity g) =
      tensorPower (formCrosspoint B C) (arity g) * siteNative (U g)) :
    ScalarKernel arity (fun g => siteNative (U g)) (formCrosspoint B C) := by
  have hd (g : J) := native_crosspoint_data (U g) B C (hl g) (hr g) hBl hCl (hsol g)
  exact equal_character_crosspoint_scalar_kernel arity U hl hr hcon hrig B C hBl hBr hCl hCr
    (fun g => (hd g).2.1) (fun g => (hd g).2.2)

end

end AdditiveDichotomyRebuild.BellCrosspointKernel
