import AdditiveDichotomyRebuild.BellTensorPauliTransport
import AdditiveDichotomyRebuild.BellConjugateExclusions

/-!
# Scalar kernels at native Bell points

The proof derives the Pauli, conjugation, tensor and Jacobian identities.
The two structural exclusions are explicit hypotheses in the deduction
of Bell regularity.
-/

namespace AdditiveDichotomyRebuild.BellNativeScalarKernel

open BellProjectorTangentCore BellPauliVectorization BellPauliExcitation BellPhysicalPauliSpaces
open BellExcitationImage BellCanonicalKernel BellNativeFormEquation BellJacobianTransport
open BellTensorPauliTransport BellConjugateExclusions BellFormTransport
open scoped BigOperators Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {J : Type*}

def ConservationExcluded (arity : J → ℕ) (U : (g : J) → QubitMatrix (arity g)) : Prop :=
  ∀ Z : OneSitePauliAlgebra.UnaryMatrix, Matrix.trace Z = 0 →
    (∀ g, U g * physicalCollective Z (arity g) = physicalCollective Z (arity g) * U g) → Z = 0

def SiteSpaceExcluded (arity : J → ℕ) (U : (g : J) → QubitMatrix (arity g)) : Prop :=
  ∀ L : Submodule ℝ OneSitePauliAlgebra.UnaryMatrix, L ≠ ⊥ →
    (∀ P ∈ L, P.conjTranspose = P) → (∀ P ∈ L, Matrix.trace P = 0) →
    (∀ g, (physicalSiteSpace L (arity g)).map (physicalConjugation (U g)) =
      physicalSiteSpace L (arity g)) → False

theorem canonical_physical_scalar_kernel (arity : J → ℕ)
    (U : (g : J) → QubitMatrix (arity g))
    (hl : ∀ g, (U g).conjTranspose * U g = 1) (hr : ∀ g, U g * (U g).conjTranspose = 1)
    (hcon : ConservationExcluded arity U) (hrig : SiteSpaceExcluded arity U) :
    ScalarKernel arity (fun g => canonicalSiteAction (U g)) bellProjector := by
  intro H hH
  have hk := canonical_scalar_kernel arity (fun g => conjugateEntries (U g))
    (fun g => (conjugateEntries_unitary (U g) (hl g) (hr g)).1)
    (fun g => (conjugateEntries_unitary (U g) (hl g) (hr g)).2)
    (conservation_exclusion_conjugate arity U hcon)
    (rigidity_exclusion_conjugate arity U hrig)
    (pauliChange.conjTranspose * pull fourPair H * pauliChange)
    (fun g => pauli_derivative_commutes (U g) H (sub_eq_zero.mp (hH g)))
  obtain ⟨c, hc⟩ := hk
  refine ⟨c, pull_injective fourPair ?_⟩
  rw [pull_smul]
  have he := congrArg (fun X : Mat (Fin 4) => pauliChange * X * pauliChange.conjTranspose) hc
  have hbell := congrArg (fun X : Mat (Fin 4) => pauliChange * X * pauliChange.conjTranspose) pauliChange_bell
  have hcancel (X : Mat (Fin 4)) :
      pauliChange * (pauliChange.conjTranspose * X * pauliChange) * pauliChange.conjTranspose = X := by
    simp only [← mul_assoc, pauliChange_right_inverse, one_mul]
    rw [mul_assoc, pauliChange_right_inverse, mul_one]
  rw [hcancel] at he hbell
  simpa only [mul_smul_comm, smul_mul_assoc, ← hbell] using he

theorem firstReplica_unitary (B : OneSitePauliAlgebra.UnaryMatrix)
    (hl : B.conjTranspose * B = 1) (hr : B * B.conjTranspose = 1) :
    (pairAction B 1).conjTranspose * pairAction B 1 = 1 ∧
    pairAction B 1 * (pairAction B 1).conjTranspose = 1 := by
  simp only [pairAction_adjoint, Matrix.conjTranspose_one, pairAction_mul, hl, hr,
    one_mul, pairAction_one, and_self]

theorem canonicalize_formProjector (B : OneSitePauliAlgebra.UnaryMatrix)
    (hl : B.conjTranspose * B = 1) :
    (pairAction B 1).conjTranspose * formProjector B * pairAction B 1 = bellProjector := by
  rw [formProjector, mul_outer, outer_mul_right]
  simp only [pairAction_adjoint, Matrix.conjTranspose_one, canonicalize_formVector B hl]
  rfl

/-- Scalar kernel at every actual unitary Bell form, not just the identity form. -/
theorem form_projector_scalar_kernel (arity : J → ℕ)
    (U : (g : J) → QubitMatrix (arity g))
    (hl : ∀ g, (U g).conjTranspose * U g = 1) (hr : ∀ g, U g * (U g).conjTranspose = 1)
    (hcon : ConservationExcluded arity U) (hrig : SiteSpaceExcluded arity U)
    (B : OneSitePauliAlgebra.UnaryMatrix) (hBl : B.conjTranspose * B = 1)
    (hBr : B * B.conjTranspose = 1)
    (hsol : ∀ g, siteNative (U g) * tensorPower (formProjector B) (arity g) =
      tensorPower (formProjector B) (arity g) * siteNative (U g)) :
    ScalarKernel arity (fun g => siteNative (U g)) (formProjector B) := by
  intro H hH
  let C := pairAction B 1
  have hC := firstReplica_unitary B hBl hBr
  have hlin : ∀ g, linearResidual (arity g) (canonicalSiteAction (U g)) bellProjector
      (C.conjTranspose * H * C) = 0 := by
    intro g
    obtain ⟨β, hβ⟩ := native_form_equation_of_bell_projector (U g) B hBl (hsol g)
    have he := linearResidual_conjugate (arity g) (siteNative (U g)) C (formProjector B) H hC.2
    rw [hH g, mul_zero, zero_mul] at he
    dsimp [C] at he
    rw [conjugated_site_native_action_of_form (U g) B β (hl g) hBl hβ,
      canonicalize_formProjector B hBl] at he
    exact (linearResidual_smul_action_eq_zero_iff _ _ β
      (native_form_character_ne_zero (U g) B β (hl g) hBl hβ) _ _).mp he
  obtain ⟨c, hc⟩ := canonical_physical_scalar_kernel arity U hl hr hcon hrig _ hlin
  refine ⟨c, ?_⟩
  have he := congrArg (fun X : Mat TwoBits => C * X * C.conjTranspose) hc
  have hp := congrArg (fun X : Mat TwoBits => C * X * C.conjTranspose)
    (canonicalize_formProjector B hBl)
  have hcancel (X : Mat TwoBits) : C * (C.conjTranspose * X * C) * C.conjTranspose = X := by
    simp only [← mul_assoc, hC.2, one_mul]
    rw [mul_assoc, hC.2, mul_one, one_mul]
  change C * (C.conjTranspose * formProjector B * C) * C.conjTranspose = _ at hp
  rw [hcancel] at he hp
  simpa only [mul_smul_comm, smul_mul_assoc, ← hp] using he

theorem unaryTensor_right_unitary (B : OneSitePauliAlgebra.UnaryMatrix)
    (hB : B * B.conjTranspose = 1) (n : ℕ) :
    unaryTensor B n * (unaryTensor B n).conjTranspose = 1 := by
  simp only [unaryTensor, tensor_conjTranspose, ← tensor_mul, hB, tensor_one]

/-- The actual form-ratio tensor is an exact native symmetry for equal characters. -/
theorem native_ratio_commutes {n : ℕ} (U : QubitMatrix n)
    (B C : OneSitePauliAlgebra.UnaryMatrix) (β : ℂ)
    (hUl : U.conjTranspose * U = 1)
    (hBl : B.conjTranspose * B = 1) (hBr : B * B.conjTranspose = 1)
    (hCl : C.conjTranspose * C = 1) (hCr : C * C.conjTranspose = 1)
    (hB : U * unaryTensor B n * U.transpose = β • unaryTensor B n)
    (hC : U * unaryTensor C n * U.transpose = β • unaryTensor C n) :
    siteNative U * tensorPower (pairAction (B * C.conjTranspose) 1) n =
      tensorPower (pairAction (B * C.conjTranspose) 1) n * siteNative U := by
  have hc := form_ratio_commutes_of_same_character U (unaryTensor B n) (unaryTensor C n) β
    hUl (unaryTensor_left_unitary B hBl n) (unaryTensor_right_unitary B hBr n)
    (unaryTensor_left_unitary C hCl n) (unaryTensor_right_unitary C hCr n) hB hC
  have hd := congrArg regroup (ratio_doubled_commutes U _ hc)
  rw [regroup_mul, regroup_mul] at hd
  have ht : tensorPower (pairAction (B * C.conjTranspose) 1) n =
      regroup (pairAction (unaryTensor B n * (unaryTensor C n).conjTranspose) 1) := by
    rw [tensorPower_pairAction]
    simp only [unaryTensor, tensor_one, tensor_conjTranspose, ← tensor_mul]
  simpa only [siteNative, ht] using hd

/-- Same-character crosspoint kernel, obtained by genuine native translation. -/
theorem equal_character_crosspoint_scalar_kernel (arity : J → ℕ)
    (U : (g : J) → QubitMatrix (arity g))
    (hl : ∀ g, (U g).conjTranspose * U g = 1) (hr : ∀ g, U g * (U g).conjTranspose = 1)
    (hcon : ConservationExcluded arity U) (hrig : SiteSpaceExcluded arity U)
    (B C : OneSitePauliAlgebra.UnaryMatrix)
    (hBl : B.conjTranspose * B = 1) (hBr : B * B.conjTranspose = 1)
    (hCl : C.conjTranspose * C = 1) (hCr : C * C.conjTranspose = 1)
    (hsol : ∀ g, siteNative (U g) * tensorPower (formProjector C) (arity g) =
      tensorPower (formProjector C) (arity g) * siteNative (U g))
    (hform : ∀ g, ∃ β : ℂ,
      U g * unaryTensor B (arity g) * (U g).transpose = β • unaryTensor B (arity g) ∧
      U g * unaryTensor C (arity g) * (U g).transpose = β • unaryTensor C (arity g)) :
    ScalarKernel arity (fun g => siteNative (U g)) (formCrosspoint B C) := by
  rw [bell_crosspoint_eq_left_translate B C hCl]
  apply (scalar_kernel_left_translate_iff arity (fun g => siteNative (U g))
    (pairAction (B * C.conjTranspose) 1) (pairAction (C * B.conjTranspose) 1)
    (formProjector C) ?_ ?_ ?_).mpr
  · exact form_projector_scalar_kernel arity U hl hr hcon hrig C hCl hCr hsol
  · rw [pairAction_mul, one_mul, mul_assoc, ← mul_assoc B.conjTranspose,
      hBl, one_mul, hCr, pairAction_one]
  · rw [pairAction_mul, one_mul, mul_assoc, ← mul_assoc C.conjTranspose,
      hCl, one_mul, hBr, pairAction_one]
  · intro g
    obtain ⟨β, hB, hC⟩ := hform g
    exact native_ratio_commutes (U g) B C β (hl g) hBl hBr hCl hCr hB hC

end

end AdditiveDichotomyRebuild.BellNativeScalarKernel
