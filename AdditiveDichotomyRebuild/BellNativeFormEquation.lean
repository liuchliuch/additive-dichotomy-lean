import AdditiveDichotomyRebuild.BellFormTransport

/-!
# Extracting the actual native Bell form equation

A native tensor equation at an arbitrary unitary Bell form implies the
literal matrix form equation. The canonicalization and the transformed
native action are computed explicitly in site-major coordinates. No form
equation, coordinate dictionary, or projective regularity is assumed as a
replacement for the input native projector commutator.
-/

namespace AdditiveDichotomyRebuild.BellNativeFormEquation

open BellProjectorTangentCore BellPauliVectorization BellPauliExcitation BellFormTransport
open scoped BigOperators Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Actual site/replica regrouping for two replicas. -/
def siteSplit (n : ℕ) : (Fin n → TwoBits) ≃ (Bits n × Bits n) where
  toFun y := (fun i => (y i).1, fun i => (y i).2)
  invFun y := fun i => (y.1 i, y.2 i)
  left_inv y := by funext i; exact Prod.eta _
  right_inv y := by cases y; rfl

def regroup {n : ℕ} (R : Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ) : TensorMat TwoBits n :=
  fun y x => R (siteSplit n y) (siteSplit n x)

def vecSite {n : ℕ} (X : QubitMatrix n) : (Fin n → TwoBits) → ℂ :=
  fun y => vec X (siteSplit n y)

def siteNative {n : ℕ} (U : QubitMatrix n) : TensorMat TwoBits n := regroup (pairAction U U)

def canonicalSiteAction {n : ℕ} (U : QubitMatrix n) : TensorMat TwoBits n :=
  regroup (pairAction (conjugateEntries U) U)

def unaryTensor (B : OneSitePauliAlgebra.UnaryMatrix) (n : ℕ) : QubitMatrix n :=
  tensor (fun _ => B)

theorem regroup_mul {n : ℕ} (A B : Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ) :
    regroup (A * B) = regroup A * regroup B := by
  ext y x
  change (∑ z, A (siteSplit n y) z * B z (siteSplit n x)) =
    ∑ z, A (siteSplit n y) (siteSplit n z) * B (siteSplit n z) (siteSplit n x)
  exact ((siteSplit n).sum_comp (fun z => A (siteSplit n y) z * B z (siteSplit n x))).symm

theorem regroup_adjoint {n : ℕ} (A : Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ) :
    regroup A.conjTranspose = (regroup A).conjTranspose := by ext y x; rfl

theorem regroup_smul {n : ℕ} (c : ℂ) (A : Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ) :
    regroup (c • A) = c • regroup A := by ext y x; rfl

theorem siteNative_vecSite {n : ℕ} (U X : QubitMatrix n) :
    (siteNative U).mulVec (vecSite X) = vecSite (U * X * U.transpose) := by
  funext y
  calc
    _ = (pairAction U U).mulVec (vec X) (siteSplit n y) := by
      exact (siteSplit n).sum_comp
        (fun z => pairAction U U (siteSplit n y) z * vec X z)
    _ = _ := congrFun (pairAction_vec U U X) (siteSplit n y)

theorem tensorVector_formVector (B : OneSitePauliAlgebra.UnaryMatrix) (n : ℕ) :
    tensorVector (formVector B) n = rootTwo⁻¹ ^ n • vecSite (unaryTensor B n) := by
  funext y
  simp [tensorVector, formVector, vecSite, vec, siteSplit, unaryTensor,
    tensor, Finset.prod_mul_distrib]

theorem pair_tensorVector {α : Type*} [Fintype α] (v : α → ℂ) (n : ℕ) :
    pair (tensorVector v n) (tensorVector v n) = pair v v ^ n := by
  simp only [pair, tensorVector, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : α) => star (v a) * v a)]
  simp

/-- Applying the original rank-one commutator to its normalized vector
extracts the actual eigenvalue. No eigenline witness is supplied. -/
theorem eigenvalue_of_projector_commutes {α : Type*} [Fintype α]
    (R : Mat α) (v : α → ℂ) (hv : pair v v = 1)
    (hc : R * outer v v = outer v v * R) :
    ∃ β : ℂ, R.mulVec v = β • v := by
  refine ⟨pair v (R.mulVec v), ?_⟩
  have he := congrArg (fun A : Mat α => A.mulVec v) hc
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, outer_mulVec,
    hv, one_smul, outer_mulVec] at he
  exact he

/-- The source form equation is DERIVED from the actual site-major native
projector tensor equation for any unitary local Bell form B. -/
theorem native_form_equation_of_bell_projector {n : ℕ} (U : QubitMatrix n)
    (B : OneSitePauliAlgebra.UnaryMatrix) (hB : B.conjTranspose * B = 1)
    (hsol : siteNative U * tensorPower (formProjector B) n =
      tensorPower (formProjector B) n * siteNative U) :
    ∃ β : ℂ, U * unaryTensor B n * U.transpose = β • unaryTensor B n := by
  have hv : pair (tensorVector (formVector B) n) (tensorVector (formVector B) n) = 1 := by
    rw [pair_tensorVector, formVector_normalized B hB, one_pow]
  have hc : siteNative U * outer (tensorVector (formVector B) n) (tensorVector (formVector B) n) =
      outer (tensorVector (formVector B) n) (tensorVector (formVector B) n) * siteNative U := by
    simpa only [formProjector, tensorPower_outer] using hsol
  obtain ⟨β, he⟩ := eigenvalue_of_projector_commutes (siteNative U) _ hv hc
  rw [tensorVector_formVector, Matrix.mulVec_smul, siteNative_vecSite] at he
  have hvec : vecSite (U * unaryTensor B n * U.transpose) = β • vecSite (unaryTensor B n) := by
    apply smul_right_injective _ (pow_ne_zero n (inv_ne_zero rootTwo_ne_zero))
    simpa only [smul_comm β (rootTwo⁻¹ ^ n)] using he
  refine ⟨β, ?_⟩
  ext y x
  exact congrFun hvec ((siteSplit n).symm (y, x))

theorem unaryTensor_left_unitary (B : OneSitePauliAlgebra.UnaryMatrix)
    (hB : B.conjTranspose * B = 1) (n : ℕ) :
    (unaryTensor B n).conjTranspose * unaryTensor B n = 1 := by
  simp only [unaryTensor, tensor_conjTranspose, ← tensor_mul, hB, tensor_one]

/-- The derived character is nonzero, so its appearance cannot change a
Jacobian kernel. This does not require assuming a phase or a character table. -/
theorem native_form_character_ne_zero {n : ℕ} (U : QubitMatrix n)
    (B : OneSitePauliAlgebra.UnaryMatrix) (β : ℂ)
    (hU : U.conjTranspose * U = 1) (hB : B.conjTranspose * B = 1)
    (hform : U * unaryTensor B n * U.transpose = β • unaryTensor B n) : β ≠ 0 := by
  intro hβ
  have htrans := transpose_mul_conjugate U hU
  have hz : unaryTensor B n = 0 := by
    calc
      _ = (U.conjTranspose * U) * unaryTensor B n * (U.transpose * conjugateEntries U) := by
        rw [hU, htrans, one_mul, mul_one]
      _ = U.conjTranspose * (U * unaryTensor B n * U.transpose) * conjugateEntries U := by
        simp only [mul_assoc]
      _ = 0 := by rw [hform, hβ, zero_smul, mul_zero, zero_mul]
  have hu := unaryTensor_left_unitary B hB n
  rw [hz, mul_zero] at hu
  exact zero_ne_one hu

/-- Tensoring the local replica action agrees with the actual replica-major
matrix after the explicit site regrouping. -/
theorem tensorPower_pairAction (A B : OneSitePauliAlgebra.UnaryMatrix) (n : ℕ) :
    tensorPower (pairAction A B) n = regroup (pairAction (unaryTensor A n) (unaryTensor B n)) := by
  ext y x
  simp [tensorPower, pairAction, regroup, unaryTensor, tensor, siteSplit,
    Finset.prod_mul_distrib]

/-- Full arbitrary-form native conjugacy, with all coordinate and tensor
identifications proved above. -/
theorem conjugated_site_native_action_of_form {n : ℕ} (U : QubitMatrix n)
    (B : OneSitePauliAlgebra.UnaryMatrix) (β : ℂ)
    (hU : U.conjTranspose * U = 1) (hB : B.conjTranspose * B = 1)
    (hform : U * unaryTensor B n * U.transpose = β • unaryTensor B n) :
    (tensorPower (pairAction B 1) n).conjTranspose * siteNative U *
      tensorPower (pairAction B 1) n = β • canonicalSiteAction U := by
  have hp : tensorPower (pairAction B 1) n = regroup (pairAction (unaryTensor B n) 1) := by
    rw [tensorPower_pairAction]
    simp only [unaryTensor, tensor_one]
  rw [hp, ← regroup_adjoint]
  change regroup (pairAction (unaryTensor B n) 1).conjTranspose * regroup (pairAction U U) *
    regroup (pairAction (unaryTensor B n) 1) = β • regroup (pairAction (conjugateEntries U) U)
  rw [← regroup_mul, ← regroup_mul, pairAction_adjoint, Matrix.conjTranspose_one,
    conjugated_native_action_of_form U (unaryTensor B n) β hU
      (unaryTensor_left_unitary B hB n) hform, regroup_smul]

end

end AdditiveDichotomyRebuild.BellNativeFormEquation
