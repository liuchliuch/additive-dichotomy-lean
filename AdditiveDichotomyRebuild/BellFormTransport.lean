import AdditiveDichotomyRebuild.BellPauliExcitation

/-!
# Actual Bell form and equal-character crosspoint transport

The character equations below are literal matrix equations. This module
proves their coordinate consequences; it does not assume arbitrary Bell
solutions have already been classified or have injective Jacobians.
-/

namespace AdditiveDichotomyRebuild.BellFormTransport

open BellPauliVectorization BellPauliExcitation
open scoped BigOperators Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pairAction_mul (A B C D : Matrix ι ι ℂ) :
    pairAction A B * pairAction C D = pairAction (A * C) (B * D) := by
  ext y x
  simp only [pairAction, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

@[simp] theorem pairAction_one : pairAction (1 : Matrix ι ι ℂ) 1 = 1 := by
  ext y x
  by_cases h1 : y.1 = x.1 <;> by_cases h2 : y.2 = x.2 <;>
    simp [pairAction, Matrix.one_apply, Prod.ext_iff, h1, h2]

theorem pairAction_adjoint (A B : Matrix ι ι ℂ) :
    (pairAction A B).conjTranspose = pairAction A.conjTranspose B.conjTranspose := by
  ext y x
  simp [pairAction, Matrix.conjTranspose_apply]

theorem pairAction_smul_left (z : ℂ) (A B : Matrix ι ι ℂ) :
    pairAction (z • A) B = z • pairAction A B := by
  ext y x
  simp [pairAction, Matrix.smul_apply, mul_assoc]

theorem transpose_mul_conjugate (U : Matrix ι ι ℂ) (hl : U.conjTranspose * U = 1) :
    U.transpose * conjugateEntries U = 1 := by
  have hct : U.conjTranspose.transpose = conjugateEntries U := by ext y x; rfl
  have he := congrArg Matrix.transpose hl
  simpa only [Matrix.transpose_mul, Matrix.transpose_one, hct] using he

/-- The form equation forces precisely the claimed conjugate-adjoint action
on the first replica. No representation equivalence is supplied as input. -/
theorem first_replica_action_of_form (U V : Matrix ι ι ℂ) (β : ℂ)
    (hU : U.conjTranspose * U = 1) (hV : V.conjTranspose * V = 1)
    (hform : U * V * U.transpose = β • V) :
    V.conjTranspose * U * V = β • conjugateEntries U := by
  have htrans := transpose_mul_conjugate U hU
  calc
    V.conjTranspose * U * V =
        V.conjTranspose * (U * V * U.transpose) * conjugateEntries U := by
      simp only [Matrix.mul_assoc, htrans, Matrix.mul_one]
    _ = V.conjTranspose * (β • V) * conjugateEntries U := by rw [hform]
    _ = β • conjugateEntries U := by
      rw [mul_smul_comm, smul_mul_assoc, hV, one_mul]

/-- Exact doubled-action conjugacy, including the native character scalar. -/
theorem conjugated_native_action_of_form (U V : Matrix ι ι ℂ) (β : ℂ)
    (hU : U.conjTranspose * U = 1) (hV : V.conjTranspose * V = 1)
    (hform : U * V * U.transpose = β • V) :
    pairAction V.conjTranspose 1 * pairAction U U * pairAction V 1 =
      β • pairAction (conjugateEntries U) U := by
  rw [pairAction_mul, pairAction_mul, one_mul, mul_one,
    first_replica_action_of_form U V β hU hV hform, pairAction_smul_left]

/-- Same actual native character gives the exact unary ratio symmetry. -/
theorem form_ratio_commutes_of_same_character (U V W : Matrix ι ι ℂ) (β : ℂ)
    (hU : U.conjTranspose * U = 1)
    (hVl : V.conjTranspose * V = 1) (hVr : V * V.conjTranspose = 1)
    (hWl : W.conjTranspose * W = 1) (hWr : W * W.conjTranspose = 1)
    (hV : U * V * U.transpose = β • V)
    (hW : U * W * U.transpose = β • W) :
    U * (V * W.conjTranspose) = (V * W.conjTranspose) * U := by
  have hv := first_replica_action_of_form U V β hU hVl hV
  have hw := first_replica_action_of_form U W β hU hWl hW
  have hv' : U * V = V * (β • conjugateEntries U) := by
    have he := congrArg (fun X : Matrix ι ι ℂ => V * X) hv
    simpa only [← mul_assoc, hVr, one_mul] using he
  have hw' : W.conjTranspose * U = (β • conjugateEntries U) * W.conjTranspose := by
    have he := congrArg (fun X : Matrix ι ι ℂ => X * W.conjTranspose) hw
    simpa only [mul_assoc, hWr, mul_one] using he
  calc
    _ = (U * V) * W.conjTranspose := by rw [mul_assoc]
    _ = (V * (β • conjugateEntries U)) * W.conjTranspose := by rw [hv']
    _ = V * (W.conjTranspose * U) := by rw [mul_assoc, ← hw']
    _ = _ := by rw [mul_assoc]

/-- The ratio symmetry lifts to an exact symmetry of the doubled action. -/
theorem ratio_doubled_commutes (U A : Matrix ι ι ℂ) (hA : U * A = A * U) :
    pairAction U U * pairAction A 1 = pairAction A 1 * pairAction U U := by
  rw [pairAction_mul, pairAction_mul, mul_one, one_mul, hA]

/-! ## Local normalized form vectors and literal crosspoints -/

def formVector (B : OneSitePauliAlgebra.UnaryMatrix) : BellProjectorTangentCore.TwoBits → ℂ :=
  rootTwo⁻¹ • vec B

def formProjector (B : OneSitePauliAlgebra.UnaryMatrix) :
    BellProjectorTangentCore.Mat BellProjectorTangentCore.TwoBits :=
  BellProjectorTangentCore.outer (formVector B) (formVector B)

def formCrosspoint (B C : OneSitePauliAlgebra.UnaryMatrix) :
    BellProjectorTangentCore.Mat BellProjectorTangentCore.TwoBits :=
  BellProjectorTangentCore.outer (formVector B) (formVector C)

theorem first_replica_formVector (A B : OneSitePauliAlgebra.UnaryMatrix) :
    (pairAction A 1).mulVec (formVector B) = formVector (A * B) := by
  rw [formVector, Matrix.mulVec_smul, pairAction_vec, Matrix.transpose_one, mul_one]
  rfl

/-- Exactly normalized, so the source's optional scalar is unnecessary. -/
theorem bell_crosspoint_eq_left_translate (B C : OneSitePauliAlgebra.UnaryMatrix)
    (hC : C.conjTranspose * C = 1) :
    formCrosspoint B C = pairAction (B * C.conjTranspose) 1 * formProjector C := by
  rw [formProjector, BellProjectorTangentCore.mul_outer, first_replica_formVector,
    mul_assoc, hC, mul_one]
  rfl

theorem vec_pair_eq_trace (A B : Matrix ι ι ℂ) :
    BellProjectorTangentCore.pair (vec A) (vec B) = Matrix.trace (A.conjTranspose * B) := by
  simp only [BellProjectorTangentCore.pair, vec, Fintype.sum_prod_type, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

theorem formVector_normalized (B : OneSitePauliAlgebra.UnaryMatrix)
    (hB : B.conjTranspose * B = 1) :
    BellProjectorTangentCore.pair (formVector B) (formVector B) = 1 := by
  have hp : BellProjectorTangentCore.pair (formVector B) (formVector B) =
      (rootTwo⁻¹ * rootTwo⁻¹) * BellProjectorTangentCore.pair (vec B) (vec B) := by
    simp only [BellProjectorTangentCore.pair, formVector, Pi.smul_apply,
      smul_eq_mul, star_mul, star_inv₀, star_rootTwo, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [hp, vec_pair_eq_trace, hB]
  simp only [Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
  field_simp [rootTwo_ne_zero]
  linear_combination -rootTwo_sq

theorem formProjector_rank_one (B : OneSitePauliAlgebra.UnaryMatrix)
    (hB : B.conjTranspose * B = 1) : Matrix.rank (formProjector B) = 1 :=
  BellProjectorTangentCore.normalized_outer_rank (formVector_normalized B hB)

/-- Canonicalization of the actual local vector, not just its projective ray. -/
theorem canonicalize_formVector (B : OneSitePauliAlgebra.UnaryMatrix)
    (hB : B.conjTranspose * B = 1) :
    (pairAction B.conjTranspose 1).mulVec (formVector B) =
      BellProjectorTangentCore.bellVector := by
  rw [first_replica_formVector, hB]
  funext x
  have he := congrFun normalized_identity_is_bell x
  simpa [formVector, vec, unaryBasis, unaryPauli, Matrix.smul_apply,
    Pi.smul_apply, smul_eq_mul] using he

end

end AdditiveDichotomyRebuild.BellFormTransport
