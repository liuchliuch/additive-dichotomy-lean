import AdditiveDichotomyRebuild.BellCanonicalKernel
import AdditiveDichotomyRebuild.BellJacobianTransport

/-!
# The full tensor Pauli coordinate change

The local basis is the actual normalized Hermitian Pauli basis. Its tensor
power intertwines the literal doubled native action and the real adjoint
matrix. Both the Bell point and its true derivative are transported here.
-/

namespace AdditiveDichotomyRebuild.BellTensorPauliTransport

open BellProjectorTangentCore BellPauliVectorization BellPauliExcitation
open BellExcitationImage BellCanonicalKernel BellNativeFormEquation BellJacobianTransport
open scoped BigOperators Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

def pull (e : α ≃ β) (A : Mat β) : Mat α := fun y x => A (e y) (e x)

theorem pull_mul (e : α ≃ β) (A B : Mat β) : pull e (A * B) = pull e A * pull e B := by
  ext y x
  exact (e.sum_comp (fun z => A (e y) z * B z (e x))).symm

theorem pull_adjoint (e : α ≃ β) (A : Mat β) : pull e A.conjTranspose = (pull e A).conjTranspose := rfl

theorem pull_smul (e : α ≃ β) (c : ℂ) (A : Mat β) : pull e (c • A) = c • pull e A := rfl

theorem pull_one [DecidableEq α] [DecidableEq β] (e : α ≃ β) : pull e (1 : Mat β) = 1 := by
  ext y x
  simp [pull, Matrix.one_apply]

theorem pull_injective (e : α ≃ β) : Function.Injective (pull e) := by
  intro A B h
  ext y x
  simpa only [pull, Equiv.apply_symm_apply] using congrFun (congrFun h (e.symm y)) (e.symm x)

def tensorEquiv (e : α ≃ β) (n : ℕ) : (Fin n → α) ≃ (Fin n → β) :=
  Equiv.piCongrRight fun _ => e

theorem pull_tensorPower (e : α ≃ β) (A : Mat β) (n : ℕ) :
    pull (tensorEquiv e n) (tensorPower A n) = tensorPower (pull e A) n := rfl

theorem pull_tangent (e : α ≃ β) (A H : Mat β) (n : ℕ) :
    pull (tensorEquiv e n) (tangent A n H) = tangent (pull e A) n (pull e H) := by
  ext y x
  simp only [pull, tangent_apply, tensorEquiv, Equiv.piCongrRight_apply]
  rfl

/-- This is only an indexing equivalence, not a supplied Pauli dictionary. -/
def fourPair : Fin 4 ≃ TwoBits := Fintype.equivOfCardEq (by simp [TwoBits])

def pauliChange : Mat (Fin 4) := fun y a => pauliColumns (fourPair y) a

theorem pauliChange_left_inverse : pauliChange.conjTranspose * pauliChange = 1 := by
  ext a b
  calc
    _ = (pauliColumns.conjTranspose * pauliColumns) a b := by
      exact fourPair.sum_comp (fun y => star (pauliColumns y a) * pauliColumns y b)
    _ = _ := congrFun (congrFun pauliColumns_left_inverse a) b

theorem pauliChange_right_inverse : pauliChange * pauliChange.conjTranspose = 1 := by
  ext y x
  have he := congrFun (congrFun pauliColumns_right_inverse (fourPair y)) (fourPair x)
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Equiv.apply_eq_iff_eq, pauliChange] using he

theorem pauliChange_bell :
    pauliChange.conjTranspose * pull fourPair bellProjector * pauliChange = projector := by
  have he : pull fourPair bellProjector = pauliChange * projector * pauliChange.conjTranspose := by
    rw [BellCanonicalKernel.projector_eq_localVacuum]
    ext y x
    exact (congrFun (congrFun pauliColumns_bell_projector (fourPair y)) (fourPair x)).symm
  rw [he]
  simp only [← mul_assoc, pauliChange_left_inverse, one_mul]
  rw [mul_assoc, pauliChange_left_inverse, mul_one]

def tensorColumns (n : ℕ) : Matrix (Fin n → TwoBits) (Label n) ℂ :=
  fun y p => vecSite (basisMatrix p) y

theorem tensorColumns_entry (n : ℕ) (y : Fin n → TwoBits) (p : Label n) :
    tensorColumns n y p = ∏ i, pauliColumns (y i) (p i) := rfl

theorem tensorColumns_mulVec (n : ℕ) (v : Label n → ℂ) :
    (tensorColumns n).mulVec v = vecSite (encode v) := by
  funext y
  simp [tensorColumns, Matrix.mulVec, dotProduct, vecSite, vec, encode,
    Matrix.sum_apply, Matrix.smul_apply, mul_comm]

theorem canonicalSiteAction_vecSite {n : ℕ} (U X : QubitMatrix n) :
    (canonicalSiteAction U).mulVec (vecSite X) = vecSite (conjugation (conjugateEntries U) X) := by
  funext y
  calc
    _ = (pairAction (conjugateEntries U) U).mulVec (vec X) (siteSplit n y) := by
      exact (siteSplit n).sum_comp (fun z =>
        pairAction (conjugateEntries U) U (siteSplit n y) z * vec X z)
    _ = _ := congrFun (conjugate_native_vectorization U X) (siteSplit n y)

/-- Actual whole-tensor intertwining, derived from the vectorization identity. -/
theorem canonicalSiteAction_tensorColumns {n : ℕ} (U : QubitMatrix n) :
    canonicalSiteAction U * tensorColumns n = tensorColumns n * adjointCoordinates (conjugateEntries U) := by
  ext y p
  calc
    _ = (canonicalSiteAction U).mulVec (vecSite (basisMatrix p)) y := rfl
    _ = vecSite (conjugation (conjugateEntries U) (basisMatrix p)) y :=
      congrFun (canonicalSiteAction_vecSite U (basisMatrix p)) y
    _ = (tensorColumns n).mulVec (coefficient (conjugation (conjugateEntries U) (basisMatrix p))) y := by
      rw [tensorColumns_mulVec, encode_coefficient]
    _ = _ := rfl

theorem tensorPower_pauliChange (n : ℕ) (y : Label n) (p : Label n) :
    tensorPower pauliChange n y p = tensorColumns n (tensorEquiv fourPair n y) p := rfl

/-- The transformed action is literally the real Hermitian-Pauli adjoint matrix. -/
theorem pauli_native_conjugation {n : ℕ} (U : QubitMatrix n) :
    (tensorPower pauliChange n).conjTranspose *
      pull (tensorEquiv fourPair n) (canonicalSiteAction U) * tensorPower pauliChange n =
        adjointCoordinates (conjugateEntries U) := by
  have he : pull (tensorEquiv fourPair n) (canonicalSiteAction U) * tensorPower pauliChange n =
      tensorPower pauliChange n * adjointCoordinates (conjugateEntries U) := by
    ext y p
    calc
      _ = (canonicalSiteAction U * tensorColumns n) (tensorEquiv fourPair n y) p := by
        exact (tensorEquiv fourPair n).sum_comp (fun z =>
          canonicalSiteAction U (tensorEquiv fourPair n y) z * tensorColumns n z p)
      _ = _ := congrFun (congrFun (canonicalSiteAction_tensorColumns U) (tensorEquiv fourPair n y)) p
  rw [mul_assoc, he, ← mul_assoc, ← tensorPower_adjoint, ← tensorPower_mul,
    pauliChange_left_inverse, tensorPower_one, one_mul]

/-- From the physical canonical Bell derivative to the actual Pauli derivative.
There is no supplied dictionary or commutator-block hypothesis. -/
theorem pauli_derivative_commutes {n : ℕ} (U : QubitMatrix n) (H : Mat TwoBits)
    (hlin : canonicalSiteAction U * tangent bellProjector n H =
      tangent bellProjector n H * canonicalSiteAction U) :
    adjointCoordinates (conjugateEntries U) * tangent projector n
        (pauliChange.conjTranspose * pull fourPair H * pauliChange) =
      tangent projector n (pauliChange.conjTranspose * pull fourPair H * pauliChange) *
        adjointCoordinates (conjugateEntries U) := by
  have hp : linearResidual n (pull (tensorEquiv fourPair n) (canonicalSiteAction U))
      (pull fourPair bellProjector) (pull fourPair H) = 0 := by
    unfold linearResidual
    rw [← pull_tangent, ← pull_mul, ← pull_mul, hlin, sub_self]
  have he := linearResidual_conjugate n
    (pull (tensorEquiv fourPair n) (canonicalSiteAction U)) pauliChange
    (pull fourPair bellProjector) (pull fourPair H) pauliChange_right_inverse
  rw [pauli_native_conjugation, pauliChange_bell, hp, mul_zero, zero_mul] at he
  exact sub_eq_zero.mp he

end

end AdditiveDichotomyRebuild.BellTensorPauliTransport
