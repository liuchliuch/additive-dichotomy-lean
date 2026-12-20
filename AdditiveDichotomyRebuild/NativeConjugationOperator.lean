import AdditiveDichotomyRebuild.EncodedDualRailControls
import AdditiveDichotomyRebuild.CleanEndpointBlocks

/-!
# Literal native unitary conjugation on physical operators

The inverse in these identities is the adjoint of the actual native gate
matrix. No synthesis or approximation hypothesis is used in the identities.
-/
namespace AdditiveDichotomyRebuild.NativeConjugationOperator

open GateSemantics WeakCompressionBounds EncodedNativeLieControls

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

variable {G : GateLibrary} {n : ℕ}

/-- The actual native application on its physical Hilbert space. -/
def operator (a : GateApplication G n) : Operator (Bits n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) a.matrix

/-- The literal adjoint matrix, with its scalar phase retained. -/
def adjointOperator (a : GateApplication G n) : Operator (Bits n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) a.matrix.conjTranspose

@[simp] theorem adjointOperator_eq_star (a : GateApplication G n) :
    adjointOperator a = star (operator a) := by
  exact (map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)) a.matrix)

theorem operator_mem_unitary (a : GateApplication G n) :
    operator a ∈ unitary (Operator (Bits n)) :=
  CleanEndpointBlocks.toEuclideanCLM_mem_unitary a.isUnitary

theorem adjointOperator_mem_unitary (a : GateApplication G n) :
    adjointOperator a ∈ unitary (Operator (Bits n)) := by
  rw [adjointOperator_eq_star]
  exact Unitary.star_mem (operator_mem_unitary a)

@[simp] theorem operator_mul_adjointOperator (a : GateApplication G n) :
    operator a * adjointOperator a = 1 := by
  rw [adjointOperator_eq_star]
  exact Unitary.mul_star_self_of_mem (operator_mem_unitary a)

@[simp] theorem adjointOperator_mul_operator (a : GateApplication G n) :
    adjointOperator a * operator a = 1 := by
  rw [adjointOperator_eq_star]
  exact Unitary.star_mul_self_of_mem (operator_mem_unitary a)

theorem operator_norm_le_one (a : GateApplication G n) : ‖operator a‖ ≤ 1 :=
  CleanEndpointBlocks.toEuclideanCLM_norm_le_one a.isUnitary

theorem adjointOperator_norm_le_one (a : GateApplication G n) :
    ‖adjointOperator a‖ ≤ 1 := by
  exact CleanEndpointBlocks.toEuclideanCLM_norm_le_one
    ⟨by simpa using a.isUnitary.2, by simpa using a.isUnitary.1⟩

/-- Physical conjugation by an actual ordered native gate application. -/
def conjugate (a : GateApplication G n) (A : Operator (Bits n)) :
    Operator (Bits n) := operator a * A * adjointOperator a

theorem conjugate_skewAdjoint (a : GateApplication G n) (A : Operator (Bits n))
    (hA : A ∈ skewAdjoint (Operator (Bits n))) :
    conjugate a A ∈ skewAdjoint (Operator (Bits n)) := by
  rw [conjugate, adjointOperator_eq_star]
  exact skewAdjoint.conjugate hA (operator a)

theorem conjugate_real_smul (a : GateApplication G n) (t : ℝ)
    (A : Operator (Bits n)) : conjugate a (t • A) = t • conjugate a A := by
  ext x : 1
  simp only [conjugate, mul_apply_eq_comp,
    smul_apply, ContinuousLinearMap.map_smul_of_tower]

/-- Conjugation commutes with the full bounded-time exponential, exactly. -/
theorem exp_conjugate (a : GateApplication G n) (A : Operator (Bits n)) (t : ℝ) :
    NormedSpace.exp (t • conjugate a A) =
      operator a * NormedSpace.exp (t • A) * adjointOperator a := by
  let : NormedAlgebra ℚ (Operator (Bits n)) := .restrictScalars ℚ ℂ _
  let u : (Operator (Bits n))ˣ :=
    ⟨operator a, adjointOperator a, operator_mul_adjointOperator a,
      adjointOperator_mul_operator a⟩
  rw [← conjugate_real_smul]
  exact NormedSpace.exp_units_conj u (t • A)

/-- Unitary conjugation preserves the true Euclidean operator norm. -/
theorem norm_conjugate (a : GateApplication G n) (A : Operator (Bits n)) :
    ‖conjugate a A‖ = ‖A‖ := by
  rw [conjugate, CStarRing.norm_mul_mem_unitary _ (adjointOperator_mem_unitary a),
    CStarRing.norm_mem_unitary_mul _ (operator_mem_unitary a)]

theorem conjugate_sub (a : GateApplication G n) (A B : Operator (Bits n)) :
    conjugate a (A - B) = conjugate a A - conjugate a B := by
  simp only [conjugate, mul_sub, sub_mul]

theorem conjugate_smul (a : GateApplication G n) (c : ℂ)
    (A : Operator (Bits n)) : conjugate a (c • A) = c • conjugate a A := by
  simp only [conjugate, mul_smul_comm, smul_mul_assoc]

theorem norm_conjugate_sub (a : GateApplication G n) (A B : Operator (Bits n)) :
    ‖conjugate a A - conjugate a B‖ = ‖A - B‖ := by
  rw [← conjugate_sub, norm_conjugate]

/-- The Hermitian matrix convention `i H` commutes with actual conjugation. -/
theorem skewOperator_conjugate (a : GateApplication G n) (H : QubitMatrix n) :
    skewOperator (a.matrix * H * a.matrix.conjTranspose) =
      conjugate a (skewOperator H) := by
  simp only [skewOperator, conjugate, operator, adjointOperator,
    ← map_mul, Matrix.mul_smul, Matrix.smul_mul]

end
end AdditiveDichotomyRebuild.NativeConjugationOperator
