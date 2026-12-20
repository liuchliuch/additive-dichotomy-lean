import AdditiveDichotomyRebuild.NativePolynomialCleanControl

/-!
# Zero-auxiliary clean blocks from actual positive native circuits

The embedding uses the literal empty auxiliary register, and its endpoint
operator is exactly the evaluated original circuit, including its phase.
-/
namespace AdditiveDichotomyRebuild.NativeCircuitCleanBlock

open GateSemantics WeakCompressionBounds NativeFreshAncillaComposition
open FreshCompressionRealization PositiveWordSubstitution
noncomputable section
set_option backward.isDefEq.respectTransparency false

def ofCircuit {G : GateLibrary} {n : ℕ} (c : Circuit G n) : NativeBlock G n where
  auxiliary := 0
  circuit := c
  input := Fin.elim0
  output := Fin.elim0

@[simp] theorem ofCircuit_auxiliary {G : GateLibrary} {n : ℕ} (c : Circuit G n) :
    (ofCircuit c).auxiliary = 0 := rfl

@[simp] theorem ofCircuit_length {G : GateLibrary} {n : ℕ} (c : Circuit G n) :
    (ofCircuit c).length = c.length := rfl

@[simp] theorem ofCircuit_block {G : GateLibrary} {n : ℕ} (c : Circuit G n) :
    (ofCircuit c).block = evaluate c := by
  have h (x : Bits n) : Fin.append x (Fin.elim0 : Bits 0) = x := by
    funext i
    exact Fin.append_left x Fin.elim0 i
  ext y x
  change evaluate c (Fin.append y Fin.elim0) (Fin.append x Fin.elim0) = _
  rw [h, h]

@[simp] theorem ofCircuit_operator {G : GateLibrary} {n : ℕ} (c : Circuit G n) :
    (ofCircuit c).operator = Matrix.toEuclideanCLM (𝕜 := ℂ) (evaluate c) := by
  simp [NativeBlock.operator]

theorem ofCircuit_approximates {G : GateLibrary} {n : ℕ} (c : Circuit G n) :
    (ofCircuit c).Approximates (Matrix.toEuclideanCLM (𝕜 := ℂ) (evaluate c)) 0 := by
  refine ⟨1, norm_one, ?_⟩
  simp

/-- A formal adjoint appears only as the target. Its witness is a positive
native word with polynomial length and no auxiliary qubits. -/
theorem exists_inverse_block {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) (k : ℕ) (hk : 0 < k) :
    ∃ v : NativeBlock G n,
      v.Approximates (Matrix.toEuclideanCLM (𝕜 := ℂ) a.matrix.conjTranspose)
        ((1 / (k : ℝ)) / 2) ∧
      v.length ≤ libraryConstant G * (2 * k) ^ libraryDegree G ∧
      v.auxiliary = 0 := by
  obtain ⟨c, hc, _, he⟩ := exists_positive_circuit G [⟨a, true⟩] k hk
  refine ⟨ofCircuit c, ⟨1, norm_one, ?_⟩, ?_, rfl⟩
  · simpa only [ofCircuit_operator, one_smul, ← map_sub,
      evaluateSigned, SignedApplication.matrix, Bool.true_eq, ↓reduceIte, one_mul]
      using he.le
  · simpa using hc

end
end AdditiveDichotomyRebuild.NativeCircuitCleanBlock
