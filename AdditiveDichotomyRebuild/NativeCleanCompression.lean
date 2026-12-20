import AdditiveDichotomyRebuild.NativeCleanLieRealization

/-!
# Native fresh weak-compression words with complete computational endpoints

An existing positive native circuit on data plus a register to be compressed
keeps every gate and merely classifies the latter register as auxiliary.
The proved width-reassociation law preserves every complete matrix entry.
Repetition is the actual fresh-native construction, not an abstract matrix
existence assertion. No success amplitude is divided out.
-/

namespace AdditiveDichotomyRebuild.NativeFreshAncillaComposition.NativeBlock

open GateSemantics WeakCompressionBounds FreshCompressionRealization AdmissibleLieClosure

noncomputable section

/-- Move the final `q` data qubits into the complete auxiliary endpoint.
The original native list and every original simulator auxiliary survive. -/
def compress {G : GateLibrary} {n q : ℕ} (a : Bits q) (u : NativeBlock G (n + q)) : NativeBlock G n where
  auxiliary := q + u.auxiliary
  circuit := transportCircuit (finCongr (Nat.add_assoc n q u.auxiliary)).toEmbedding u.circuit
  input := Fin.append a u.input
  output := Fin.append a u.output

@[simp] theorem compress_auxiliary {G : GateLibrary} {n q : ℕ} (a : Bits q) (u : NativeBlock G (n + q)) :
    (compress a u).auxiliary = q + u.auxiliary := rfl

@[simp] theorem compress_length {G : GateLibrary} {n q : ℕ} (a : Bits q) (u : NativeBlock G (n + q)) :
    (compress a u).length = u.length := transportCircuit_length _ _

@[simp] theorem compress_calls {G : GateLibrary} {n q : ℕ} (a : Bits q) (u : NativeBlock G (n + q))
    (g : Fin G.size) : calls g (compress a u).circuit = calls g u.circuit := calls_transportCircuit _ _ _

/-- Literal full-matrix equality for the nested complete endpoint. -/
theorem compress_block {G : GateLibrary} {n q : ℕ} (a : Bits q) (u : NativeBlock G (n + q)) :
    (compress a u).block = computationalBlock (splitMatrix u.block) a := by
  ext y x
  change evaluate (transportCircuit (finCongr (Nat.add_assoc n q u.auxiliary)).toEmbedding u.circuit)
    (Fin.append y (Fin.append a u.output)) (Fin.append x (Fin.append a u.input)) = _
  rw [evaluate_transportCircuit, place_equiv_apply]
  have hi : restrict (finCongr (Nat.add_assoc n q u.auxiliary)).toEmbedding
      (Fin.append x (Fin.append a u.input)) = Fin.append (Fin.append x a) u.input :=
    (Fin.append_assoc x a u.input).symm
  have ho : restrict (finCongr (Nat.add_assoc n q u.auxiliary)).toEmbedding
      (Fin.append y (Fin.append a u.output)) = Fin.append (Fin.append y a) u.output :=
    (Fin.append_assoc y a u.output).symm
  rw [hi, ho]
  rfl

/-- The original endpoint operator expressed in the explicit data/target-
compression product basis, without changing the operator or its phase. -/
def splitOperator {G : GateLibrary} {n q : ℕ} (u : NativeBlock G (n + q)) :
    Operator (Bits n × Bits q) := Matrix.toEuclideanCLM (𝕜 := ℂ) (splitMatrix u.block)

theorem compress_operator {G : GateLibrary} {n q : ℕ} (a : Bits q) (u : NativeBlock G (n + q)) :
    (compress a u).operator = compression (computationalEmbedding a) (splitOperator u) := by
  rw [operator, compress_block]
  symm
  exact compression_eq_computationalBlock _ _

/-- An arbitrary full native-circuit clean error cannot increase when the
new complete computational endpoint is selected. Its phase is retained. -/
theorem compress_error_le {G : GateLibrary} {n q : ℕ} (a : Bits q) (u : NativeBlock G (n + q))
    (V : Operator (Bits n × Bits q)) (ζ : ℂ) :
    ‖(compress a u).operator - ζ • compression (computationalEmbedding a) V‖ ≤
      ‖splitOperator u - ζ • V‖ := by
  rw [compress_operator, ← map_smul, ← map_sub]
  exact compression_norm_le _ _

/-- Exact native resources for `r` weak interactions. Every one of the `q`
compressed wires and every simulator auxiliary is fresh at every call. -/
theorem repeated_compress_resources {G : GateLibrary} {n q : ℕ}
    (a : Bits q) (u : NativeBlock G (n + q)) (r : ℕ) :
    ((compress a u).repeatFresh r).auxiliary = r * (q + u.auxiliary) ∧
      ((compress a u).repeatFresh r).length = r * u.length ∧
      ∀ g, calls g ((compress a u).repeatFresh r).circuit = r * calls g u.circuit := by
  refine ⟨by simp, by simp, ?_⟩
  intro g
  exact (repeatFresh_calls (compress a u) g r).trans (congrArg (r * ·) (compress_calls a u g))

/-- Full native positive-circuit weak compression. The only simulation
premise is the supplied elementary circuit's actual endpoint error.
The fresh realization, contraction, and quadratic analytic error are proved.
The resulting scalar is the original scalar raised to the repetition count. -/
theorem repeated_compress_error {G : GateLibrary} {n q : ℕ}
    (a : Bits q) (u : NativeBlock G (n + q))
    (A : Operator (Bits n × Bits q)) (hA : A ∈ skewAdjoint (Operator (Bits n × Bits q)))
    (t : ℝ) (r : ℕ) (hr : 0 < r) (hsmall : |t| * ‖A‖ ≤ (r : ℝ))
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (ε : ℝ)
    (hu : ‖splitOperator u - ζ • NormedSpace.exp ((t / r) • A)‖ ≤ ε) :
    ‖((compress a u).repeatFresh r).operator -
        ζ ^ r • NormedSpace.exp (t • compression (computationalEmbedding a) A)‖ ≤
      (r : ℝ) * ε + 2 * t ^ 2 * ‖A‖ ^ 2 / r := by
  have hc := norm_operator_le_one (compress a u)
  let V := compression (computationalEmbedding (D := Bits n) a) (NormedSpace.exp ((t / r) • A))
  have hV : ‖V‖ ≤ 1 := compression_flow_norm_le_one _ A hA (t / r)
  have he : ‖(compress a u).operator - ζ • V‖ ≤ ε := (compress_error_le a u _ ζ).trans hu
  rw [repeatFresh_operator]
  exact (phased_final_error ((compress a u).operator ^ r) (V ^ r) _
    (ζ ^ r) (by simp [norm_pow, hζ])).trans (add_le_add
      ((phased_power_error _ _ hc hV ζ hζ r).trans
        (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg r)))
      (computational_repeated_compression_error a A hA t r hr hsmall))

/-- The phase-aware clean-control interface for the same actual native
compression circuit. The primitive comparison phase may be unknown. -/
theorem repeated_compress_approx {G : GateLibrary} {n q : ℕ}
    (a : Bits q) (u : NativeBlock G (n + q))
    (A : Operator (Bits n × Bits q)) (hA : A ∈ skewAdjoint (Operator (Bits n × Bits q)))
    (t : ℝ) (r : ℕ) (hr : 0 < r) (hsmall : |t| * ‖A‖ ≤ (r : ℝ)) (ε : ℝ)
    (hu : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖splitOperator u - ζ • NormedSpace.exp ((t / r) • A)‖ ≤ ε) :
    ((compress a u).repeatFresh r).Approximates
      (NormedSpace.exp (t • compression (computationalEmbedding a) A))
      ((r : ℝ) * ε + 2 * t ^ 2 * ‖A‖ ^ 2 / r) := by
  obtain ⟨ζ, hζ, he⟩ := hu
  exact ⟨ζ ^ r, by simp [norm_pow, hζ],
    repeated_compress_error a u A hA t r hr hsmall ζ hζ ε he⟩

end
end AdditiveDichotomyRebuild.NativeFreshAncillaComposition.NativeBlock
