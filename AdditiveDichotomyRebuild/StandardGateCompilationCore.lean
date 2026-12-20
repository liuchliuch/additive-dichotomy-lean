import AdditiveDichotomyRebuild.StandardQuantumGateLibrary
import AdditiveDichotomyRebuild.BinaryNativeCircuitSubstitution
import AdditiveDichotomyRebuild.PromiseGapArithmetic
import AdditiveDichotomyRebuild.BinaryUnaryPolynomialClock
import AdditiveDichotomyRebuild.NativeCompilerClocks
import AdditiveDichotomyRebuild.BinaryBranchingRecursionMachine

/-! Applying a fixed finite family of actual gate programs to a raw native
instance. The compiled phase may be any unit phase selected at the local
gate, so a projective approximation need not choose a prescribed root. -/
namespace AdditiveDichotomyRebuild.StandardGateCompilation

open GateSemantics ComputationalBitModel Computability
open StandardQuantumGateLibrary BinaryNativeCircuitSubstitution PositiveNativeWordCodec
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryNativeApplicationParser
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryBranchingRecursion (bitPolyTime_pack)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- The certificate is for a bit program at a fixed gate, not an estimate
specified only as a real-valued function. -/
structure LocalProgram (G : GateLibrary) (g : Fin G.size) where
  phase : ℂ
  phase_norm : ‖phase‖ = 1
  phase_algebraic : IsAlgebraic ℚ phase
  output : Binary → Binary
  time : BitPolyTime output
  circuit : Binary → Circuit standardLibrary (G.arity g)
  encoded : ∀ clock, output clock = encodeCircuit (circuit clock)
  error : ∀ clock, ‖evaluate (circuit clock) - phase • G.matrix g‖ ≤ 1/(clock.length+1:ℝ)

abbrev LocalPrograms (G : GateLibrary) := ∀ g : Fin G.size, LocalProgram G g

variable {G : GateLibrary} (programs : LocalPrograms G)

def phasedLibrary : GateLibrary where
  size := G.size
  arity := G.arity
  matrix g := (programs g).phase • G.matrix g
  unitary g := NativeDeterminantNormalization.unitary_smul_of_norm_one
    (G.unitary g) (programs g).phase_norm
  algebraic g y x := (programs g).phase_algebraic.mul (G.algebraic g y x)

def phasedApplication {n : ℕ} (a : GateApplication G n) :
    GateApplication (phasedLibrary programs) n := ⟨a.gate, a.placement⟩

def phasedCircuit {n : ℕ} (c : Circuit G n) : Circuit (phasedLibrary programs) n :=
  c.map (phasedApplication programs)

def wordPhase {n : ℕ} : Circuit G n → ℂ
  | [] => 1
  | a :: c => wordPhase c * (programs a.gate).phase

theorem wordPhase_norm {n : ℕ} (c : Circuit G n) : ‖wordPhase programs c‖ = 1 := by
  induction c with
  | nil => simp [wordPhase]
  | cons a c ih =>
    rw [wordPhase, norm_mul, ih, (programs a.gate).phase_norm, mul_one]

theorem phasedApplication_matrix {n : ℕ} (a : GateApplication G n) :
    (phasedApplication programs a).matrix = (programs a.gate).phase • a.matrix :=
  NativeDeterminantNormalization.place_smul a.placement (programs a.gate).phase (G.matrix a.gate)

theorem evaluate_phasedCircuit {n : ℕ} (c : Circuit G n) :
    evaluate (phasedCircuit programs c) = wordPhase programs c • evaluate c := by
  induction c with
  | nil => simp [phasedCircuit, wordPhase, evaluate]
  | cons a c ih =>
    change evaluate (phasedCircuit programs c) * (phasedApplication programs a).matrix =
      (wordPhase programs c * (programs a.gate).phase) • (evaluate c * a.matrix)
    rw [ih, phasedApplication_matrix, smul_mul_assoc, mul_smul_comm, smul_smul]

def compiledCircuit {n : ℕ} (clock : Binary) (c : Circuit G n) : Circuit standardLibrary n :=
  substitutedCircuit (fun g => (programs g).circuit clock) c

theorem compiledCircuit_error {n : ℕ} (clock : Binary) (c : Circuit G n) :
    ‖evaluate (compiledCircuit programs clock c) - wordPhase programs c • evaluate c‖ ≤
      c.length / (clock.length+1:ℝ) := by
  have h := substitutedCircuit_error (S := phasedLibrary programs) (T := standardLibrary)
    (fun g => (programs g).circuit clock) (phasedCircuit programs c) (fun g => (programs g).error clock)
  have hc : substitutedCircuit (S := phasedLibrary programs) (fun g => (programs g).circuit clock)
      (phasedCircuit programs c) = compiledCircuit programs clock c := by
    simp only [phasedCircuit, substitutedCircuit, List.flatMap_map, phasedApplication, compiledCircuit]
  rw [hc, evaluate_phasedCircuit] at h
  simpa only [phasedCircuit, List.length_map, mul_one_div] using h

def frameInstance (G : GateLibrary) : Binary → Binary :=
  frameApplicationList (nativeSignature G) ∘ skipBlocks 3

theorem bitPolyTime_frameInstance (G : GateLibrary) : BitPolyTime (frameInstance G) :=
  (bitPolyTime_frameApplicationList _).comp (bitPolyTime_skipBlocks 3)

theorem frameInstance_encoded (i : Instance (nativeSignature G)) :
    frameInstance G (encodeInstance i) = encodeCircuit i.circuit := by
  have hs : skipBlocks 3 (encodeInstance i) = rawApplicationCodec.list.put i.val.2.2.2 := by
    simp only [encodeInstance, rawCodec, Codec.pair, binaryCodec, natCodec, skipBlocks,
      afterFirstBlock_block_append]
    rfl
  have happs : i.circuit.map rawApplication = i.val.2.2.2 :=
    BinaryProductCircuitInstanceCoordinates.circuit_applicationData i
  have hp : i.circuit.map applicationPayload = i.val.2.2.2.map rawApplicationCodec.put := by
    change i.circuit.map (rawApplicationCodec.put ∘ rawApplication) = _
    rw [← List.map_map, happs]
  rw [frameInstance, Function.comp_apply, hs,
    frameApplicationList_valid (nativeSignature G) i.val.1 _ i.property.2.2, encodeCircuit_eq, ← hp]
  simp only [Codec.list, binaryCodec, List.length_map, BinaryFramedListFold.stream]

def circuitOutput (bits : Binary) : Binary :=
  substitutionOutput G (fun g => (programs g).output)
    (pack (firstPayload bits) (frameInstance G (secondPayload bits)))

theorem bitPolyTime_circuitOutput : BitPolyTime (circuitOutput programs) := by
  unfold circuitOutput
  simpa only [Function.comp_def] using
    (bitPolyTime_substitutionOutput G _ (fun g => (programs g).time)).comp
      (bitPolyTime_pack bitPolyTime_firstPayload ((bitPolyTime_frameInstance G).comp bitPolyTime_secondPayload))

theorem circuitOutput_encoded (clock : Binary) (i : Instance (nativeSignature G)) :
    circuitOutput programs (pack clock (encodeInstance i)) = encodeCircuit (compiledCircuit programs clock i.circuit) := by
  rw [circuitOutput, firstPayload_pack, secondPayload_pack, frameInstance_encoded]
  exact substitutionOutput_encoded _ clock _ (fun g => (programs g).encoded clock) i.circuit

def compiledInstance (clock : Binary) (i : Instance (nativeSignature G)) :
    Instance (nativeSignature standardLibrary) :=
  PositiveNativeWordInstance.nativeInstance i.val.2.1 i.val.2.2.1 (compiledCircuit programs clock i.circuit)
    i.property.1 i.property.2.1

def instanceOutput (bits : Binary) : Binary :=
  let input := secondPayload bits
  PositiveNativeWordInstance.instanceOutput
    (PositiveNativeWordInstance.request (firstPayload input) (firstPayload (skipBlocks 1 input))
      (firstPayload (skipBlocks 2 input)) (circuitOutput programs bits))

theorem bitPolyTime_instanceOutput : BitPolyTime (instanceOutput programs) := by
  let fw := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
  let fx := bitPolyTime_firstPayload.comp ((bitPolyTime_skipBlocks 1).comp bitPolyTime_secondPayload)
  let fy := bitPolyTime_firstPayload.comp ((bitPolyTime_skipBlocks 2).comp bitPolyTime_secondPayload)
  unfold instanceOutput PositiveNativeWordInstance.request
  simpa only [Function.comp_def] using PositiveNativeWordInstance.bitPolyTime_instanceOutput.comp
    (bitPolyTime_pack fw (bitPolyTime_pack fx (bitPolyTime_pack fy (bitPolyTime_circuitOutput programs))))

theorem instanceOutput_encoded (clock : Binary) (i : Instance (nativeSignature G)) :
    instanceOutput programs (pack clock (encodeInstance i)) = encodeInstance (compiledInstance programs clock i) := by
  have hw : firstPayload (encodeInstance i) = encodeNat i.width := by
    simp only [encodeInstance,rawCodec,Codec.pair,natCodec,firstPayload_block_append]
    rfl
  have hx : firstPayload (skipBlocks 1 (encodeInstance i)) = i.val.2.1 := by
    simp only [encodeInstance,rawCodec,Codec.pair,natCodec,binaryCodec,skipBlocks,
      afterFirstBlock_block_append,firstPayload_block_append]
  have hy : firstPayload (skipBlocks 2 (encodeInstance i)) = i.val.2.2.1 := by
    simp only [encodeInstance,rawCodec,Codec.pair,natCodec,binaryCodec,skipBlocks,
      afterFirstBlock_block_append,firstPayload_block_append]
  simp only [instanceOutput, secondPayload_pack, circuitOutput_encoded, hw, hx, hy]
  exact PositiveNativeWordInstance.instanceOutput_encoded _ _ _ i.property.1 i.property.2.1


theorem compiledInstance_amplitude (clock : Binary) (i : Instance (nativeSignature G)) :
    (compiledInstance programs clock i).amplitude =
      evaluate (compiledCircuit programs clock i.circuit) i.output i.input := by
  unfold compiledInstance
  rw [PositiveNativeWordInstance.nativeInstance_amplitude]
  rfl

theorem compiledInstance_modulus_error (clock : Binary) (i : Instance (nativeSignature G)) :
    |(compiledInstance programs clock i).modulus - i.modulus| ≤
      i.circuit.length / (clock.length+1:ℝ) := by
  let phase := wordPhase programs i.circuit
  have hphase := wordPhase_norm programs i.circuit
  have hentry := PositiveWordSubstitution.entry_norm_le_operator_norm
    (evaluate (compiledCircuit programs clock i.circuit) - phase • evaluate i.circuit) i.input i.output
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hentry
  have h := hentry.trans (compiledCircuit_error programs clock i.circuit)
  have ha : ‖phase * i.amplitude‖ = ‖i.amplitude‖ := by
    rw [norm_mul, hphase, one_mul]
  have habs := abs_norm_sub_norm_le (compiledInstance programs clock i).amplitude (phase * i.amplitude)
  rw [ha, compiledInstance_amplitude] at habs
  simp only [Instance.modulus, compiledInstance_amplitude]
  exact habs.trans (by simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Instance.amplitude_eq_native] using h)

theorem instance_modulus_le_one {S : GateLibrary} (i : Instance (nativeSignature S)) :
    i.modulus ≤ 1 := by
  rw [Instance.modulus, Instance.amplitude_eq_native]
  exact (evaluate_isUnitary i.circuit).entry_norm_le_one i.input i.output

theorem compiledInstance_probability_error (clock : Binary) (i : Instance (nativeSignature G)) :
    |(compiledInstance programs clock i).probability - i.probability| ≤
      2 * (i.circuit.length / (clock.length+1:ℝ)) := by
  rw [Instance.probability_eq_modulus_sq, Instance.probability_eq_modulus_sq]
  exact PromiseGapArithmetic.squared_error_le_twice
    (norm_nonneg _) (instance_modulus_le_one _) (norm_nonneg _) (instance_modulus_le_one _)
    (compiledInstance_modulus_error programs clock i)

def approximationClock : Binary → Binary :=
  BinaryUnaryPolynomialClock.polynomialClock 16 3 ∘ NativeCompilerClocks.incrementClock

theorem bitPolyTime_approximationClock : BitPolyTime approximationClock :=
  (BinaryUnaryPolynomialClock.bitPolyTime_polynomialClock 16 3).comp
    NativeCompilerClocks.bitPolyTime_incrementClock

@[simp] theorem approximationClock_length (bits : Binary) :
    (approximationClock bits).length = 16 * (bits.length+1)^3 := by
  simp only [approximationClock,Function.comp_apply,BinaryUnaryPolynomialClock.polynomialClock_length,
    NativeCompilerClocks.incrementClock_length]

def approximationOutput : Binary → Binary :=
  instanceOutput programs ∘ fun bits => pack (approximationClock bits) bits

theorem bitPolyTime_approximationOutput : BitPolyTime (approximationOutput programs) :=
  (bitPolyTime_instanceOutput programs).comp (bitPolyTime_pack bitPolyTime_approximationClock bitPolyTime_id)

theorem approximationOutput_encoded (i : Instance (nativeSignature G)) :
    approximationOutput programs (encodeInstance i) =
      encodeInstance (compiledInstance programs (approximationClock (encodeInstance i)) i) :=
  instanceOutput_encoded programs _ i

theorem approximationBudget {length gates : ℕ} (h : gates ≤ length) :
    2 * ((gates:ℝ) / ((16 * (length+1)^3:ℕ)+1:ℝ)) ≤ 1 / (8*((length:ℝ)+1)^2) := by
  let q : ℝ := (length:ℝ)+1
  have hq : 0 < q := by dsimp [q]; positivity
  have hL : (gates:ℝ) ≤ q := by
    have hreal : (gates:ℝ) ≤ length := by exact_mod_cast h
    dsimp [q]
    linarith
  push_cast
  change 2*((gates:ℝ)/(16*q^3+1)) ≤ 1/(8*q^2)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hh := mul_le_mul_of_nonneg_right hL (show 0 ≤ q^2 by positivity)
  nlinarith

theorem approximation_probability_error (i : Instance (nativeSignature G)) :
    |(compiledInstance programs (approximationClock (encodeInstance i)) i).probability - i.probability| ≤
      1 / (8*(((encodeInstance i).length:ℝ)+1)^2) := by
  have hs := BinaryProductCircuitInstanceCoordinates.full_endpoint_circuit_cost_le_encoding_length i
  have h := compiledInstance_probability_error programs (approximationClock (encodeInstance i)) i
  rw [approximationClock_length] at h
  exact h.trans (approximationBudget (show i.circuit.length ≤ (encodeInstance i).length by omega))

end
end AdditiveDichotomyRebuild.StandardGateCompilation
