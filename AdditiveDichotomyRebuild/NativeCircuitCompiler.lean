import AdditiveDichotomyRebuild.NativeSignedCompilerCorrectness
import AdditiveDichotomyRebuild.PositiveNativeWordCompiler

/-! From actual numerical input or a fixed algebraic target to a circuit
using only the original native gates. -/
namespace AdditiveDichotomyRebuild.NativeCircuitCompiler
open GateSemantics ComputationalBitModel PositiveWordSubstitution PositiveNativeWordCodec
open NativeCompilerStages NativeCompilerClocks NativeCompilerAccuracy NativeLocalMatrixLog
open NativeFlowWordBracketPreprocessing NativeRestrictedWordNet
open ClosedMatrixIdentityComponent ClosedMatrixCommutatorClosure
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryBranchingRecursion (bitPolyTime_pack)
open BinaryFiniteAlgebraicMatrixLog BinaryFixedComplexMatrix
open FixedMatrixLogPrecision (δ)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

attribute [local irreducible] NativeSignedCompiler.compileOutput NativeCompilerStages.precision
  NativeCompilerClocks.depthClock NativeFlowWordBracketPreprocessing.nativeFlowPreprocessing
  BinaryFixedAlgebraicMatrix.fixedMatrixOutput PositiveNativeWordCompiler.compileOutput

variable {G : GateLibrary} {n : ℕ} {H : Submonoid (QubitMatrix n)}
  {hclosed : IsClosed (H : Set (QubitMatrix n))}
  (p : Configuration G n H hclosed)

def circuitOutput (bits : Binary) : Binary :=
  PositiveNativeWordCompiler.compileOutput G n
    (pack (firstPayload bits) (NativeSignedCompiler.compileOutput p bits))

theorem bitPolyTime_circuitOutput : BitPolyTime (circuitOutput p) :=
  by
    unfold circuitOutput
    simpa only [Function.comp_def] using (PositiveNativeWordCompiler.bitPolyTime_compileOutput G n).comp
      (bitPolyTime_pack bitPolyTime_firstPayload (NativeSignedCompiler.bitPolyTime_compileOutput p))

theorem circuitOutput_correct (accuracy target : Binary) (U : QubitMatrix n) (hU : U ∈ H)
    (hinput : operatorNorm (targetValue n target-U) ≤ δ (precision p accuracy (depthClock accuracy)).length) :
    ∃ c : Circuit G n, circuitOutput p (pack accuracy target) = encodeCircuit c ∧
      operatorNorm (evaluate c-U) ≤ 2/(accuracy.length+1:ℝ) := by
  obtain ⟨w, hw, _, he, _⟩ :=
    NativeSignedCompiler.compileOutput_correct p accuracy target U hU hinput
  let c := PositiveNativeWordCompiler.compiledCircuit accuracy w
  have hc : circuitOutput p (pack accuracy target) = encodeCircuit c := by
    rw [circuitOutput, firstPayload_pack, hw, PositiveNativeWordCompiler.compileOutput_encoded]
  refine ⟨c,hc,?_⟩
  have hinv := PositiveNativeWordCompiler.compiledCircuit_error accuracy w
  change operatorNorm (evaluate c - evaluateSigned w) ≤ _ at hinv
  rw [operatorNorm_eq] at hinv ⊢
  have ht := norm_sub_le_norm_sub_add_norm_sub (evaluate c) (evaluateSigned w) U
  exact ht.trans ((add_le_add hinv (by simpa only [operatorNorm_eq] using he)).trans (by ring_nf; rfl))

abbrev NativeConfiguration (G : GateLibrary) (n : ℕ) :=
  Configuration G n (commutatorClosure (nativeMatrixMonoid G n))
    (commutatorClosure_closed (nativeMatrixMonoid G n))

def nativeConfiguration (G : GateLibrary) (n : ℕ) : NativeConfiguration G n where
  flow := nativeFlowPreprocessing G n
  unitary_mem := commutatorClosure_unitary (nativeMatrixMonoid G n)
    (nativeMatrixMonoid_closed G n) (nativeMatrixMonoid_unitary G n) (nativeMatrixMonoid_star G n)
  star_mem := commutatorClosure_star (nativeMatrixMonoid G n)
  dense := native_commutatorClosure_restrictedValues_dense G n

def nativeCircuitOutput (G : GateLibrary) (n : ℕ) : Binary → Binary :=
  circuitOutput (nativeConfiguration G n)

theorem bitPolyTime_nativeCircuitOutput (G : GateLibrary) (n : ℕ) :
    BitPolyTime (nativeCircuitOutput G n) := bitPolyTime_circuitOutput _

def doubledAccuracy (bits : Binary) : Binary := bits ++ bits ++ [true]

theorem bitPolyTime_doubledAccuracy : BitPolyTime doubledAccuracy :=
  (bitPolyTime_id.append bitPolyTime_id).append (bitPolyTime_const _)

theorem doubledAccuracy_length (bits : Binary) : (doubledAccuracy bits).length = 2*bits.length+1 := by
  simp only [doubledAccuracy, List.length_append, List.length_singleton]
  omega

def targetGuard (n : ℕ) : ℕ := FixedMatrixLogPrecision.coefficientExponent (dimension n)

def algebraicClock (bits : Binary) : Binary :=
  precision p (doubledAccuracy bits) (depthClock (doubledAccuracy bits)) ++
    List.replicate (targetGuard n) false

theorem bitPolyTime_algebraicClock : BitPolyTime (algebraicClock p) :=
  by
    unfold algebraicClock
    simpa only [Function.comp_def] using (bitPolyTime_precision p bitPolyTime_doubledAccuracy
      (bitPolyTime_depthClock.comp bitPolyTime_doubledAccuracy)).append
      (bitPolyTime_const (List.replicate (targetGuard n) false))

def fixedTargetInput (U : QubitMatrix n) (hAlg : CollectiveConservation.AlgebraicMatrix U)
    (bits : Binary) : Binary :=
  let clock := algebraicClock p bits
  pack (doubledAccuracy bits)
    (pack (clock ++ [false,false])
      (BinaryFixedAlgebraicMatrix.fixedMatrixOutput (indexedMatrix U) (algebraic_indexedMatrix U hAlg) clock))

theorem bitPolyTime_fixedTargetInput
    (U : QubitMatrix n) (hAlg : CollectiveConservation.AlgebraicMatrix U) :
    BitPolyTime (fixedTargetInput p U hAlg) := by
  unfold fixedTargetInput
  simpa only [Function.comp_def] using bitPolyTime_pack bitPolyTime_doubledAccuracy
    (bitPolyTime_pack ((bitPolyTime_algebraicClock p).append (bitPolyTime_const [false,false]))
      ((BinaryFixedAlgebraicMatrix.bitPolyTime_fixedMatrixOutput (indexedMatrix U)
        (algebraic_indexedMatrix U hAlg)).comp (bitPolyTime_algebraicClock p)))

def fixedTargetCircuit (U : QubitMatrix n) (hAlg : CollectiveConservation.AlgebraicMatrix U) :
    Binary → Binary := circuitOutput p ∘ fixedTargetInput p U hAlg

theorem bitPolyTime_fixedTargetCircuit
    (U : QubitMatrix n) (hAlg : CollectiveConservation.AlgebraicMatrix U) :
    BitPolyTime (fixedTargetCircuit p U hAlg) :=
  (bitPolyTime_circuitOutput p).comp (bitPolyTime_fixedTargetInput p U hAlg)

theorem fixedTargetCircuit_correct (U : QubitMatrix n) (hU : U ∈ H)
    (hAlg : CollectiveConservation.AlgebraicMatrix U) (bits : Binary) :
    ∃ c : Circuit G n, fixedTargetCircuit p U hAlg bits = encodeCircuit c ∧
      operatorNorm (evaluate c-U) ≤ 1/(bits.length+1:ℝ) := by
  let a := doubledAccuracy bits
  let q := precision p a (depthClock a)
  let clock := algebraicClock p bits
  let f := BinaryFixedAlgebraicMatrix.fixedMatrixOutput (indexedMatrix U) (algebraic_indexedMatrix U hAlg)
  let target := pack (clock ++ [false,false]) (f clock)
  have hclock : clock.length = q.length + targetGuard n := by
    simp [clock, algebraicClock, q, a]
  have hscale : (dimension n : ℝ)^2*δ clock.length ≤ δ q.length := by
    apply scale_delta (c := targetGuard n)
    · exact (FixedMatrixLogPrecision.d_sq_le_C _).trans (FixedMatrixLogPrecision.coefficient_le_two_pow _)
    · exact hclock.ge
  have herror : operatorNorm (targetValue n target-U) ≤ δ q.length := by
    have happrox := BinaryFixedAlgebraicMatrix.fixedMatrixOutput_operator_error (indexedMatrix U)
      (algebraic_indexedMatrix U hAlg) clock
    have he : operatorNorm (targetValue n target-U) = operatorNorm
        (BinaryFixedComplexMatrix.matrixValue (rawMatrix (dimension n) (f clock)) (clock.length+2) - indexedMatrix U) := by
      rw [operatorNorm_eq, operatorNorm_eq, ← StarAlgEquiv.norm_map (indexEquiv (Bits n)) (targetValue n target-U), map_sub]
      simp only [targetValue, target, firstPayload_pack, secondPayload_pack, List.length_append,
        List.length_cons, List.length_nil, indexEquiv_unindexedValue]
      rfl
    rw [he]
    change
      operatorNorm (BinaryFixedComplexMatrix.matrixValue (rawMatrix (dimension n) (f clock))
        (clock.length+2)-indexedMatrix U) ≤ (dimension n:ℝ)^2*(2:ℝ)^(-(clock.length:ℤ)) at happrox
    rw [← FixedMatrixLogPrecision.δ_eq_zpow] at happrox
    exact happrox.trans hscale
  obtain ⟨c,hc,he⟩ := circuitOutput_correct p a target U hU herror
  refine ⟨c,hc,he.trans_eq ?_⟩
  simp only [a, doubledAccuracy_length, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  have hz : (bits.length:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

def nativeFixedTargetCircuit (G : GateLibrary) (n : ℕ) (U : QubitMatrix n)
    (hAlg : CollectiveConservation.AlgebraicMatrix U) : Binary → Binary :=
  fixedTargetCircuit (nativeConfiguration G n) U hAlg

theorem bitPolyTime_nativeFixedTargetCircuit (G : GateLibrary) (n : ℕ) (U : QubitMatrix n)
    (hAlg : CollectiveConservation.AlgebraicMatrix U) :
    BitPolyTime (nativeFixedTargetCircuit G n U hAlg) := bitPolyTime_fixedTargetCircuit _ _ _

theorem nativeFixedTargetCircuit_correct (G : GateLibrary) (n : ℕ) (U : QubitMatrix n)
    (hU : U ∈ commutatorClosure (nativeMatrixMonoid G n)) (hAlg : CollectiveConservation.AlgebraicMatrix U)
    (bits : Binary) :
    ∃ c : Circuit G n, nativeFixedTargetCircuit G n U hAlg bits = encodeCircuit c ∧
      operatorNorm (evaluate c-U) ≤ 1/(bits.length+1:ℝ) :=
  fixedTargetCircuit_correct _ U hU hAlg bits

end
end AdditiveDichotomyRebuild.NativeCircuitCompiler
