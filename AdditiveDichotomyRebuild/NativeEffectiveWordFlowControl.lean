import AdditiveDichotomyRebuild.NativeCircuitCompiler
import AdditiveDichotomyRebuild.NativeInfiniteWordLogControl
import AdditiveDichotomyRebuild.BinaryNativeWordFlow

/-! Varying signed dyadic time along the actual original word logarithm
now produces a positive original circuit. The precision passed to the
exponential is derived from the recursive compiler's root schedule. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveWordFlowControl

open GateSemantics ComputationalBitModel PositiveWordSubstitution PositiveNativeWordCodec
open ProjectiveTower ClosedMatrixIdentityComponent ClosedMatrixCommutatorClosure ClosedMatrixFlowLie
open NativeInfiniteWordLogControl NativeCircuitCompiler NativeCompilerStages NativeCompilerClocks
open NativeLocalMatrixLog BinaryFixedComplexMatrix BinaryFiniteAlgebraicMatrixLog
open BinaryIntegerArithmetic BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryBranchingRecursion (bitPolyTime_pack)
open BinaryDyadicFixedPrecision (fixedValue)
open FixedMatrixLogPrecision (δ)
open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

abbrev request (accuracy timeClock numerator : Binary) : Binary :=
  BinaryNativeWordFlow.flowRequest accuracy timeClock numerator

def compilerAccuracy (bits : Binary) : Binary := doubledAccuracy (clockField bits)

def flowPrecision (G : GateLibrary) (n : ℕ) (bits : Binary) : Binary :=
  precision (nativeConfiguration G n) (compilerAccuracy bits) (depthClock (compilerAccuracy bits))

theorem bitPolyTime_compilerAccuracy : BitPolyTime compilerAccuracy :=
  bitPolyTime_doubledAccuracy.comp bitPolyTime_clockField

theorem bitPolyTime_flowPrecision (G : GateLibrary) (n : ℕ) :
    BitPolyTime (flowPrecision G n) :=
  bitPolyTime_precision (nativeConfiguration G n) bitPolyTime_compilerAccuracy
    (bitPolyTime_depthClock.comp bitPolyTime_compilerAccuracy)

def flowInput (G : GateLibrary) (n : ℕ) (bits : Binary) : Binary :=
  request (flowPrecision G n bits) (leftField bits) (rightField bits)

theorem bitPolyTime_flowInput (G : GateLibrary) (n : ℕ) : BitPolyTime (flowInput G n) :=
  bitPolyTime_pack (bitPolyTime_flowPrecision G n)
    (bitPolyTime_pack bitPolyTime_leftField bitPolyTime_rightField)

def circuitInput {G : GateLibrary} {n : ℕ} (w : SignedWord G n) (bits : Binary) : Binary :=
  pack (compilerAccuracy bits) (pack (BinaryNativeWordFlow.flowClock n (flowPrecision G n bits))
    (BinaryNativeWordFlow.flowOutput w (flowInput G n bits)))

attribute [local irreducible] compilerAccuracy flowPrecision flowInput
  BinaryNativeWordFlow.flowClock BinaryNativeWordFlow.flowOutput

theorem bitPolyTime_circuitInput {G : GateLibrary} {n : ℕ} (w : SignedWord G n) :
    BitPolyTime (circuitInput w) := by
  have hclock : BitPolyTime (fun bits => BinaryNativeWordFlow.flowClock n (flowPrecision G n bits)) := by
    simpa only [Function.comp_def] using
      (BinaryNativeWordFlow.bitPolyTime_flowClock n).comp (bitPolyTime_flowPrecision G n)
  have hmatrix : BitPolyTime (fun bits => BinaryNativeWordFlow.flowOutput w (flowInput G n bits)) := by
    simpa only [Function.comp_def] using
      (BinaryNativeWordFlow.bitPolyTime_flowOutput w).comp (bitPolyTime_flowInput G n)
  unfold circuitInput
  exact bitPolyTime_pack bitPolyTime_compilerAccuracy (bitPolyTime_pack hclock hmatrix)

def flowCircuitOutput {G : GateLibrary} {n : ℕ} (w : SignedWord G n) : Binary → Binary :=
  nativeCircuitOutput G n ∘ circuitInput w

theorem bitPolyTime_flowCircuitOutput {G : GateLibrary} {n : ℕ} (w : SignedWord G n) :
    BitPolyTime (flowCircuitOutput w) :=
  (bitPolyTime_nativeCircuitOutput G n).comp (bitPolyTime_circuitInput w)

theorem flowCircuitOutput_correct {G : GateLibrary} {n : ℕ} (w : SignedWord G n)
    (hnear : operatorNorm (evaluateSigned w - 1) ≤ 1/2)
    (hmem : matrixLog (evaluateSigned w) ∈
      matrixFlowLieSubalgebra (commutatorClosure (nativeMatrixMonoid G n))
        (commutatorClosure_closed (nativeMatrixMonoid G n)))
    (accuracy timeClock : Binary) (z : ℤ) (ht : |fixedValue z timeClock.length| ≤ 1) :
    ∃ c : Circuit G n,
      flowCircuitOutput w (request accuracy timeClock (integerCodec.put z)) = encodeCircuit c ∧
      operatorNorm (evaluate c - NormedSpace.exp
        (fixedValue z timeClock.length • matrixLog (evaluateSigned w))) ≤ 1/(accuracy.length+1:ℝ) := by
  let p := nativeConfiguration G n
  let a := doubledAccuracy accuracy
  let q := precision p a (depthClock a)
  let t := fixedValue z timeClock.length
  let U := NormedSpace.exp (t • matrixLog (evaluateSigned w))
  let f := BinaryNativeWordFlow.flowOutput w (request q timeClock (integerCodec.put z))
  let target := pack (BinaryNativeWordFlow.flowClock n q) f
  have hU : U ∈ commutatorClosure (nativeMatrixMonoid G n) :=
    ((mem_matrixFlowLieSubalgebra _ _ _).mp hmem).2 t
  have htime : |fixedValue z timeClock.length - t| ≤
      δ (BinaryNativeWordFlow.guardClock (BinaryNativeWordFlow.dimension n) q).length := by
    rw [show fixedValue z timeClock.length = t by rfl,sub_self,abs_zero]
    exact (NativeCompilerAccuracy.delta_pos _).le
  obtain ⟨A,hA,herr⟩ := BinaryNativeWordFlow.flowOutput_correct w hnear q timeClock z t ht htime
  have hAv : targetValue n target = unindexedValue (Bits n) A (BinaryNativeWordFlow.flowClock n q).length := by
    have hf : f = (matrixCodec (BinaryNativeWordFlow.dimension n)).put A := hA
    simp only [targetValue,target,firstPayload_pack,secondPayload_pack,hf,rawMatrix_put]
  have hinput : operatorNorm (targetValue n target - U) ≤ δ q.length := by
    rw [hAv]
    exact herr
  obtain ⟨c,hc,he⟩ := circuitOutput_correct p a target U hU hinput
  have hrequest : circuitInput w (request accuracy timeClock (integerCodec.put z)) = pack a target := by
    simp only [circuitInput,compilerAccuracy,flowPrecision,flowInput,BinaryNativeWordFlow.flowRequest,
      clockField,leftField,rightField,a,target,f,q,p,firstPayload_pack,secondPayload_pack]
  have hscale : 2/(a.length+1:ℝ) = 1/(accuracy.length+1:ℝ) := by
    simp only [a,doubledAccuracy_length,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    have hn : (accuracy.length:ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨c,?_,he.trans_eq hscale⟩
  rw [flowCircuitOutput,Function.comp_apply,hrequest]
  exact hc

/-- The infinite/nonmonomial hypotheses alone provide a fixed nonscalar
source and an original positive-circuit program for all signed dyadic times
of magnitude at most one. -/
theorem exists_effective_word_flow_control (G : GateLibrary)
    (hM : ¬ SatisfiesMonomialCondition G)
    (hinf : ∃ n, ¬ Finite (projectiveWidthGroup G n)) :
    ∃ (n : ℕ) (w : SignedWord G n) (A : QubitMatrix n) (output : Binary → Binary),
      ‖evaluateSigned w - 1‖ < 1/2 ∧
      matrixLog (evaluateSigned w) ∈
        matrixFlowLieSubalgebra (commutatorClosure (nativeMatrixMonoid G n))
          (commutatorClosure_closed (nativeMatrixMonoid G n)) ∧
      A = (-Complex.I) • matrixLog (evaluateSigned w) ∧
      A.conjTranspose = A ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      (¬ ∃ s : ℂ, A = s • (1 : QubitMatrix n)) ∧
      output = flowCircuitOutput w ∧ BitPolyTime output ∧
      ∀ (accuracy timeClock : Binary) (z : ℤ), |fixedValue z timeClock.length| ≤ 1 →
        ∃ c : Circuit G n, output (request accuracy timeClock (integerCodec.put z)) = encodeCircuit c ∧
          operatorNorm (evaluate c - NormedSpace.exp
            (fixedValue z timeClock.length • matrixLog (evaluateSigned w))) ≤ 1/(accuracy.length+1:ℝ) := by
  obtain ⟨n,w,A,hnear,hmem,hA,hHerm,htrace,hne,hnscalar,_⟩ :=
    exists_word_log_polynomial_native_control_mem G hM hinf
  refine ⟨n,w,A,flowCircuitOutput w,hnear,hmem,hA,hHerm,htrace,hne,hnscalar,rfl,
    bitPolyTime_flowCircuitOutput w,?_⟩
  exact flowCircuitOutput_correct w (by simpa only [operatorNorm_eq] using hnear.le) hmem

end
end AdditiveDichotomyRebuild.NativeEffectiveWordFlowControl
