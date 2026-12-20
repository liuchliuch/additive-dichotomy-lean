import AdditiveDichotomyRebuild.NativeEffectiveWordFlowControl
import AdditiveDichotomyRebuild.NativeEncodedCleanComposition
import AdditiveDichotomyRebuild.NativeCircuitCleanBlock

/-! Certified bit programs for the actual positive native clean blocks.
Time is a signed dyadic with a physical precision clock. The error
parameter is a physical inverse-accuracy request. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveCleanControl

open GateSemantics ComputationalBitModel WeakCompressionBounds
open PositiveWordSubstitution NativeFreshAncillaComposition NativeEncodedCleanComposition
open NativeLocalMatrixLog BinaryFixedComplexMatrix NativeCircuitCleanBlock
open BinaryIntegerArithmetic BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryIntegerPolynomial (multiplyFunctions bitPolyTime_multiplyFunctions
  multiplyFunctions_formula partsValue_integerCodec_put)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryBranchingRecursion (bitPolyTime_pack)
open BinaryDyadicFixedPrecision (fixedValue)
open ClosedMatrixFlowLie ClosedMatrixCommutatorClosure ClosedMatrixIdentityComponent
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
attribute [local instance] LieRing.ofAssociativeRing

variable {G : GateLibrary} {n : ℕ}

abbrev request (accuracy timeClock numerator : Binary) : Binary :=
  BinaryNativeWordFlow.flowRequest accuracy timeClock numerator

@[simp] theorem request_clockField (accuracy timeClock numerator : Binary) :
    clockField (request accuracy timeClock numerator) = accuracy :=
  firstPayload_pack _ _

def tolerance (accuracy : Binary) : ℝ := 1/(accuracy.length+1:ℝ)

structure Family (G : GateLibrary) {n : ℕ} (A : Operator (Bits n)) (T : ℝ) where
  output : Binary → Binary
  bitPolyTime : BitPolyTime output
  correct : ∀ (accuracy timeClock : Binary) (z : ℤ), |fixedValue z timeClock.length| ≤ T →
    ∃ u : NativeBlock G n,
      output (request accuracy timeClock (integerCodec.put z)) = encodeBlock u ∧
      u.Approximates (NormedSpace.exp (fixedValue z timeClock.length • A)) (tolerance accuracy)

def Generator (G : GateLibrary) {n : ℕ} (A : Operator (Bits n)) : Prop :=
  A ∈ skewAdjoint (Operator (Bits n)) ∧ ∀ T ≥ 0, Nonempty (Family G A T)

def Family.restrict {A : Operator (Bits n)} {S T : ℝ} (f : Family G A T) (h : S ≤ T) :
    Family G A S where
  output := f.output
  bitPolyTime := f.bitPolyTime
  correct := fun accuracy timeClock z ht => f.correct accuracy timeClock z (ht.trans h)

private theorem matrixOperator_real_smul (t : ℝ) (X : QubitMatrix n) :
    matrixOperator (t • X) = t • matrixOperator X :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)).toAlgEquiv.toAlgHom.map_smul_of_tower t X

/-- The existing word-flow compiler is already an encoded zero-auxiliary
clean program. Its comparison phase can be chosen as one. -/
def wordFamily (w : SignedWord G n) (hnear : operatorNorm (evaluateSigned w-1) ≤ 1/2)
    (hmem : matrixLog (evaluateSigned w) ∈
      matrixFlowLieSubalgebra (commutatorClosure (nativeMatrixMonoid G n))
        (commutatorClosure_closed (nativeMatrixMonoid G n))) :
    Family G (matrixOperator (matrixLog (evaluateSigned w))) 1 where
  output := zeroAuxOutput ∘ NativeEffectiveWordFlowControl.flowCircuitOutput w
  bitPolyTime := bitPolyTime_zeroAuxOutput.comp
    (NativeEffectiveWordFlowControl.bitPolyTime_flowCircuitOutput w)
  correct := by
    intro accuracy timeClock z ht
    obtain ⟨c,hc,he⟩ :=
      NativeEffectiveWordFlowControl.flowCircuitOutput_correct w hnear hmem accuracy timeClock z ht
    refine ⟨ofCircuit c, ?_, 1,norm_one,?_⟩
    · simp only [Function.comp_apply,hc,zeroAuxOutput_encoded]
    · rw [ofCircuit_operator,one_smul,
        ← matrixOperator_real_smul,← matrixOperator_exp,
        ← map_sub (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n))]
      exact he

def scaleRequest (s : ℤ) (exponent : ℕ) (bits : Binary) : Binary :=
  request (clockField bits) (leftField bits ++ List.replicate exponent true)
    (multiplyFunctions rightField (fun _ => integerCodec.put s) bits)

theorem bitPolyTime_scaleRequest (s : ℤ) (exponent : ℕ) :
    BitPolyTime (scaleRequest s exponent) :=
  bitPolyTime_pack bitPolyTime_clockField
    (bitPolyTime_pack (bitPolyTime_leftField.append (bitPolyTime_const _))
      (bitPolyTime_multiplyFunctions bitPolyTime_rightField (bitPolyTime_const _)))

theorem scaleRequest_encoded (s : ℤ) (exponent : ℕ) (accuracy timeClock : Binary) (z : ℤ) :
    scaleRequest s exponent (request accuracy timeClock (integerCodec.put z)) =
      request accuracy (timeClock ++ List.replicate exponent true) (integerCodec.put (z*s)) := by
  simp only [scaleRequest,BinaryNativeWordFlow.flowRequest,clockField,leftField,rightField,
    multiplyFunctions_formula,firstPayload_pack,secondPayload_pack,partsValue_integerCodec_put]

theorem fixedValue_mul_exponent (z s : ℤ) (m e : ℕ) :
    fixedValue (z*s) (m+e) = fixedValue z m * fixedValue s e := by
  simp only [fixedValue,Int.cast_mul,pow_add]
  ring

/-- An exact fixed dyadic rescaling preserves both the native word and its
endpoint labels. The time program scales the numerator and adds exponents. -/
def Family.scale {A : Operator (Bits n)} {T : ℝ} (s : ℤ) (exponent : ℕ)
    (f : Family G A (|fixedValue s exponent| * T)) :
    Family G (fixedValue s exponent • A) T where
  output := f.output ∘ scaleRequest s exponent
  bitPolyTime := f.bitPolyTime.comp (bitPolyTime_scaleRequest s exponent)
  correct := by
    intro accuracy timeClock z ht
    let clock := timeClock ++ List.replicate exponent true
    have hvalue : fixedValue (z*s) clock.length = fixedValue z timeClock.length * fixedValue s exponent := by
      simpa only [clock,List.length_append,List.length_replicate] using
        fixedValue_mul_exponent z s timeClock.length exponent
    have htime : |fixedValue (z*s) clock.length| ≤ |fixedValue s exponent| * T := by
      rw [hvalue,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    obtain ⟨u,hu,he⟩ := f.correct accuracy clock (z*s) htime
    refine ⟨u,?_,?_⟩
    · simpa only [Function.comp_apply,scaleRequest_encoded,clock] using hu
    · rw [hvalue,← smul_smul] at he
      exact he

theorem Generator.scale {A : Operator (Bits n)} (h : Generator G A) (s : ℤ) (exponent : ℕ) :
    Generator G (fixedValue s exponent • A) := by
  refine ⟨real_smul_skewAdjoint A h.1 _, ?_⟩
  intro T hT
  obtain ⟨f⟩ := h.2 (|fixedValue s exponent| * T) (by positivity)
  exact ⟨f.scale s exponent⟩

end
end AdditiveDichotomyRebuild.NativeEffectiveCleanControl
