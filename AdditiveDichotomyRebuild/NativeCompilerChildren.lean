import AdditiveDichotomyRebuild.NativeCompilerBaseCorrectness

/-! Each numerical child represents a correction factor in the original
closed subgroup. The parent precision pays for both the residual logarithm
and the square-root sensitivity of the correction time. -/
namespace AdditiveDichotomyRebuild.NativeCompilerChildren
open GateSemantics ComputationalBitModel PositiveWordSubstitution PositiveNativeWordCodec
open NativeCompilerStages NativeCompilerAccuracy
open NativeLocalMatrixLog BinaryBranchingRecursion BinaryFixedComplexMatrix
open BinaryFiniteAlgebraicMatrixLog NativeWordCoordinateComputation
open NativePerfectCorrectionFactors NativePerfectCorrectionTimes
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open CommutatorRefinementSchedule
open FixedMatrixLogPrecision (δ coefficientExponent)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {G : GateLibrary} {n : ℕ} {H : Submonoid (QubitMatrix n)}
  {hclosed : IsClosed (H : Set (QubitMatrix n))}
variable (p : Configuration G n H hclosed)

def childSource (U : QubitMatrix n) (w : SignedWord G n)
    (i : Fin (p.flow.size+p.flow.size)) : QubitMatrix n :=
  let X := matrixLog (NativeFlowWordCorrection.residual U w)
  Fin.addCases (NativeFlowWordCorrection.leftFactor p.flow X)
    (NativeFlowWordCorrection.rightFactor p.flow X) i

@[simp] theorem childSource_left (U : QubitMatrix n) (w : SignedWord G n)
    (i : Fin p.flow.size) :
    childSource p U w (Fin.castAdd p.flow.size i) =
      NativeFlowWordCorrection.leftFactor p.flow
        (matrixLog (NativeFlowWordCorrection.residual U w)) i := by
  simp only [childSource,Fin.addCases_left]

@[simp] theorem childSource_right (U : QubitMatrix n) (w : SignedWord G n)
    (i : Fin p.flow.size) :
    childSource p U w (Fin.natAdd p.flow.size i) =
      NativeFlowWordCorrection.rightFactor p.flow
        (matrixLog (NativeFlowWordCorrection.residual U w)) i := by
  simp only [childSource,Fin.addCases_right]

theorem childSource_mem (U : QubitMatrix n) (w : SignedWord G n)
    (i : Fin (p.flow.size+p.flow.size)) : childSource p U w i ∈ H := by
  refine Fin.addCases (motive := fun j => childSource p U w j ∈ H) ?_ ?_ i
  · intro j
    simpa only [childSource_left] using
      NativeFlowWordCorrection.leftFactor_mem p.flow
        (matrixLog (NativeFlowWordCorrection.residual U w)) j
  · intro j
    simpa only [childSource_right] using
      NativeFlowWordCorrection.rightFactor_mem p.flow
        (matrixLog (NativeFlowWordCorrection.residual U w)) j

@[simp] theorem residualInput_request (ctx depth target first : Binary) :
    residualInput p (childRequest ctx depth target first) =
      NativeSignedWordResidualLog.request (precision p ctx (false :: depth))
        (firstPayload target) (secondPayload target) first := by
  simp only [residualInput,childRequest,childDepth,childTargetInput,firstResult,
    firstPayload_pack,secondPayload_pack]

@[simp] theorem factorInput_accuracy (ctx depth target first : Binary) :
    accuracyClock (factorInput p (childRequest ctx depth target first)) =
      precision p ctx depth := by
  simp only [factorInput,childRequest,childDepth,NativeWordCoordinateComputation.request,
    accuracyClock,firstPayload_pack,secondPayload_pack]

theorem child_clock_length (ctx depth target first : Binary) (i : Fin (p.flow.size+p.flow.size)) :
    (firstPayload (child p i (childRequest ctx depth target first))).length =
      12*(precision p ctx depth).length+3*BinaryNativeWordFlow.flowGuard (dimension n)+
        coefficientExponent (dimension n)+60 := by
  rw [child,firstPayload_pack,factorClock_length,factorInput_accuracy]

theorem parent_precision_ratio (ctx depth : Binary)
    (hdepth : (false :: depth).length ≤ refinementDepth ctx.length) :
    (precision p ctx (false :: depth)).length = 16*(precision p ctx depth).length := by
  have hd : depth.length ≤ refinementDepth ctx.length := by
    simp only [List.length_cons] at hdepth
    omega
  rw [precision_length_of_le p ctx (false :: depth) hdepth,
    precision_length_of_le p ctx depth hd,List.length_cons,pow_succ]
  ring

private theorem factorInput_logValue (bits : Binary) :
    originalX (n := n) (factorInput p bits) =
      unindexedValue (Bits n) (NativeSignedWordResidualLog.outputData G n (residualInput p bits))
        (NativeSignedWordResidualLog.outputClock G n (residualInput p bits)).length := by
  simp only [originalX,factorInput,NativeWordCoordinateComputation.request,inputClock,inputWord,
    firstPayload_pack,secondPayload_pack,NativeSignedWordResidualLog.outputMatrix_encoded,rawMatrix_put]

private theorem factorProgram_correct (ctx depth target first : Binary)
    (U : QubitMatrix n) (w : SignedWord G n)
    (hsmall : ∀ j, |NativeFlowWordCorrection.coordinate p.flow
      (matrixLog (NativeFlowWordCorrection.residual U w)) j| ≤ 1)
    (hcoeff : ∀ j, |coefficientSource p.flow.toPreprocessing j
      (factorInput p (childRequest ctx depth target first))-
      NativeFlowWordCorrection.coordinate p.flow
        (matrixLog (NativeFlowWordCorrection.residual U w)) j| ≤
      δ (2*(coefficientClock n (factorInput p (childRequest ctx depth target first))).length+4))
    (i : Fin (p.flow.size+p.flow.size)) :
    let bits := factorInput p (childRequest ctx depth target first)
    ∃ A : Data (dimension n), factorProgram p i bits = (matrixCodec (dimension n)).put A ∧
      operatorNorm (unindexedValue (Bits n) A (factorClock n bits).length-childSource p U w i) ≤
        δ (precision p ctx depth).length := by
  let bits := factorInput p (childRequest ctx depth target first)
  let X := matrixLog (NativeFlowWordCorrection.residual U w)
  have hacc : accuracyClock bits = precision p ctx depth := factorInput_accuracy p ctx depth target first
  refine Fin.addCases (motive := fun j =>
    ∃ A : Data (dimension n), factorProgram p j bits = (matrixCodec (dimension n)).put A ∧
      operatorNorm (unindexedValue (Bits n) A (factorClock n bits).length-childSource p U w j) ≤
        δ (precision p ctx depth).length) ?_ ?_ i
  · intro j
    simpa only [factorProgram,Fin.addCases_left,childSource_left,NativeFlowWordCorrection.leftFactor,
      NativeFlowWordCorrection.leftLog,hacc] using
      (leftFactorProgram_correct_of_coefficient_error p.flow.toPreprocessing j bits
        (NativeFlowWordCorrection.coordinate p.flow X j) (hsmall j) (hcoeff j))
  · intro j
    simpa only [factorProgram,Fin.addCases_right,childSource_right,NativeFlowWordCorrection.rightFactor,
      NativeFlowWordCorrection.rightLog,hacc] using
      (rightFactorProgram_correct_of_coefficient_error p.flow.toPreprocessing j bits
        (NativeFlowWordCorrection.coordinate p.flow X j) (hsmall j) (hcoeff j))

theorem child_correct (ctx depth target : Binary)
    (U : QubitMatrix n) (hU : U ∈ H) (w : SignedWord G n) (hw : evaluateSigned w ∈ H)
    (hwordErr : operatorNorm (evaluateSigned w-U) ≤ 2*δ (startBits p+depth.length))
    (htarget : operatorNorm (targetValue n target-U) ≤ δ (precision p ctx (false :: depth)).length)
    (hdepth : (false :: depth).length ≤ refinementDepth ctx.length)
    (i : Fin (p.flow.size+p.flow.size)) :
    let req := childRequest ctx depth target (encodeSignedWord w)
    ∃ A : Data (dimension n),
      child p i req = pack (factorClock n (factorInput p req)) ((matrixCodec (dimension n)).put A) ∧
      operatorNorm (targetValue n (child p i req)-childSource p U w i) ≤
        δ (precision p ctx depth).length := by
  let req := childRequest ctx depth target (encodeSignedWord w)
  let X := matrixLog (NativeFlowWordCorrection.residual U w)
  let logBits := residualInput p req
  let factorBits := factorInput p req
  let q := (precision p ctx depth).length
  let qParent := (precision p ctx (false :: depth)).length
  change operatorNorm (targetValue n target-U) ≤ δ qParent at htarget
  have hq := precisionBase_spec p q (precision_ge_base p ctx depth)
  have hqParent := precisionBase_spec p qParent (precision_ge_base p ctx (false :: depth))
  have hparent : qParent = 16*q := parent_precision_ratio p ctx depth hdepth
  have hr : 2*δ (startBits p+depth.length) ≤
      NativeFlowWordCorrection.radius p.unitary_mem p.star_mem p.flow :=
    twice_error_le_radius (accuracySchedule p) depth.length
  have hnear : operatorNorm (U*(evaluateSigned w).conjTranspose-1) ≤ 1/2 :=
    (NativeFlowWordCorrection.residual_log_data p.unitary_mem p.star_mem p.flow U w hU hw hr
      (by simpa only [operatorNorm_eq] using hwordErr)).2.1
  have hsmall (j : Fin p.flow.size) : |NativeFlowWordCorrection.coordinate p.flow X j| ≤ 1 :=
    (NativeFlowWordCorrection.residual_coefficients_small p.unitary_mem p.star_mem p.flow U w
      hU hw hr (by simpa only [operatorNorm_eq] using hwordErr) j).trans (by norm_num)
  have hlogTarget : NativeSignedWordResidualLog.targetValue n logBits = targetValue n target := by
    simp only [logBits,req,residualInput_request,NativeSignedWordResidualLog.targetValue_request,targetValue]
  have hlogWord : NativeSignedWordResidualLog.signedWord logBits = encodeSignedWord w := by
    simp only [logBits,req,residualInput_request,NativeSignedWordResidualLog.request,
      NativeSignedWordResidualLog.signedWord,Function.comp_apply,secondPayload_pack]
  have hlogAcc : (NativeSignedWordResidualLog.accuracyClock logBits).length = qParent := by
    simp only [logBits,req,residualInput_request,NativeSignedWordResidualLog.request,
      NativeSignedWordResidualLog.accuracyClock,firstPayload_pack,qParent]
  have htargetSmall : operatorNorm (NativeSignedWordResidualLog.targetValue n logBits-U) ≤ 1/32 := by
    rw [hlogTarget]
    exact htarget.trans ((delta_mono 5 qParent hqParent.2.1).trans_eq (by norm_num [δ]))
  have hlog := NativeSignedWordResidualLog.output_correct_raw logBits w hlogWord U
    (Unitary.mem_iff.mp (p.unitary_mem hU)) hnear htargetSmall
  rw [hlogTarget,hlogAcc] at hlog
  have hlogError : operatorNorm (originalX (n := n) factorBits-X) ≤ 9*δ qParent := by
    dsimp only [factorBits]
    rw [factorInput_logValue]
    exact hlog.trans (by linarith [htarget])
  have hcoeff (j : Fin p.flow.size) : |coefficientSource p.flow.toPreprocessing j factorBits-
      NativeFlowWordCorrection.coordinate p.flow X j| ≤
      δ (2*(coefficientClock n factorBits).length+4) := by
    have h := coefficientSource_error_bound p.flow.toPreprocessing j factorBits X
    change |coefficientSource p.flow.toPreprocessing j factorBits-
      NativeFlowWordCorrection.coordinate p.flow X j| ≤ NativeFlowWordCorrection.gramBound p.flow *
        operatorNorm (originalX (n := n) factorBits-X) at h
    have hbound := mul_le_mul_of_nonneg_left hlogError (NativeFlowWordCorrection.gramBound_pos p.flow).le
    have hguard : (coefficientClock n factorBits).length =
          4*q+BinaryNativeWordFlow.flowGuard (dimension n)+16 := by
      simp only [coefficientClock,BinaryNativeWordFlow.guardClock_length,factorBits,req,
        factorInput_accuracy,q]
    rw [hguard]
    calc
      _ ≤ NativeFlowWordCorrection.gramBound p.flow * operatorNorm (originalX (n := n) factorBits-X) := h
      _ ≤ NativeFlowWordCorrection.gramBound p.flow * (9*δ qParent) := hbound
      _ = (9*NativeFlowWordCorrection.gramBound p.flow)*δ (16*q) := by rw [hparent]; ring
      _ ≤ _ := hq.2.2.2.2
  obtain ⟨A,hA,he⟩ := factorProgram_correct p ctx depth target (encodeSignedWord w)
    U w hsmall hcoeff i
  have hencoded : child p i req = pack (factorClock n factorBits) ((matrixCodec (dimension n)).put A) :=
    congrArg (pack (factorClock n factorBits)) hA
  refine ⟨A,hencoded,?_⟩
  rw [hencoded,targetValue,firstPayload_pack,secondPayload_pack,rawMatrix_put]
  exact he

end
end AdditiveDichotomyRebuild.NativeCompilerChildren
