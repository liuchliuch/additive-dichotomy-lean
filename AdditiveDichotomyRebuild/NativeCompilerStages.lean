import AdditiveDichotomyRebuild.NativeCompilerAccuracy
import AdditiveDichotomyRebuild.NativeCompilerNodePrecision
import AdditiveDichotomyRebuild.NativeCompilerOutput
import AdditiveDichotomyRebuild.BinaryBranchingRecursionMachine
import AdditiveDichotomyRebuild.NativeFlowWordCorrection
import AdditiveDichotomyRebuild.BinaryNativeFiniteWordNet
import AdditiveDichotomyRebuild.NativeSignedWordResidualLog
import AdditiveDichotomyRebuild.NativePerfectCorrectionFactors

/-! The three stages of the native signed word compiler. -/
namespace AdditiveDichotomyRebuild.NativeCompilerStages
open GateSemantics ComputationalBitModel PositiveWordSubstitution PositiveNativeWordCodec
open NativeRestrictedWordNet NativeFlowWordBracketPreprocessing NativeCompilerAccuracy
open BinaryBranchingRecursion NativeCompilerClocks NativeLocalMatrixLog
open BinaryFixedComplexMatrix BinaryFiniteAlgebraicMatrixLog
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open FixedMatrixLogPrecision (δ)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

variable {G : GateLibrary} {n : ℕ} {H : Submonoid (QubitMatrix n)}
  {hclosed : IsClosed (H : Set (QubitMatrix n))}

abbrev dimension (n : ℕ) := Fintype.card (Bits n)

structure Configuration (G : GateLibrary) (n : ℕ) (H : Submonoid (QubitMatrix n))
    (hclosed : IsClosed (H : Set (QubitMatrix n))) where
  flow : FlowPreprocessing G n H hclosed
  unitary_mem : (H : Set (QubitMatrix n)) ⊆ unitary (QubitMatrix n)
  star_mem : ∀ U ∈ H, U.conjTranspose ∈ H
  dense : (H : Set (QubitMatrix n)) ⊆ closure (restrictedValues G n H)

variable (p : Configuration G n H hclosed)

def accuracySchedule : Schedule (NativeFlowWordCorrection.constant p.flow)
    (NativeFlowWordCorrection.radius p.unitary_mem p.star_mem p.flow) :=
  schedule _ _ (NativeFlowWordCorrection.constant_nonneg p.flow)
    (NativeFlowWordCorrection.radius_pos p.unitary_mem p.star_mem p.flow)

def startBits : ℕ := (accuracySchedule p).start
def startingError : ℝ := δ (startBits p)
theorem startingError_pos : 0 < startingError p := delta_pos _

attribute [local irreducible] startingError startBits

open BinaryNativeFiniteWordNet (sourceNet inputTolerance inputTolerance_pos minimumPrecision netOutput bitPolyTime_netOutput)

def initialNet := sourceNet G n H hclosed p.unitary_mem p.dense (startingError p) (startingError_pos p)

def precisionSufficient (C : ℕ) : Prop := ∀ q ≥ C,
  startBits p + 1 ≤ q ∧ 5 ≤ q ∧
  minimumPrecision n (startingError p) (startingError_pos p) ≤ q ∧
  δ q + 2*(dimension n : ℝ)^2*δ (q+2) ≤ inputTolerance n (startingError p) ∧
  (9*NativeFlowWordCorrection.gramBound p.flow) * δ (16*q) ≤
    δ (2*(4*q+BinaryNativeWordFlow.flowGuard (dimension n)+16)+4)

theorem exists_precisionSufficient : ∃ C, precisionSufficient p C := by
  obtain ⟨a, ha⟩ := exists_delta_le (inputTolerance n (startingError p)/2)
    (half_pos (inputTolerance_pos n _ (startingError_pos p)))
  obtain ⟨b, hb⟩ := exists_delta_le
    (inputTolerance n (startingError p)/(4*(dimension n : ℝ)^2+2))
    (div_pos (inputTolerance_pos n _ (startingError_pos p)) (by positivity))
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt (9*NativeFlowWordCorrection.gramBound p.flow)
    (by norm_num : (1:ℝ)<2)
  let g := BinaryNativeWordFlow.flowGuard (dimension n)+16
  refine ⟨startBits p+1+5+minimumPrecision n _ (startingError_pos p)+a+b+2*g+4+c, ?_⟩
  intro q hq
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · have ha' := (NativeWordCoordinateComputation.delta_mono _ _ (show a ≤ q by omega)).trans ha
    have hb' := (NativeWordCoordinateComputation.delta_mono _ _ (show b ≤ q+2 by omega)).trans hb
    have hmul := (le_div_iff₀ (by positivity : (0:ℝ)<4*(dimension n:ℝ)^2+2)).1 hb'
    have hd := NativeWordCoordinateComputation.delta_nonneg (q+2)
    nlinarith
  · change (9*NativeFlowWordCorrection.gramBound p.flow) * δ (16*q) ≤ δ (2*(4*q+g)+4)
    exact parent_coefficient_error hc.le (by omega)

def precisionBase : ℕ := Classical.choose (exists_precisionSufficient p)
theorem precisionBase_spec : precisionSufficient p (precisionBase p) :=
  Classical.choose_spec (exists_precisionSufficient p)

attribute [local irreducible] precisionBase NativeCompilerClocks.nodePrecisionClock
  NativeSignedWordResidualLog.outputClock NativeSignedWordResidualLog.outputMatrix
  NativePerfectCorrectionFactors.factorClock NativePerfectCorrectionFactors.leftFactorProgram
  NativePerfectCorrectionFactors.rightFactorProgram

def precision (context depth : Binary) : Binary := nodePrecisionClock (precisionBase p) (pack context depth)

theorem bitPolyTime_precision {f g : Binary → Binary} (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (fun bits => precision p (f bits) (g bits)) :=
  (bitPolyTime_nodePrecisionClock _).comp (bitPolyTime_pack hf hg)

def targetValue (n : ℕ) (target : Binary) : QubitMatrix n :=
  unindexedValue (Bits n) (rawMatrix (dimension n) (secondPayload target)) (firstPayload target).length

def baseClock (bits : Binary) : Binary := precision p (firstPayload bits) []

theorem bitPolyTime_baseClock : BitPolyTime (baseClock p) :=
  bitPolyTime_precision p bitPolyTime_firstPayload (bitPolyTime_const [])

def baseInput (bits : Binary) : Binary :=
  let target := secondPayload bits
  pack (baseClock p bits) (rescaleOutput (dimension n)
    (BinaryFixedComplexMatrix.request (baseClock p bits ++ [false,false])
      (firstPayload target) (secondPayload target)))

theorem bitPolyTime_baseInput : BitPolyTime (baseInput p) :=
  bitPolyTime_pack (bitPolyTime_baseClock p)
    ((bitPolyTime_rescaleOutput _).comp (bitPolyTime_pack
      ((bitPolyTime_baseClock p).append (bitPolyTime_const [false,false]))
      (bitPolyTime_pack (bitPolyTime_firstPayload.comp bitPolyTime_secondPayload)
        (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload))))

def base : Binary → Binary :=
  netOutput G n H hclosed p.unitary_mem p.dense (startingError p) (startingError_pos p) ∘ baseInput p

theorem bitPolyTime_base : BitPolyTime (base p) :=
  (bitPolyTime_netOutput G n H hclosed p.unitary_mem p.dense _ _).comp (bitPolyTime_baseInput p)

def childDepth (bits : Binary) : Binary := firstPayload (secondPayload bits)
def childTargetInput (bits : Binary) : Binary := firstPayload (secondPayload (secondPayload bits))
def firstResult (bits : Binary) : Binary := secondPayload (secondPayload (secondPayload bits))

theorem bitPolyTime_childDepth : BitPolyTime childDepth := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_childTargetInput : BitPolyTime childTargetInput :=
  bitPolyTime_firstPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)
theorem bitPolyTime_firstResult : BitPolyTime firstResult :=
  bitPolyTime_secondPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)

def residualInput (bits : Binary) : Binary :=
  NativeSignedWordResidualLog.request (precision p (firstPayload bits) (false :: childDepth bits))
    (firstPayload (childTargetInput bits)) (secondPayload (childTargetInput bits)) (firstResult bits)

theorem bitPolyTime_residualInput : BitPolyTime (residualInput p) := by
  unfold residualInput NativeSignedWordResidualLog.request
  apply bitPolyTime_pack
  · exact bitPolyTime_precision p bitPolyTime_firstPayload
      ((bitPolyTime_const [false]).append bitPolyTime_childDepth)
  · exact bitPolyTime_pack (bitPolyTime_firstPayload.comp bitPolyTime_childTargetInput)
      (bitPolyTime_pack (bitPolyTime_secondPayload.comp bitPolyTime_childTargetInput) bitPolyTime_firstResult)

def factorInput (bits : Binary) : Binary :=
  NativeWordCoordinateComputation.request (precision p (firstPayload bits) (childDepth bits))
    (NativeSignedWordResidualLog.outputClock G n (residualInput p bits))
    (NativeSignedWordResidualLog.outputMatrix G n (residualInput p bits))

theorem bitPolyTime_factorInput : BitPolyTime (factorInput p) :=
  bitPolyTime_pack (bitPolyTime_precision p bitPolyTime_firstPayload bitPolyTime_childDepth)
    (bitPolyTime_pack ((NativeSignedWordResidualLog.bitPolyTime_outputClock G n).comp (bitPolyTime_residualInput p))
      ((NativeSignedWordResidualLog.bitPolyTime_outputMatrix G n).comp (bitPolyTime_residualInput p)))

def factorProgram (i : Fin (p.flow.size+p.flow.size)) : Binary → Binary :=
  Fin.addCases (NativePerfectCorrectionFactors.leftFactorProgram p.flow.toPreprocessing)
    (NativePerfectCorrectionFactors.rightFactorProgram p.flow.toPreprocessing) i

theorem bitPolyTime_factorProgram (i : Fin (p.flow.size+p.flow.size)) :
    BitPolyTime (factorProgram p i) := by
  refine Fin.addCases (motive := fun j => BitPolyTime (factorProgram p j)) ?_ ?_ i <;> intro j
  · simpa only [factorProgram, Fin.addCases_left] using
      NativePerfectCorrectionFactors.bitPolyTime_leftFactorProgram p.flow.toPreprocessing j
  · simpa only [factorProgram, Fin.addCases_right] using
      NativePerfectCorrectionFactors.bitPolyTime_rightFactorProgram p.flow.toPreprocessing j

def child (i : Fin (p.flow.size+p.flow.size)) (bits : Binary) : Binary :=
  pack (NativePerfectCorrectionFactors.factorClock n (factorInput p bits))
    (factorProgram p i (factorInput p bits))

theorem bitPolyTime_child (i : Fin (p.flow.size+p.flow.size)) : BitPolyTime (child p i) :=
  bitPolyTime_pack ((NativePerfectCorrectionFactors.bitPolyTime_factorClock n).comp (bitPolyTime_factorInput p))
    ((bitPolyTime_factorProgram p i).comp (bitPolyTime_factorInput p))

def calls : Calls (p.flow.size+p.flow.size) where
  base := base p
  child := child p
  finish := NativeCompilerOutput.finish G n p.flow.size

theorem bitPolyTime_calls : (calls p).BitPolyTime :=
  ⟨bitPolyTime_base p, bitPolyTime_child p, NativeCompilerOutput.bitPolyTime_finish G n _⟩

end
end AdditiveDichotomyRebuild.NativeCompilerStages
