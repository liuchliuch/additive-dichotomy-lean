import AdditiveDichotomyRebuild.BinaryAlgebraicBasisSamplingEncoding

/-! Actual bounded-coin sampling of the input and output basis coordinates
in the algebraic monomial frame, with total-variation bounds for its output. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicBasisSampling
open GateSemantics ComputationalBitModel CommonUnaryFrame
open NativeFrameTowerTransport MonomialCircuitEstimator
open BinaryProductBernoulliSampler DyadicSamplingApproximation
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryFiniteLocalPermutationCircuit
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def basisAlgorithm (V : UnaryFrame) (hV : AlgebraicFrame V) : RandomizedBitAlgorithm :=
  tableAlgorithm (basisTable V hV)

/-- The physical index request selects the correct one of the two fixed
probabilities independently at each original wire. -/
theorem basisAlgorithm_tv_le (V : UnaryFrame) (hV : AlgebraicFrame V)
    {n : ℕ} (x : Bits n) :
    (outputLaw ((basisAlgorithm V hV).coins.eval
        (indexStream (basisTable V hV) (basisIndices V hV x)).length)
      (fun seed => readWires n ((basisAlgorithm V hV).output
        (indexStream (basisTable V hV) (basisIndices V hV x)) seed))).tv
      (basisLaw V hV x) ≤
        (n : ℝ) * (2 : ℝ)^(-((indexStream (basisTable V hV) (basisIndices V hV x)).length : ℤ)) := by
  rw [basisLaw_eq_table_product]
  exact tableAlgorithm_outputLaw_tv_le (basisTable V hV) n (basisIndices V hV x)

/-- Request format: precision clock, original encoded instance, random
word. The two endpoint selectors are the actual original instance fields. -/
def clockSampleOutput (V : UnaryFrame) (hV : AlgebraicFrame V) (outputSide : Bool)
    (bits : Binary) : Binary :=
  samplerOutput (tableKernel (basisTable V hV))
    (pack (firstPayload bits)
      (pack (instanceIndexStream outputSide (firstPayload (secondPayload bits)))
        (secondPayload (secondPayload bits))))

theorem bitPolyTime_clockSampleOutput (V : UnaryFrame) (hV : AlgebraicFrame V)
    (outputSide : Bool) : BitPolyTime (clockSampleOutput V hV outputSide) := by
  have hi := (bitPolyTime_instanceIndexStream outputSide).comp
    (bitPolyTime_firstPayload.comp bitPolyTime_secondPayload)
  have hr := bitPolyTime_firstPayload.pair
    (hi.pair (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload))
  unfold clockSampleOutput
  simpa only [Function.comp_def,pack,binaryCodec] using
    (bitPolyTime_samplerOutput (bitPolyTime_tableKernel (basisTable V hV))).comp hr

/-- Literal output of the same certified physical sampler on an original
instance. The random word consists of exactly one consecutive block per wire. -/
theorem clockSampleOutput_encoded (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (outputSide : Bool) (i : Instance S) (clock : Binary)
    (seed : Seed (i.width * (clock.length + 1))) :
    clockSampleOutput V hV outputSide
      (pack clock (pack (encodeInstance i) (seedBits seed))) =
      List.ofFn (canonicalTableOutput (basisTable V hV) clock i.width
        (basisIndices V hV (if outputSide then i.output else i.input)) seed) := by
  simp only [clockSampleOutput,firstPayload_pack,secondPayload_pack,
    instanceIndexStream_encoded V hV]
  unfold canonicalTableOutput
  have h := samplerOutput_table_seedBank (basisTable V hV) clock [] i.width seed
    (basisIndices V hV (if outputSide then i.output else i.input))
  rw [List.append_nil] at h
  exact h

def instanceSampleLaw (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (outputSide : Bool) (i : Instance S) (clock : Binary) :
    FiniteLaw (Fin i.width → Bool) :=
  outputLaw (i.width * (clock.length + 1)) (fun seed => readWires i.width
    (clockSampleOutput V hV outputSide
      (pack clock (pack (encodeInstance i) (seedBits seed)))))

/-- The bound concerns the actual machine's random-bit output law and the
exact squared coordinate mass of V†|input⟩ or V†|output⟩. -/
theorem instanceSampleLaw_tv_le (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (outputSide : Bool) (i : Instance S) (clock : Binary) :
    (instanceSampleLaw V hV outputSide i clock).tv
      (basisLaw V hV (if outputSide then i.output else i.input)) ≤
        (i.width : ℝ) * (2 : ℝ)^(-(clock.length : ℤ)) := by
  have ho : (fun seed : Seed (i.width * (clock.length + 1)) =>
      readWires i.width (clockSampleOutput V hV outputSide
        (pack clock (pack (encodeInstance i) (seedBits seed))))) =
      canonicalTableOutput (basisTable V hV) clock i.width
        (basisIndices V hV (if outputSide then i.output else i.input)) := by
    funext seed
    rw [clockSampleOutput_encoded,readWires_ofFn]
  rw [instanceSampleLaw,ho,basisLaw_eq_table_product]
  exact canonicalTableOutput_tv_le (basisTable V hV) clock i.width
    (basisIndices V hV (if outputSide then i.output else i.input))

/-- Both source endpoints use the same algebraic table and certified
sampler; no probability table is supplied as an additional hypothesis. -/
def BasisSamplingCorrect (V : UnaryFrame) (hV : AlgebraicFrame V) : Prop :=
  (∀ outputSide, BitPolyTime (clockSampleOutput V hV outputSide)) ∧
    ∀ (S : Signature) (outputSide : Bool) (i : Instance S) (clock : Binary),
      (instanceSampleLaw V hV outputSide i clock).tv
        (basisLaw V hV (if outputSide then i.output else i.input)) ≤
          (i.width : ℝ) * (2 : ℝ)^(-(clock.length : ℤ))

theorem basisSamplingCorrect (V : UnaryFrame) (hV : AlgebraicFrame V) :
    BasisSamplingCorrect V hV :=
  ⟨bitPolyTime_clockSampleOutput V hV,fun _ => instanceSampleLaw_tv_le V hV⟩

/-- Original common monomiality automatically supplies the algebraic
frame, actual endpoint probability table and both certified basis samplers. -/
theorem monomial_condition_gives_basis_sampling (G : GateLibrary)
    (hG : SatisfiesMonomialCondition G) :
    ∃ V : UnaryFrame, ∃ hV : AlgebraicFrame V,
      (∀ g, IsMonomialUnitary (inFrame V (G.matrix g))) ∧ BasisSamplingCorrect V hV := by
  obtain ⟨V,hV,hmon⟩ := NativeAlgebraicMonomialFrame.exists_algebraic_monomial_frame G hG
  exact ⟨V,hV,hmon,basisSamplingCorrect V hV⟩

end
end AdditiveDichotomyRebuild.BinaryAlgebraicBasisSampling
