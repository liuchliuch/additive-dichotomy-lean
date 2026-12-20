import AdditiveDichotomyRebuild.BinaryCliffordEstimatorMachineClocks
import AdditiveDichotomyRebuild.BinaryCliffordEstimatorObservation
import AdditiveDichotomyRebuild.BinaryCliffordMixtureSamplerMachine
import AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimatorAlgorithm
import AdditiveDichotomyRebuild.BinaryDyadicModulus

/-! A complete actual Clifford estimator program. Each independent seed
block drives the fair-coin mixture, the exact configuration traversal and
the finite-precision observation. Their actual mean is followed by the
existing dyadic modulus machine. All clocks are derived from the original
physical estimation request, before random bits are attached. -/
namespace AdditiveDichotomyRebuild.BinaryCliffordEstimator
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport CliffordCircuitEstimator
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryEmpiricalMeanEstimator (meanBankRequest sampledMeanOutput)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def mixtureSample (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (bits : Binary) : Binary :=
  BinaryCliffordMixtureSampler.mixtureOutput G V h hV
    (pack (firstPayload (firstPayload bits))
      (pack (secondPayload (firstPayload bits)) (secondPayload bits)))

theorem bitPolyTime_mixtureSample (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) : BitPolyTime (mixtureSample G V h hV) := by
  have hi := (bitPolyTime_firstPayload.comp bitPolyTime_firstPayload).pair
    ((bitPolyTime_secondPayload.comp bitPolyTime_firstPayload).pair bitPolyTime_secondPayload)
  unfold mixtureSample
  simpa only [Function.comp_def,pack,binaryCodec] using
    (BinaryCliffordMixtureSampler.bitPolyTime_mixtureOutput G V h hV).comp hi

/-- The retained configuration has the format `pack clock description`.
The observed sample is printed in the empirical-mean machine's actual codec. -/
def singleSample (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (bits : Binary) : Binary :=
  observationOutput G V h hV
    (request (firstPayload (firstPayload bits))
      (secondPayload (firstPayload bits)) (mixtureSample G V h hV bits))

theorem bitPolyTime_singleSample (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) : BitPolyTime (singleSample G V h hV) := by
  have hi := (bitPolyTime_firstPayload.comp bitPolyTime_firstPayload).pair
    ((bitPolyTime_secondPayload.comp bitPolyTime_firstPayload).pair (bitPolyTime_mixtureSample G V h hV))
  unfold singleSample request
  simpa only [Function.comp_def,pack,binaryCodec] using
    (bitPolyTime_observationOutput G V h hV).comp hi

def meanInput (bits : Binary) : Binary :=
  meanBankRequest (meanClock (firstPayload bits)) (config (firstPayload bits))
    (widthClock (firstPayload bits)) (countClock (firstPayload bits)) (secondPayload bits)

theorem bitPolyTime_meanInput : BitPolyTime meanInput := by
  unfold meanInput meanBankRequest
  simpa only [Function.comp_def,pack,binaryCodec] using
    (bitPolyTime_meanClock.comp bitPolyTime_firstPayload).pair
      ((bitPolyTime_config.comp bitPolyTime_firstPayload).pair
        ((bitPolyTime_widthClock.comp bitPolyTime_firstPayload).pair
          ((bitPolyTime_countClock.comp bitPolyTime_firstPayload).pair bitPolyTime_secondPayload)))

def meanOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) : Binary → Binary :=
  sampledMeanOutput (singleSample G V h hV) ∘ meanInput

theorem bitPolyTime_meanOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) : BitPolyTime (meanOutput G V h hV) :=
  (BinaryEmpiricalMeanEstimator.bitPolyTime_sampledMeanOutput (bitPolyTime_singleSample G V h hV)).comp
    bitPolyTime_meanInput

def modulusInput (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (bits : Binary) : Binary :=
  meanOutput G V h hV bits ++ block (meanClock (firstPayload bits))

theorem bitPolyTime_modulusInput (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) : BitPolyTime (modulusInput G V h hV) :=
  (bitPolyTime_meanOutput G V h hV).append
    (BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_meanClock.comp bitPolyTime_firstPayload))

def output (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) : Binary → Binary :=
  BinaryDyadicModulus.outputNorm ∘ modulusInput G V h hV

/-- A single actual finite bit program runs in polynomial time on every
raw input, including malformed requests and insufficient seed words. -/
theorem bitPolyTime_output (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) : BitPolyTime (output G V h hV) :=
  BinaryDyadicModulus.bitPolyTime_outputNorm.comp (bitPolyTime_modulusInput G V h hV)

attribute [local irreducible] output

/-- The random budget is one fixed polynomial in the original request
length. Every bit used by all repetitions is charged to that budget. -/
def algorithm (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) : RandomizedBitAlgorithm := by
  let M := Classical.choose (bitPolyTime_output G V h hV)
  let q := Classical.choose (Classical.choose_spec (bitPolyTime_output G V h hV))
  have hM : ∀ bits, Nonempty (M.OutputsWithin bits (output G V h hV bits)
      (q.eval bits.length)) :=
    Classical.choose_spec (Classical.choose_spec (bitPolyTime_output G V h hV))
  refine
    { machine := M
      time := q.comp (2*Polynomial.X+2*coinPolynomial+2)
      coins := coinPolynomial
      output := fun request seed => output G V h hV (pack request (seedBits seed))
      runs := ?_ }
  intro request seed
  have hh := hM (pack request (seedBits seed))
  have hlen : (pack request (seedBits seed)).length =
      2*request.length+2*coinPolynomial.eval request.length+2 := by
    simp only [pack,List.length_append,length_block,seedBits,List.length_ofFn]
    omega
  rw [hlen] at hh
  simpa only [Codec.pair,binaryCodec,pack,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X] using hh

@[simp] theorem algorithm_coins (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) : (algorithm G V h hV).coins = coinPolynomial := rfl

@[simp] theorem algorithm_output (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (req : Binary)
    (seed : Seed ((algorithm G V h hV).coins.eval req.length)) :
    (algorithm G V h hV).output req seed = output G V h hV (pack req (seedBits seed)) := rfl

@[simp] theorem meanInput_pack (req random : Binary) :
    meanInput (pack req random) = meanBankRequest (meanClock req) (config req)
      (widthClock req) (countClock req) random := by
  simp only [meanInput,firstPayload_pack,secondPayload_pack]

end
end AdditiveDichotomyRebuild.BinaryCliffordEstimator
