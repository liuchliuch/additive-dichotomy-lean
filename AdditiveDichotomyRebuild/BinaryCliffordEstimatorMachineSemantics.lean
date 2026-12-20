import AdditiveDichotomyRebuild.BinaryCliffordEstimatorMachine
import AdditiveDichotomyRebuild.BinaryCliffordMixtureSamplerBudget

/-! Exact valid-request execution of the complete Clifford estimator.
Each actual seed block determines a canonical configuration and the printed
observation. The mean and final modulus always decode, including every
outcome in the finite probability space. -/
namespace AdditiveDichotomyRebuild.BinaryCliffordEstimator
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport CliffordCircuitEstimator
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryFiniteLocalPauliCircuit (tupleCode)
open BinaryEmpiricalMeanEstimator (meanBankRequest sampledMeanOutput complexMeanApproximation)
open BinaryAlgebraicComplexApproximation (complexCodec complexValue)
open BinaryProductBernoulliSampler (blockEquiv outputLaw)
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] clock meanClock widthClock countClock baseClock
attribute [local irreducible] singleSample mixtureSample meanOutput output

/-- The configuration genuinely printed by the actual mixture program. -/
def singleConfiguration (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (clock : Binary)
    {total : ℕ} (seed : Seed total) : PauliSamplingCoordinates.Label i.width :=
  BinaryCliffordMixtureSampler.outputConfiguration
    (BinaryCliffordMixtureSampler.mixtureOutput G V h hV
      (pack clock (pack (encodeInstance i) (seedBits seed))))

/-- Enough physical seed bits give exactly the source numerical observable.
All excess seed bits are ignored by the actual component sampler. -/
theorem singleSample_encoded (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (clock : Binary)
    {total : ℕ} (hbudget : (i.width*3)*(clock.length+1)+1 ≤ total) (seed : Seed total) :
    singleSample G V h hV (pack (pack clock (encodeInstance i)) (seedBits seed)) =
      BinaryEmpiricalMeanEstimator.sampleItem
        (CliffordEstimatorNumerator.sampleNumerator G V h hV clock
          i.circuit i.input i.output (singleConfiguration G V h hV i clock seed)) := by
  simp only [singleSample,mixtureSample,firstPayload_pack,secondPayload_pack]
  rw [BinaryCliffordMixtureSampler.mixtureOutput_eq_tuple_of_enoughSeed G V h hV i clock total hbudget seed]
  exact observationOutput_on_instance G V h hV clock i _

/-- The physical request length pays for every wire's fair seed block. -/
theorem singleSeed_budget (G : GateLibrary) (i : Instance (nativeSignature G)) (a s : ℕ) :
    (i.width*3)*((clock (estimationRequest (encodeInstance i) a s)).length+1)+1 ≤
      (widthClock (estimationRequest (encodeInstance i) a s)).length := by
  let req := estimationRequest (encodeInstance i) a s
  have hw : i.width ≤ req.length := by
    have hi := width_le_encoding_length i
    simp only [req,length_estimationRequest]
    omega
  change (i.width*3)*((clock req).length+1)+1 ≤ (widthClock req).length
  rw [clock_length,widthClock_length]
  have hh := Nat.mul_le_mul_right (4*req.length+11) hw
  nlinarith

/-- The actually computed common-precision integer observable for one
physical fair-seed block of the complete estimator. -/
def singleNumerator (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (req : Binary)
    (seed : Seed (widthClock req).length) : ℤ × ℤ :=
  CliffordEstimatorNumerator.sampleNumerator G V h hV (clock req)
    i.circuit i.input i.output (singleConfiguration G V h hV i (clock req) seed)

def meanData (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (req : Binary)
    (seed : Seed ((countClock req).length*(widthClock req).length)) :
    BinaryAlgebraicComplexApproximation.DyadicComplex :=
  complexMeanApproximation
    (List.ofFn (fun j => (singleNumerator G V h hV i req
      (blockEquiv (countClock req).length (widthClock req).length seed j)).1))
    (List.ofFn (fun j => (singleNumerator G V h hV i req
      (blockEquiv (countClock req).length (widthClock req).length seed j)).2))
    (meanClock req).length (countClock req).length

attribute [local irreducible] meanData singleNumerator

/-- Exact finite-machine output for the empirical mean on every fair bank. -/
theorem meanOutput_encoded (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (a s : ℕ)
    (seed : Seed ((countClock (estimationRequest (encodeInstance i) a s)).length*
      (widthClock (estimationRequest (encodeInstance i) a s)).length)) :
    meanOutput G V h hV (pack (estimationRequest (encodeInstance i) a s) (seedBits seed)) =
      complexCodec.put (meanData G V h hV i (estimationRequest (encodeInstance i) a s) seed) := by
  let req := estimationRequest (encodeInstance i) a s
  have hs (t : Seed (widthClock req).length) :
      singleSample G V h hV (pack (config req) (seedBits t)) =
        BinaryEmpiricalMeanEstimator.sampleItem (singleNumerator G V h hV i req t) := by
    unfold config
    rw [description_estimationRequest]
    simpa only [singleNumerator] using
      singleSample_encoded G V h hV i (clock req) (singleSeed_budget G i a s) t
  have he := BinaryEmpiricalMeanEstimator.sampledMeanOutput_fairSeed (singleSample G V h hV)
    (meanClock req) (config req) (widthClock req) (countClock req) []
    (fun t => (singleNumerator G V h hV i req t).1)
    (fun t => (singleNumerator G V h hV i req t).2) hs seed
  change meanOutput G V h hV (pack req (seedBits seed)) = _
  rw [meanOutput,Function.comp_apply,meanInput_pack]
  simpa only [List.append_nil,meanData] using he

theorem meanOutput_decoded_eq (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (a s : ℕ)
    (seed : Seed ((countClock (estimationRequest (encodeInstance i) a s)).length*
      (widthClock (estimationRequest (encodeInstance i) a s)).length)) :
    BinaryEmpiricalMeanEstimator.decodedComplexValue
      (meanOutput G V h hV (pack (estimationRequest (encodeInstance i) a s) (seedBits seed))) =
      complexValue (meanData G V h hV i (estimationRequest (encodeInstance i) a s) seed) := by
  rw [meanOutput_encoded]
  simp only [BinaryEmpiricalMeanEstimator.decodedComplexValue,complexCodec.decode_put,Option.getD_some]

theorem meanData_commonExponent (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (req : Binary)
    (seed : Seed ((countClock req).length*(widthClock req).length)) :
    (meanData G V h hV i req seed).1.2.2 = (meanData G V h hV i req seed).2.2.2 := by
  simp only [meanData,complexMeanApproximation,BinaryEmpiricalMeanEstimator.meanApproximation]
  split_ifs <;> rfl

/-- Every actual outcome of the full program decodes as a nonnegative
dyadic approximation of the modulus of the printed empirical mean. -/
theorem output_approx_mean (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (a s : ℕ)
    (seed : Seed ((countClock (estimationRequest (encodeInstance i) a s)).length*
      (widthClock (estimationRequest (encodeInstance i) a s)).length)) :
    ∃ d : ComputationalBitModel.Dyadic,
      dyadicCodec.decode (output G V h hV (pack (estimationRequest (encodeInstance i) a s) (seedBits seed))) = some d ∧
      0 ≤ d.value ∧ |d.value-‖complexValue
        (meanData G V h hV i (estimationRequest (encodeInstance i) a s) seed)‖| ≤
          (2:ℝ)^(-((meanClock (estimationRequest (encodeInstance i) a s)).length:ℤ)) := by
  let req := estimationRequest (encodeInstance i) a s
  have he := meanOutput_encoded G V h hV i a s seed
  obtain ⟨d,hd,_,hp,herr⟩ := BinaryDyadicModulus.outputNorm_on_request
    (meanData G V h hV i req seed) (meanClock req) (meanData_commonExponent G V h hV i req seed)
  refine ⟨d,?_,hp,herr⟩
  unfold output modulusInput
  rw [Function.comp_apply,firstPayload_pack,he]
  exact hd

/-- Reindexing a finite fair bank changes no physical seed word. -/
theorem seedBits_cast {m n : ℕ} (he : m = n) (seed : Seed m) :
    seedBits (he ▸ seed) = seedBits seed := by
  subst n
  rfl

def algorithmBank (req : Binary) (seed : Seed (coinPolynomial.eval req.length)) :
    Seed ((countClock req).length*(widthClock req).length) :=
  (clocks_coinPolynomial req).symm ▸ seed

@[simp] theorem algorithmBank_seedBits (req : Binary) (seed : Seed (coinPolynomial.eval req.length)) :
    seedBits (algorithmBank req seed) = seedBits seed :=
  by
    unfold algorithmBank
    exact seedBits_cast (clocks_coinPolynomial req).symm seed

theorem fairProbability_cast {m n : ℕ} (he : m = n) (E : Seed n → Prop) :
    fairProbability m (fun seed => E (he ▸ seed)) = fairProbability n E := by
  subst n
  rfl

theorem fairProbability_algorithmBank (req : Binary)
    (E : Seed ((countClock req).length*(widthClock req).length) → Prop) :
    fairProbability (coinPolynomial.eval req.length) (fun seed => E (algorithmBank req seed)) =
      fairProbability ((countClock req).length*(widthClock req).length) E :=
  fairProbability_cast (clocks_coinPolynomial req).symm E

theorem algorithm_output_as_bank (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (req : Binary)
    (seed : Seed ((algorithm G V h hV).coins.eval req.length)) :
    (algorithm G V h hV).output req seed =
      output G V h hV (pack req (seedBits (algorithmBank req seed))) := by
  rw [algorithmBank_seedBits]
  rfl

end
end AdditiveDichotomyRebuild.BinaryCliffordEstimator
