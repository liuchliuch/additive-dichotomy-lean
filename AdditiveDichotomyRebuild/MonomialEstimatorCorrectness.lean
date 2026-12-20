import AdditiveDichotomyRebuild.BinaryMonomialEstimatorMachineSemantics
import AdditiveDichotomyRebuild.MonomialEstimatorConcentration
import AdditiveDichotomyRebuild.MonomialEstimatorPrecision
import AdditiveDichotomyRebuild.ProductEstimatorCorrectnessCoordinates
import AdditiveDichotomyRebuild.AdditiveFBPPSquaring

/-! The original common monomial condition gives a bounded-coin additive
estimator in the actual finite bit-machine model. Precision, repetition,
seed width, finite sampling and numerical bias are all supplied internally. -/
namespace AdditiveDichotomyRebuild.MonomialEstimatorCorrectness
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport
open MonomialCircuitEstimator BinaryMonomialEstimator
open MonomialEstimatorNumerator MonomialEstimatorPrecision MonomialEstimatorConcentration
open BinaryEmpiricalMeanEstimator (sampleItem decodedComplexValue sampledMeanOutput meanBankRequest)
open DyadicSamplingApproximation MixtureEstimator
open BinaryProductBernoulliSampler (outputLaw)
open BinaryNaturalPower (pack)
open BinaryAlgebraicComplexApproximation (complexCodec complexValue)
open DyadicSquareEstimation
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] BinaryMonomialEstimator.clock BinaryMonomialEstimator.meanClock
  BinaryMonomialEstimator.widthClock BinaryMonomialEstimator.countClock
  BinaryMonomialEstimator.meanData BinaryMonomialEstimator.singleNumerator
  BinaryMonomialEstimator.algorithm BinaryMonomialEstimator.output

theorem singleConfiguration_tv (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (a s : ℕ) :
    let req := estimationRequest (encodeInstance i) a s
    (outputLaw (widthClock req).length (singleConfiguration G V h hV i (clock req))).tv
      (mixtureLaw (framedEndpoint V i.input) (framedEndpoint V i.output)
        (circuitTable V h i.circuit).perm
        (framedEndpoint_isUnitVector V i.input) (framedEndpoint_isUnitVector V i.output)) ≤
      (i.width:ℝ)*(2:ℝ)^(-((clock req).length:ℤ)) := by
  dsimp only
  rw [← BinaryMonomialMixtureSampler.targetLaw_eq_mixtureLaw G V h hV i]
  exact BinaryMonomialMixtureSampler.outputLaw_mixtureOutput_tv_le_of_enoughSeed G V h hV i
    (clock (estimationRequest (encodeInstance i) a s))
    (widthClock (estimationRequest (encodeInstance i) a s)).length (singleSeed_budget G i a s)

theorem meanData_tail (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (a s : ℕ)
    (η : ℝ) (hη : 0 ≤ η) :
    let req := estimationRequest (encodeInstance i) a s
    fairProbability ((countClock req).length*(widthClock req).length)
      (fun seed => η+2*(2:ℝ)^(-((meanClock req).length:ℤ))+
          biasBudget i.width i.circuit.length (clock req).length <
        ‖complexValue (meanData G V h hV i req seed)-amplitude i.circuit i.input i.output‖) ≤
      4*Real.exp (-((countClock req).length:ℝ)*η^2/8) := by
  dsimp only
  let req := estimationRequest (encodeInstance i) a s
  let : MeasurableSpace (Seed (widthClock req).length) := ⊤
  have hp : (meanClock req).length = (clock req).length+4 := by
    simp only [meanClock_length,clock_length]
  have hs (t : Seed (widthClock req).length) :
      singleSample G V h hV (pack (config req) (seedBits t)) = sampleItem
        (sampleNumerator G V h hV (clock req) i.circuit i.input i.output
          (singleConfiguration G V h hV i (clock req) t)) := by
    unfold config
    rw [description_estimationRequest]
    exact singleSample_encoded G V h hV i (clock req) (singleSeed_budget G i a s) t
  have hn : 0 < (countClock req).length := by rw [countClock_length]; positivity
  have ht := monomial_sampledMeanOutput_tail G V h hV (clock req) (meanClock req)
    (config req) (widthClock req) (countClock req) [] hp i
    (singleConfiguration G V h hV i (clock req)) (singleSample G V h hV) hs
    ((i.width:ℝ)*(2:ℝ)^(-((clock req).length:ℤ))) (singleConfiguration_tv G V h hV i a s)
    hn η hη
  have he (seed : Seed ((countClock req).length*(widthClock req).length)) :
      decodedComplexValue (sampledMeanOutput (singleSample G V h hV)
        (meanBankRequest (meanClock req) (config req) (widthClock req) (countClock req)
          (seedBits seed ++ []))) = complexValue (meanData G V h hV i req seed) := by
    rw [List.append_nil]
    have hm := meanOutput_encoded G V h hV i a s seed
    unfold meanOutput at hm
    rw [Function.comp_apply,meanInput_pack] at hm
    rw [hm]
    simp only [decodedComplexValue,complexCodec.decode_put,Option.getD_some]
    rfl
  simp_rw [he] at ht
  simpa only [biasBudget,mul_assoc] using ht

theorem bank_success_probability (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (a s : ℕ) :
    let req := estimationRequest (encodeInstance i) a s
    1-1/(2:ℝ)^(s+1) ≤ fairProbability ((countClock req).length*(widthClock req).length)
      (fun seed => Approximates i.modulus (1/((a:ℝ)+1))
        (output G V h hV (pack req (seedBits seed)))) := by
  dsimp only
  let req := estimationRequest (encodeInstance i) a s
  let η : ℝ := 1/(4*((a:ℝ)+1))
  let B : ℝ := η+2*(2:ℝ)^(-((meanClock req).length:ℤ))+
    biasBudget i.width i.circuit.length (clock req).length
  let bad (seed : Seed ((countClock req).length*(widthClock req).length)) : Prop :=
    B < ‖complexValue (meanData G V h hV i req seed)-amplitude i.circuit i.input i.output‖
  have hbounds := ProductEstimatorCorrectness.request_length_bounds G i a s
  have hs : s ≤ req.length := by simp only [req,length_estimationRequest]; omega
  have hN : sampleCount a s ≤ (countClock req).length := by
    rw [countClock_length]
    exact sampleCount_le_request a s req.length hbounds.2.2 hs
  have hfail : fairProbability ((countClock req).length*(widthClock req).length) bad ≤
      1/(2:ℝ)^(s+1) :=
    (meanData_tail G V h hV i a s η (by dsimp [η]; positivity)).trans
      (sampleCount_failure_of_le a s (countClock req).length hN)
  have hacc := complete_accuracy_budget i.width i.circuit.length a req.length
    (clock req).length hbounds.1 hbounds.2.1 hbounds.2.2 (by rw [clock_length])
  have hsuccess (seed : Seed ((countClock req).length*(widthClock req).length))
      (hgood : ¬ bad seed) : Approximates i.modulus (1/((a:ℝ)+1))
        (output G V h hV (pack req (seedBits seed))) := by
    obtain ⟨d,hd,_,herr⟩ := output_approx_mean G V h hV i a s seed
    refine ⟨d,hd,?_⟩
    have hmean : ‖complexValue (meanData G V h hV i req seed)-
        amplitude i.circuit i.input i.output‖ ≤ B := le_of_not_gt hgood
    have hn := abs_norm_sub_norm_le (complexValue (meanData G V h hV i req seed))
      (amplitude i.circuit i.input i.output)
    have ht := abs_sub_le d.value ‖complexValue (meanData G V h hV i req seed)‖
      ‖amplitude i.circuit i.input i.output‖
    change |d.value-‖amplitude i.circuit i.input i.output‖| ≤ _
    have hM : (meanClock req).length = (clock req).length+4 := by
      simp only [meanClock_length,clock_length]
    rw [hM] at herr
    dsimp only [B,η] at hmean
    rw [hM] at hmean
    linarith
  have hmono := fairProbability_mono ((countClock req).length*(widthClock req).length) hsuccess
  rw [BinaryAlgebraicBernoulli.fairProbability_complement] at hmono
  linarith

theorem fairProbability_cast {m n : ℕ} (he : m = n) (event : Seed n → Prop) :
    fairProbability m (fun seed => event (he ▸ seed)) = fairProbability n event := by
  subst n
  rfl

theorem algebraic_monomial_modulus_additiveFBPP (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V) :
    AdditiveFBPP (S := nativeSignature G) Instance.modulus := by
  refine ⟨algorithm G V h hV,?_⟩
  intro i a s
  let req := estimationRequest (encodeInstance i) a s
  change 1-1/(2:ℝ)^(s+1) ≤ fairProbability ((algorithm G V h hV).coins.eval req.length)
    (fun seed => Approximates i.modulus (1/((a:ℝ)+1)) ((algorithm G V h hV).output req seed))
  have he := BinaryMonomialEstimator.fairProbability_algorithmBank req
    (fun seed => Approximates i.modulus (1/((a:ℝ)+1))
      (output G V h hV (pack req (seedBits seed))))
  have hbank := bank_success_probability G V h hV i a s
  dsimp only at hbank
  rw [← he] at hbank
  simp_rw [algorithm_output]
  rw [algorithm_coins]
  simpa only [algorithmBank_seedBits] using hbank

/-- The original source condition alone supplies the common algebraic
frame and the complete certified randomized modulus/probability programs. -/
theorem monomial_condition_gives_additiveFBPP (G : GateLibrary) :
    SatisfiesMonomialCondition G →
      AdditiveFBPP (S := nativeSignature G) Instance.modulus ∧
      AdditiveFBPP (S := nativeSignature G) Instance.probability := by
  intro hG
  obtain ⟨V,hV,h⟩ := NativeAlgebraicMonomialFrame.exists_algebraic_monomial_frame G hG
  have hm := algebraic_monomial_modulus_additiveFBPP G V h hV
  exact ⟨hm,AdditiveFBPPSquaring.modulus_estimator_gives_probability hm⟩

end
end AdditiveDichotomyRebuild.MonomialEstimatorCorrectness
