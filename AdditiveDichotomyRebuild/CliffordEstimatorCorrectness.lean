import AdditiveDichotomyRebuild.BinaryCliffordEstimatorMachineSemantics
import AdditiveDichotomyRebuild.CliffordEstimatorNumeratorConcentration
import AdditiveDichotomyRebuild.CliffordEstimatorPrecision
import AdditiveDichotomyRebuild.ProductEstimatorCorrectnessCoordinates
import AdditiveDichotomyRebuild.AdditiveFBPPSquareRoot
import AdditiveDichotomyRebuild.NativeAlgebraicCliffordFrame

/-! Original complete-endpoint Clifford probability estimation by a single
actual bounded-coin bit machine. Every sampling, numerical and repetition
budget is determined internally by the physical estimation request. -/
namespace AdditiveDichotomyRebuild.CliffordEstimatorCorrectness
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport
open CliffordCircuitEstimator PauliSamplingCoordinates BinaryCliffordEstimator
open CliffordEstimatorNumerator CliffordEstimatorPrecision
open BinaryEmpiricalMeanEstimator (sampleItem decodedComplexValue sampledMeanOutput meanBankRequest)
open DyadicSamplingApproximation MixtureEstimator
open BinaryProductBernoulliSampler (outputLaw)
open BinaryNaturalPower (pack)
open BinaryAlgebraicComplexApproximation (complexCodec complexValue)
open DyadicSquareEstimation
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] BinaryCliffordEstimator.clock BinaryCliffordEstimator.meanClock
  BinaryCliffordEstimator.widthClock BinaryCliffordEstimator.countClock
  BinaryCliffordEstimator.meanData BinaryCliffordEstimator.singleNumerator
  BinaryCliffordEstimator.algorithm BinaryCliffordEstimator.output

theorem singleConfiguration_tv (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (a s : ℕ) :
    let req := estimationRequest (encodeInstance i) a s
    (outputLaw (widthClock req).length (singleConfiguration G V h hV i (clock req))).tv
      (mixtureLaw (endpointCoordinates V i.input) (endpointCoordinates V i.output)
        (circuitPermutation V h i.circuit)
        (endpointCoordinates_unit V i.input) (endpointCoordinates_unit V i.output)) ≤
      4*(i.width:ℝ)*(2:ℝ)^(-((clock req).length:ℤ)) := by
  dsimp only
  rw [← BinaryCliffordMixtureSampler.targetLaw_eq_mixtureLaw G V h i]
  have ht := BinaryCliffordMixtureSampler.outputLaw_mixtureOutput_tv_le_of_enoughSeed
    G V h hV i (clock (estimationRequest (encodeInstance i) a s))
      (widthClock (estimationRequest (encodeInstance i) a s)).length (singleSeed_budget G i a s)
  apply ht.trans
  have hn : (0:ℝ) ≤ i.width := by positivity
  have hp : 0 ≤ (2:ℝ)^(-((clock (estimationRequest (encodeInstance i) a s)).length:ℤ)) := by positivity
  nlinarith

theorem meanData_tail (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (a s : ℕ)
    (η : ℝ) (hη : 0 ≤ η) :
    let req := estimationRequest (encodeInstance i) a s
    fairProbability ((countClock req).length*(widthClock req).length)
      (fun seed => η+2*(2:ℝ)^(-((meanClock req).length:ℤ))+
          biasBudget i.width (clock req).length <
        ‖complexValue (meanData G V h hV i req seed)-
          (probability i.circuit i.input i.output:ℂ)‖) ≤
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
  have ht := clifford_sampledMeanOutput_tail G V h hV (clock req) (meanClock req)
    (config req) (widthClock req) (countClock req) [] hp i
    (singleConfiguration G V h hV i (clock req)) (singleSample G V h hV) hs
    (4*(i.width:ℝ)*(2:ℝ)^(-((clock req).length:ℤ)))
    (singleConfiguration_tv G V h hV i a s) hn η hη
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
  have hb : biasBudget i.width (clock req).length =
      2*(4*(i.width:ℝ)*(2:ℝ)^(-((clock req).length:ℤ)))+
        (4:ℝ)^i.width*(8*(i.width:ℝ))*(2:ℝ)^(-((clock req).length:ℤ))+
          2/(2:ℝ)^((clock req).length+4) := by unfold biasBudget; ring
  change fairProbability ((countClock req).length*(widthClock req).length)
    (fun seed => η+2*(2:ℝ)^(-((meanClock req).length:ℤ))+biasBudget i.width (clock req).length <
      ‖complexValue (meanData G V h hV i req seed)-(probability i.circuit i.input i.output:ℂ)‖) ≤ _
  rw [hb]
  exact ht

theorem bank_success_probability (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (a s : ℕ) :
    let req := estimationRequest (encodeInstance i) a s
    1-1/(2:ℝ)^(s+1) ≤ fairProbability ((countClock req).length*(widthClock req).length)
      (fun seed => Approximates i.probability (1/((a:ℝ)+1))
        (output G V h hV (pack req (seedBits seed)))) := by
  dsimp only
  let req := estimationRequest (encodeInstance i) a s
  let η : ℝ := 1/(4*((a:ℝ)+1))
  let B : ℝ := η+2*(2:ℝ)^(-((meanClock req).length:ℤ))+biasBudget i.width (clock req).length
  let bad (seed : Seed ((countClock req).length*(widthClock req).length)) : Prop :=
    B < ‖complexValue (meanData G V h hV i req seed)-(probability i.circuit i.input i.output:ℂ)‖
  have hbounds := ProductEstimatorCorrectness.request_length_bounds G i a s
  have hs : s ≤ req.length := by simp only [req,length_estimationRequest]; omega
  have hN : sampleCount a s ≤ (countClock req).length := by
    rw [countClock_length]
    exact sampleCount_le_request a s req.length hbounds.2.2 hs
  have hfail : fairProbability ((countClock req).length*(widthClock req).length) bad ≤
      1/(2:ℝ)^(s+1) :=
    (meanData_tail G V h hV i a s η (by dsimp [η]; positivity)).trans
      (sampleCount_failure_of_le a s (countClock req).length hN)
  have hacc := complete_accuracy_budget i.width a req.length
    (clock req).length hbounds.1 hbounds.2.2 (by rw [clock_length])
  have hsuccess (seed : Seed ((countClock req).length*(widthClock req).length))
      (hgood : ¬ bad seed) : Approximates i.probability (1/((a:ℝ)+1))
        (output G V h hV (pack req (seedBits seed))) := by
    obtain ⟨d,hd,_,herr⟩ := output_approx_mean G V h hV i a s seed
    refine ⟨d,hd,?_⟩
    have hmean : ‖complexValue (meanData G V h hV i req seed)-
        (probability i.circuit i.input i.output:ℂ)‖ ≤ B := le_of_not_gt hgood
    have hn := abs_norm_sub_norm_le (complexValue (meanData G V h hV i req seed))
      (probability i.circuit i.input i.output:ℂ)
    have hprob : ‖(probability i.circuit i.input i.output:ℂ)‖ =
        probability i.circuit i.input i.output := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
      exact sq_nonneg _
    rw [hprob] at hn
    have ht := abs_sub_le d.value ‖complexValue (meanData G V h hV i req seed)‖
      (probability i.circuit i.input i.output)
    change |d.value-probability i.circuit i.input i.output| ≤ _
    have hM : (meanClock req).length = (clock req).length+4 := by
      simp only [meanClock_length,clock_length]
    rw [hM] at herr
    dsimp only [B,η] at hmean
    rw [hM] at hmean
    linarith
  have hmono := fairProbability_mono ((countClock req).length*(widthClock req).length) hsuccess
  rw [BinaryAlgebraicBernoulli.fairProbability_complement] at hmono
  linarith

theorem algebraic_clifford_probability_additiveFBPP (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (hV : AlgebraicFrame V) :
    AdditiveFBPP (S := nativeSignature G) Instance.probability := by
  refine ⟨algorithm G V h hV,?_⟩
  intro i a s
  let req := estimationRequest (encodeInstance i) a s
  change 1-1/(2:ℝ)^(s+1) ≤ fairProbability ((algorithm G V h hV).coins.eval req.length)
    (fun seed => Approximates i.probability (1/((a:ℝ)+1)) ((algorithm G V h hV).output req seed))
  have he := BinaryCliffordEstimator.fairProbability_algorithmBank req
    (fun seed => Approximates i.probability (1/((a:ℝ)+1))
      (output G V h hV (pack req (seedBits seed))))
  have hbank := bank_success_probability G V h hV i a s
  dsimp only at hbank
  rw [← he] at hbank
  simp_rw [algorithm_output]
  rw [algorithm_coins]
  simpa only [algorithmBank_seedBits] using hbank

/-- The original common Clifford condition supplies the algebraic frame,
the actual probability estimator, and the actual square-root estimator. -/
theorem clifford_condition_gives_additiveFBPP (G : GateLibrary) :
    SatisfiesCliffordCondition G →
      AdditiveFBPP (S := nativeSignature G) Instance.modulus ∧
      AdditiveFBPP (S := nativeSignature G) Instance.probability := by
  intro hG
  obtain ⟨V,hV,h⟩ := NativeAlgebraicCliffordFrame.exists_algebraic_clifford_frame G hG
  have hp := algebraic_clifford_probability_additiveFBPP G V h hV
  exact ⟨AdditiveFBPPSquareRoot.probability_estimator_gives_modulus hp,hp⟩

end
end AdditiveDichotomyRebuild.CliffordEstimatorCorrectness
