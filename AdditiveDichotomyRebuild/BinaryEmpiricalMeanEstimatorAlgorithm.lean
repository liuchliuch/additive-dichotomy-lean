import AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimatorSeedBank

/-! Actual repetition, numerical averaging and iid concentration from a
single finite fair seed. The sampler is an actual bit algorithm on requests
`pack config seedBlock`; the bank splitter proves the consecutive blocks
independent by the existing finite-cardinality bijection. -/
noncomputable section

namespace AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimator

open scoped BigOperators
open MeasureTheory ProbabilityTheory ComputationalBitModel
open BinaryAlgebraicComplexApproximation DyadicSamplingApproximation
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryProductBernoulliSampler (blockEquiv seedLaw outputLaw)

set_option backward.isDefEq.respectTransparency false

def sampledMeanOutput (sampler : Binary → Binary) (bits : Binary) : Binary :=
  complexOutput (pack (firstPayload bits)
    (pack (repeatSamples sampler (secondPayload bits))
      (BinaryUnaryLengthMachine.lengthClock (bankSeed (secondPayload bits)))))

theorem bitPolyTime_sampledMeanOutput {sampler : Binary → Binary} (hs : BitPolyTime sampler) :
    BitPolyTime (sampledMeanOutput sampler) := by
  have hr := (bitPolyTime_repeatSamples hs).comp bitPolyTime_secondPayload
  have hn := BinaryUnaryLengthMachine.bitPolyTime_lengthClock.comp
    (bitPolyTime_bankSeed.comp bitPolyTime_secondPayload)
  unfold sampledMeanOutput
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_complexOutput.comp (bitPolyTime_firstPayload.pair (hr.pair hn))

def meanBankRequest (precision config width count seed : Binary) : Binary :=
  pack precision (pack config (pack width (pack count seed)))

theorem sampledMeanOutput_fairSeed (sampler : Binary → Binary)
    (precision config width count tail : Binary)
    (r i : Seed width.length → ℤ)
    (hsampler : ∀ s, sampler (pack config (seedBits s)) = sampleItem (r s, i s))
    (seed : Seed (count.length * width.length)) :
    sampledMeanOutput sampler (meanBankRequest precision config width count (seedBits seed ++ tail)) =
      complexCodec.put (complexMeanApproximation
        (List.ofFn (fun j => r (blockEquiv count.length width.length seed j)))
        (List.ofFn (fun j => i (blockEquiv count.length width.length seed j)))
        precision.length count.length) := by
  simp only [sampledMeanOutput, meanBankRequest, firstPayload_pack, secondPayload_pack,
    bankSeed, BinaryUnaryLengthMachine.lengthClock]
  rw [repeatSamples_fairSeed]
  simp_rw [hsampler]
  let samples := List.ofFn (fun j =>
    (r (blockEquiv count.length width.length seed j), i (blockEquiv count.length width.length seed j)))
  have h := complexOutput_on_samples precision samples
  simpa only [samples, sampleRequest, List.map_ofFn, List.length_ofFn,
    Function.comp_def] using h

def decodedComplexValue (bits : Binary) : ℂ :=
  complexValue ((complexCodec.decode bits).getD ((false, 0, 0), (false, 0, 0)))

theorem decodedComplexValue_sampledMean (sampler : Binary → Binary)
    (precision config width count tail : Binary)
    (r i : Seed width.length → ℤ)
    (hsampler : ∀ s, sampler (pack config (seedBits s)) = sampleItem (r s, i s))
    (seed : Seed (count.length * width.length)) :
    decodedComplexValue
      (sampledMeanOutput sampler (meanBankRequest precision config width count (seedBits seed ++ tail))) =
      roundedEmpiricalMean r i precision.length count.length
        (blockEquiv count.length width.length seed) := by
  rw [sampledMeanOutput_fairSeed sampler precision config width count tail r i hsampler seed]
  simp only [decodedComplexValue, complexCodec.decode_put, Option.getD_some, roundedEmpiricalMean]

theorem seedLaw_event (m : ℕ) (E : Seed m → Prop) :
    (seedLaw m).event E = fairProbability m E := by
  classical
  simp only [FiniteLaw.event, seedLaw, fairProbability, Fintype.card_subtype]
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv]

/-- Joint output events agree with the product of the actual single-block
laws. Independence is a conclusion of finite fair-seed counting. -/
theorem fairSeed_output_event {Ω : Type*} [Fintype Ω] (N m : ℕ)
    (f : Seed m → Ω) (E : (Fin N → Ω) → Prop) :
    fairProbability (N*m) (fun seed => E (fun j => f (blockEquiv N m seed j))) =
      ((outputLaw m f).iid N).event E := by
  rw [← seedLaw_event]
  rw [← FiniteLaw.map_event (seedLaw (N*m)) (fun seed j => f (blockEquiv N m seed j)) E]
  change (outputLaw (N*m) (fun seed j => f (blockEquiv N m seed j))).event E = _
  rw [BinaryProductBernoulliSampler.outputLaw_blocks]
  rfl

theorem outputLaw_id (m : ℕ) : outputLaw m (id : Seed m → Seed m) = seedLaw m := by
  classical
  apply FiniteLaw.ext
  intro s
  simp only [outputLaw, FiniteLaw.map_mass, id_eq]
  rw [Finset.sum_eq_single s]
  · simp
  · intro b _ hbs
    simp only [ite_eq_right (Ne.symm hbs)]
  · simp

/-- Hoeffding for the actual printed complex mean of a single fair random
word. The expectation is that of the concrete one-block fair seed law. -/
theorem sampledMeanOutput_tail (sampler : Binary → Binary)
    (precision config width count tail : Binary)
    [MeasurableSpace (Seed width.length)] [MeasurableSingletonClass (Seed width.length)]
    (r i : Seed width.length → ℤ)
    (hsampler : ∀ s, sampler (pack config (seedBits s)) = sampleItem (r s, i s))
    (hf : ∀ s, ‖commonPrecisionValue precision.length (r s, i s)‖ ≤ 1)
    (hN : 0 < count.length) (η : ℝ) (hη : 0 ≤ η) :
    fairProbability (count.length * width.length)
      (fun seed => η + 2 * (2 : ℝ) ^ (-(precision.length : ℤ)) <
        ‖decodedComplexValue (sampledMeanOutput sampler
            (meanBankRequest precision config width count (seedBits seed ++ tail))) -
          ∫ s, commonPrecisionValue precision.length (r s, i s) ∂(seedLaw width.length).toPMF.toMeasure‖) ≤
      4 * Real.exp (-(count.length : ℝ) * η ^ 2 / 8) := by
  have heq := fairProbability_congr (count.length * width.length) (fun seed =>
    show (η + 2 * (2 : ℝ) ^ (-(precision.length : ℤ)) <
        ‖decodedComplexValue (sampledMeanOutput sampler
            (meanBankRequest precision config width count (seedBits seed ++ tail))) -
          ∫ s, commonPrecisionValue precision.length (r s, i s) ∂(seedLaw width.length).toPMF.toMeasure‖) ↔
      (η + 2 * (2 : ℝ) ^ (-(precision.length : ℤ)) <
        ‖roundedEmpiricalMean r i precision.length count.length
            (blockEquiv count.length width.length seed) -
          ∫ s, commonPrecisionValue precision.length (r s, i s) ∂(seedLaw width.length).toPMF.toMeasure‖)
      from by rw [decodedComplexValue_sampledMean sampler precision config width count tail r i hsampler])
  rw [heq]
  have hfair := fairSeed_output_event count.length width.length
    (id : Seed width.length → Seed width.length)
    (fun xs => η + 2 * (2 : ℝ) ^ (-(precision.length : ℤ)) <
      ‖roundedEmpiricalMean r i precision.length count.length xs -
        ∫ s, commonPrecisionValue precision.length (r s, i s) ∂(seedLaw width.length).toPMF.toMeasure‖)
  simp only [id_eq, outputLaw_id] at hfair
  rw [hfair]
  rw [← FiniteLaw.event_toMeasure_real, FiniteLaw.iid_toMeasure]
  exact roundedEmpiricalMean_tail (seedLaw width.length).toPMF r i precision.length count.length
    hf hN η hη

end AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimator
