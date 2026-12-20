import AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimator
import AdditiveDichotomyRebuild.BinaryAlgebraicComplexApproximation
import AdditiveDichotomyRebuild.BinaryFramedListFold

/-! Two-coordinate empirical means. Each physical sample is a framed pair
of accepted signed integer words with a shared dyadic denominator. Coordinate
projection and both arithmetic means are concrete polynomial-time machines. -/
namespace AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimator

open ComputationalBitModel BinaryIntegerArithmetic BinaryAlgebraicComplexApproximation
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)

set_option backward.isDefEq.respectTransparency false

def coordinateRequest (coordinate : Binary → Binary) (bits : Binary) : Binary :=
  pack (precisionClock bits)
    (pack (BinaryFramedListFold.mapStream coordinate (sampleStream bits)) (countClock bits))

theorem bitPolyTime_coordinateRequest {coordinate : Binary → Binary}
    (hc : BitPolyTime coordinate) : BitPolyTime (coordinateRequest coordinate) := by
  unfold coordinateRequest
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_precisionClock.pair
      (((BinaryFramedListFold.bitPolyTime_mapStream hc).comp bitPolyTime_sampleStream).pair
        bitPolyTime_countClock)

def complexOutput (bits : Binary) : Binary :=
  output (coordinateRequest firstPayload bits) ++ output (coordinateRequest secondPayload bits)

theorem bitPolyTime_complexOutput : BitPolyTime complexOutput := by
  unfold complexOutput
  exact (bitPolyTime_output.comp (bitPolyTime_coordinateRequest bitPolyTime_firstPayload)).append
    (bitPolyTime_output.comp (bitPolyTime_coordinateRequest bitPolyTime_secondPayload))

def complexMeanApproximation (xs ys : List ℤ) (M N : ℕ) : DyadicComplex :=
  (meanApproximation xs M N, meanApproximation ys M N)

theorem coordinateRequest_correct (coordinate : Binary → Binary) (bits : Binary)
    (items : List Binary) (zs : List ℤ)
    (hs : sampleStream bits = BinaryFramedListFold.stream items)
    (hz : List.Forall₂
      (fun item z => ∃ tail, integerCodec.get (coordinate item) = some (z, tail)) items zs) :
    output (coordinateRequest coordinate bits) =
      dyadicCodec.put (meanApproximation zs (precisionClock bits).length (countClock bits).length) := by
  have hm : List.Forall₂
      (fun item z => ∃ tail, integerCodec.get item = some (z, tail))
      (items.map coordinate) zs := by
    clear hs
    induction hz with
    | nil => exact .nil
    | cons h ht ih => exact .cons h ih
  have hstream : sampleStream (coordinateRequest coordinate bits) =
      BinaryFramedListFold.stream (items.map coordinate) := by
    simp only [sampleStream, coordinateRequest, firstPayload_pack, secondPayload_pack]
    change BinaryFramedListFold.mapStream coordinate (sampleStream bits) = _
    rw [hs, BinaryFramedListFold.mapStream_stream]
  simpa only [precisionClock, countClock, coordinateRequest, firstPayload_pack, secondPayload_pack]
    using output_correct _ _ zs hstream hm

/-- Every integer coordinate may use an accepted noncanonical prefix and
an arbitrary suffix. The physical sample stream, count and precision retain
their independent, explicitly charged encodings. -/
theorem complexOutput_correct (bits : Binary) (items : List Binary) (xs ys : List ℤ)
    (hs : sampleStream bits = BinaryFramedListFold.stream items)
    (hx : List.Forall₂
      (fun item z => ∃ tail, integerCodec.get (firstPayload item) = some (z, tail)) items xs)
    (hy : List.Forall₂
      (fun item z => ∃ tail, integerCodec.get (secondPayload item) = some (z, tail)) items ys) :
    complexOutput bits = complexCodec.put
      (complexMeanApproximation xs ys (precisionClock bits).length (countClock bits).length) := by
  rw [complexOutput, coordinateRequest_correct firstPayload bits items xs hs hx,
    coordinateRequest_correct secondPayload bits items ys hs hy]
  rfl

theorem complexOutput_decodes (bits : Binary) (items : List Binary) (xs ys : List ℤ)
    (hs : sampleStream bits = BinaryFramedListFold.stream items)
    (hx : List.Forall₂
      (fun item z => ∃ tail, integerCodec.get (firstPayload item) = some (z, tail)) items xs)
    (hy : List.Forall₂
      (fun item z => ∃ tail, integerCodec.get (secondPayload item) = some (z, tail)) items ys) :
    complexCodec.decode (complexOutput bits) = some
      (complexMeanApproximation xs ys (precisionClock bits).length (countClock bits).length) := by
  rw [complexOutput_correct bits items xs ys hs hx hy]
  exact complexCodec.decode_put _

noncomputable def complexMean (xs ys : List ℤ) (M N : ℕ) : ℂ :=
  ⟨(xs.sum : ℝ) / ((N : ℝ) * 2 ^ M), (ys.sum : ℝ) / ((N : ℝ) * 2 ^ M)⟩

theorem complexMeanApproximation_error (xs ys : List ℤ) (M N : ℕ) (hN : 0 < N) :
    ‖complexValue (complexMeanApproximation xs ys M N) - complexMean xs ys M N‖ ≤
      2 * (2 : ℝ) ^ (-(M : ℤ)) := by
  have hx := meanApproximation_error xs M N hN
  have hy := meanApproximation_error ys M N hN
  have hn := Complex.norm_le_abs_re_add_abs_im
    (complexValue (complexMeanApproximation xs ys M N) - complexMean xs ys M N)
  simp only [Complex.sub_re, Complex.sub_im, complexValue_re, complexValue_im,
    complexMeanApproximation, complexMean] at hn
  change ‖complexValue (complexMeanApproximation xs ys M N) - complexMean xs ys M N‖ ≤ _ at hn
  linarith

theorem complexOutput_error (bits : Binary) (items : List Binary) (xs ys : List ℤ)
    (hs : sampleStream bits = BinaryFramedListFold.stream items)
    (hx : List.Forall₂
      (fun item z => ∃ tail, integerCodec.get (firstPayload item) = some (z, tail)) items xs)
    (hy : List.Forall₂
      (fun item z => ∃ tail, integerCodec.get (secondPayload item) = some (z, tail)) items ys)
    (hN : 0 < (countClock bits).length) :
    ∃ d : DyadicComplex, complexCodec.decode (complexOutput bits) = some d ∧
      ‖complexValue d - complexMean xs ys (precisionClock bits).length (countClock bits).length‖ ≤
        2 * (2 : ℝ) ^ (-((precisionClock bits).length : ℤ)) :=
  ⟨_, complexOutput_decodes bits items xs ys hs hx hy,
    complexMeanApproximation_error xs ys _ _ hN⟩

def sampleItem (z : ℤ × ℤ) : Binary := pack (integerCodec.put z.1) (integerCodec.put z.2)

def sampleRequest (clock : Binary) (samples : List (ℤ × ℤ)) : Binary :=
  pack clock (pack (BinaryFramedListFold.stream (samples.map sampleItem))
    (List.replicate samples.length true))

theorem complexOutput_on_samples (clock : Binary) (samples : List (ℤ × ℤ)) :
    complexOutput (sampleRequest clock samples) = complexCodec.put
      (complexMeanApproximation (samples.map Prod.fst) (samples.map Prod.snd)
        clock.length samples.length) := by
  have hx : List.Forall₂
      (fun item z => ∃ tail, integerCodec.get (firstPayload item) = some (z, tail))
      (samples.map sampleItem) (samples.map Prod.fst) := by
    induction samples with
    | nil => exact .nil
    | cons z zs ih =>
        exact .cons ⟨[], by simpa only [sampleItem, firstPayload_pack, List.append_nil]
          using integerCodec.get_put z.1 []⟩ ih
  have hy : List.Forall₂
      (fun item z => ∃ tail, integerCodec.get (secondPayload item) = some (z, tail))
      (samples.map sampleItem) (samples.map Prod.snd) := by
    clear hx
    induction samples with
    | nil => exact .nil
    | cons z zs ih =>
        exact .cons ⟨[], by simpa only [sampleItem, secondPayload_pack, List.append_nil]
          using integerCodec.get_put z.2 []⟩ ih
  simpa only [sampleRequest, precisionClock, sampleStream, countClock,
    firstPayload_pack, secondPayload_pack, List.length_replicate] using
    complexOutput_correct (sampleRequest clock samples) (samples.map sampleItem)
      (samples.map Prod.fst) (samples.map Prod.snd)
      (by simp [sampleStream, sampleRequest]) hx hy

end AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimator
