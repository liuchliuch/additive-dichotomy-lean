import AdditiveDichotomyRebuild.BinaryNaturalSquareRoot
import AdditiveDichotomyRebuild.BinaryDyadicModulusCoordinates

/-! Actual polynomial-time modulus of a dyadic complex number with a shared
binary exponent. Variable numerators and a physical unary precision clock
are machine inputs. The shared exponent remains binary throughout: the
machine prints its sum with the precision, without expanding its power. -/
namespace AdditiveDichotomyRebuild.BinaryDyadicModulus

open ComputationalBitModel Computability BinaryAlgebraicComplexApproximation
open BinaryNaturalPower (pack productPayload_pack firstPayload_pack secondPayload_pack)
open BinaryNaturalAddition BinaryNaturalMultiplication
open BinaryNaturalDivision (sumPayload_pack bitPolyTime_const)
set_option maxHeartbeats 1000000

def firstSquare (bits : Binary) : Binary :=
  productPayload (pack (firstMagnitude bits) (firstMagnitude bits))

def secondSquare (bits : Binary) : Binary :=
  productPayload (pack (secondMagnitude bits) (secondMagnitude bits))

def squaredMagnitude (bits : Binary) : Binary := sumPayload (pack (firstSquare bits) (secondSquare bits))

def precisionPower (bits : Binary) : Binary :=
  BinaryNaturalPower.powerPayload (pack (encodeNat 4) (precisionClock bits))

def scaledSquare (bits : Binary) : Binary :=
  productPayload (pack (squaredMagnitude bits) (precisionPower bits))

def rootNumerator (bits : Binary) : Binary := BinaryNaturalSquareRoot.rootPayload (scaledSquare bits)

def outputExponent (bits : Binary) : Binary :=
  sumPayload (pack (sharedExponent bits) (RationalToDyadic.lengthPayload (precisionClock bits)))

def outputNorm (bits : Binary) : Binary :=
  block [false] ++ (block (rootNumerator bits) ++ block (outputExponent bits))

theorem bitPolyTime_firstSquare : BitPolyTime firstSquare := by
  unfold firstSquare
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_productPayload.comp (bitPolyTime_firstMagnitude.pair bitPolyTime_firstMagnitude)

theorem bitPolyTime_secondSquare : BitPolyTime secondSquare := by
  unfold secondSquare
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_productPayload.comp (bitPolyTime_secondMagnitude.pair bitPolyTime_secondMagnitude)

theorem bitPolyTime_squaredMagnitude : BitPolyTime squaredMagnitude := by
  unfold squaredMagnitude
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_sumPayload.comp (bitPolyTime_firstSquare.pair bitPolyTime_secondSquare)

theorem bitPolyTime_precisionPower : BitPolyTime precisionPower := by
  unfold precisionPower
  simpa only [Function.comp_def, pack, binaryCodec] using
    BinaryNaturalPower.bitPolyTime_powerPayload.comp
      ((bitPolyTime_const (encodeNat 4)).pair bitPolyTime_precisionClock)

theorem bitPolyTime_scaledSquare : BitPolyTime scaledSquare := by
  unfold scaledSquare
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_productPayload.comp (bitPolyTime_squaredMagnitude.pair bitPolyTime_precisionPower)

theorem bitPolyTime_rootNumerator : BitPolyTime rootNumerator := by
  unfold rootNumerator
  simpa only [Function.comp_def] using
    BinaryNaturalSquareRoot.bitPolyTime_rootPayload.comp bitPolyTime_scaledSquare

theorem bitPolyTime_outputExponent : BitPolyTime outputExponent := by
  unfold outputExponent
  have hc := RationalToDyadic.bitPolyTime_lengthPayload.comp bitPolyTime_precisionClock
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_sumPayload.comp (bitPolyTime_sharedExponent.pair hc)

/-- A genuine finite-machine runtime bound on all binary inputs. The square
root, arithmetic, clock handling, parsing and framing costs are all included. -/
theorem bitPolyTime_outputNorm : BitPolyTime outputNorm := by
  unfold outputNorm
  have hn := BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_rootNumerator
  have he := BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_outputExponent
  simpa only [Function.comp_def] using (bitPolyTime_const (block [false])).append (hn.append he)

theorem squaredMagnitude_formula (bits : Binary) :
    squaredMagnitude bits = encodeNat
      ((decodeNat (firstMagnitude bits)) ^ 2 + (decodeNat (secondMagnitude bits)) ^ 2) := by
  simp only [squaredMagnitude, sumPayload_pack, firstSquare, secondSquare, productPayload_pack,
    decode_encodeNat, pow_two]

theorem precisionPower_formula (bits : Binary) :
    precisionPower bits = encodeNat (4 ^ (precisionClock bits).length) := by
  simp only [precisionPower, BinaryNaturalPower.powerPayload_formula, firstPayload_pack,
    secondPayload_pack, decode_encodeNat]

theorem rootNumerator_formula (bits : Binary) :
    rootNumerator bits = encodeNat (Nat.sqrt
      (((decodeNat (firstMagnitude bits)) ^ 2 + (decodeNat (secondMagnitude bits)) ^ 2) *
        4 ^ (precisionClock bits).length)) := by
  simp only [rootNumerator, BinaryNaturalSquareRoot.rootPayload_formula, scaledSquare,
    productPayload_pack, squaredMagnitude_formula, precisionPower_formula, decode_encodeNat]

theorem outputExponent_formula (bits : Binary) :
    outputExponent bits = encodeNat (decodeNat (sharedExponent bits) + (precisionClock bits).length) := by
  simp only [outputExponent, sumPayload_pack, RationalToDyadic.lengthPayload_formula, decode_encodeNat]

theorem outputNorm_formula (bits : Binary) :
    outputNorm bits = dyadicCodec.put (approximation
      (decodeNat (firstMagnitude bits)) (decodeNat (secondMagnitude bits))
      (decodeNat (sharedExponent bits)) (precisionClock bits).length) := by
  rw [outputNorm, rootNumerator_formula, outputExponent_formula]
  rfl

/-- All accepted noncanonical coordinate prefixes and clock suffixes are
covered. Neither sign affects the modulus numerator. -/
theorem outputNorm_accepted_exact (bits rest suffix clock : Binary) (d : DyadicComplex)
    (hd : complexCodec.get bits = some (d, rest))
    (hc : readBlock rest = some (clock, suffix)) :
    outputNorm bits = dyadicCodec.put
      (approximation d.1.2.1 d.2.2.1 d.1.2.2 clock.length) := by
  obtain ⟨ha, hb, he, hm⟩ := payloads_of_acceptance bits rest suffix clock d hd hc
  rw [outputNorm_formula, ha, hb, he, hm]

/-- The numerical contract for arbitrary accepted common-exponent dyadic
coordinates. The machine is total even when the exponents differ. -/
theorem outputNorm_correct (bits rest suffix clock : Binary) (d : DyadicComplex)
    (hd : complexCodec.get bits = some (d, rest))
    (hc : readBlock rest = some (clock, suffix)) (he : d.1.2.2 = d.2.2.2) :
    ∃ q : ComputationalBitModel.Dyadic, dyadicCodec.decode (outputNorm bits) = some q ∧
      q.1 = false ∧ 0 ≤ q.value ∧
      |q.value - ‖complexValue d‖| ≤ (2 : ℝ) ^ (-(clock.length : ℤ)) := by
  refine ⟨approximation d.1.2.1 d.2.2.1 d.1.2.2 clock.length, ?_, rfl,
    approximation_nonnegative _ _ _ _, ?_⟩
  · rw [outputNorm_accepted_exact bits rest suffix clock d hd hc]
    exact dyadicCodec.decode_put _
  · rcases d with ⟨⟨sa, a, e⟩, ⟨sb, b, f⟩⟩
    dsimp only at he ⊢
    subst f
    exact approximation_error sa sb a b e clock.length

def request (d : DyadicComplex) (clock : Binary) : Binary := complexCodec.put d ++ block clock

theorem outputNorm_on_request (d : DyadicComplex) (clock : Binary) (he : d.1.2.2 = d.2.2.2) :
    ∃ q : ComputationalBitModel.Dyadic, dyadicCodec.decode (outputNorm (request d clock)) = some q ∧
      q.1 = false ∧ 0 ≤ q.value ∧
      |q.value - ‖complexValue d‖| ≤ (2 : ℝ) ^ (-(clock.length : ℤ)) :=
  outputNorm_correct (request d clock) (block clock) [] clock d
    (complexCodec.get_put d _) (by simpa using readBlock_block_append clock []) he

end AdditiveDichotomyRebuild.BinaryDyadicModulus
