import AdditiveDichotomyRebuild.BinaryFiniteCoinSamplingCore

/-!
# A real finite-machine bounded-seed sampler

Appending one true bit gives the exact canonical natural `2^m + valueBits`.
The verified power and subtraction machines remove that high bit, and the
verified remainder machine samples modulo the requested positive integer.
All malformed inputs still have a certified finite runtime.
-/
namespace AdditiveDichotomyRebuild.BinaryFiniteCoinSampling

open ComputationalBitModel Computability BinaryAdditionMachine
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryNaturalMultiplication BinaryNaturalSubtraction
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
set_option maxHeartbeats 500000

theorem valueBits_append_true (bits : Binary) :
    valueBits (bits ++ [true]) = valueBits bits + 2 ^ bits.length := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp only [List.cons_append, valueBits, List.length_cons, pow_succ, ih]; ring

def highBitValue (bits : Binary) : Binary :=
  BinaryNaturalPower.powerPayload (pack (encodeNat 2) bits)

/-- Canonicalize the ordinary positional value, without using the natural
decoder's implicit leading-one convention on the random word. -/
def positionalPayload (bits : Binary) : Binary :=
  differencePayload (pack (bits ++ [true]) (highBitValue bits))

theorem bitPolyTime_highBitValue : BitPolyTime highBitValue :=
  BinaryNaturalPower.bitPolyTime_powerPayload.comp
    ((bitPolyTime_const (encodeNat 2)).pair bitPolyTime_id)

theorem bitPolyTime_positionalPayload : BitPolyTime positionalPayload :=
  bitPolyTime_differencePayload.comp
    ((BinarySuffixMachine.bitPolyTime_append_fixed [true]).pair bitPolyTime_highBitValue)

theorem highBitValue_formula (bits : Binary) : highBitValue bits = encodeNat (2 ^ bits.length) := by
  simp [highBitValue, BinaryNaturalPower.powerPayload_formula]

theorem positionalPayload_formula (bits : Binary) : positionalPayload bits = encodeNat (valueBits bits) := by
  rw [positionalPayload, BinaryNaturalDivision.differencePayload_pack, highBitValue_formula, decode_encodeNat,
    decodeNat_eq_valueBits _ (canonical_append_true bits), valueBits_append_true, Nat.add_sub_cancel_right]

/-- Input consists of an escaped request and an escaped random seed. The
first request block is a natural modulus; further request data charge the
requested unary precision. -/
def sampleBlocks (bits : Binary) : Binary :=
  BinaryNaturalDivision.remainderBlocks
    (pack (positionalPayload (secondPayload bits)) (firstPayload (firstPayload bits)))

theorem bitPolyTime_sampleBlocks : BitPolyTime sampleBlocks := by
  have h := BinaryNaturalDivision.bitPolyTime_remainderBlocks.comp
    ((bitPolyTime_positionalPayload.comp bitPolyTime_secondPayload).pair
      (bitPolyTime_firstPayload.comp bitPolyTime_firstPayload))
  unfold sampleBlocks
  simpa only [Function.comp_def, pack, binaryCodec] using h

theorem sampleBlocks_formula (request seed : Binary)
    (hN : 0 < decodeNat (firstPayload request)) :
    sampleBlocks (pack request seed) = natCodec.put (valueBits seed % decodeNat (firstPayload request)) := by
  simp only [sampleBlocks, firstPayload_pack, secondPayload_pack, positionalPayload_formula]
  apply BinaryNaturalDivision.remainderBlocks_accepted_exact _
    (block (firstPayload request)) [] (valueBits seed) (decodeNat (firstPayload request))
  · exact natCodec.get_put _ _
  · have hr : readBlock (block (firstPayload request)) = some (firstPayload request, []) := by
      simpa using readBlock_block_append (firstPayload request) []
    simp only [natCodec, hr, Option.map_some]
  · exact hN

/-- Unary precision is present in the original request bitlength. -/
def samplingRequest (N precision : ℕ) : Binary := natCodec.put N ++ block (List.replicate precision true)

@[simp] theorem request_modulus (N precision : ℕ) :
    decodeNat (firstPayload (samplingRequest N precision)) = N := by
  change decodeNat (firstPayload (pack (encodeNat N) (List.replicate precision true))) = N
  simp

theorem request_precision_le_length (N precision : ℕ) :
    precision ≤ (samplingRequest N precision).length := by
  simp only [samplingRequest, natCodec, List.length_append, length_block, List.length_replicate]
  omega

attribute [local irreducible] sampleBlocks

/-- The same deterministic finite machine supports every polynomial coin
budget. The time certificate charges the entire explicitly framed seed. -/
noncomputable def samplingAlgorithm (coins : Polynomial ℕ) : RandomizedBitAlgorithm := by
  classical
  let M := Classical.choose bitPolyTime_sampleBlocks
  let p := Classical.choose (Classical.choose_spec bitPolyTime_sampleBlocks)
  have hM : ∀ bits, Nonempty (M.OutputsWithin bits (sampleBlocks bits) (p.eval bits.length)) :=
    Classical.choose_spec (Classical.choose_spec bitPolyTime_sampleBlocks)
  refine
    { machine := M
      time := p.comp (2 * Polynomial.X + 2 * coins + 2)
      coins := coins
      output := fun request seed => sampleBlocks (pack request (seedBits seed))
      runs := ?_ }
  intro request seed
  have h := hM (pack request (seedBits seed))
  have hlength : (pack request (seedBits seed)).length =
      2 * request.length + 2 * coins.eval request.length + 2 := by
    simp only [pack, List.length_append, length_block, seedBits, List.length_ofFn]
    omega
  rw [hlength] at h
  simpa only [Codec.pair, binaryCodec, pack, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] using h

@[simp] theorem samplingAlgorithm_coins (coins : Polynomial ℕ) :
    (samplingAlgorithm coins).coins = coins := rfl

@[simp] theorem samplingAlgorithm_output (coins : Polynomial ℕ) (request : Binary)
    (seed : Seed ((samplingAlgorithm coins).coins.eval request.length)) :
    (samplingAlgorithm coins).output request seed = sampleBlocks (pack request (seedBits seed)) := rfl

/-- A single uniform algorithm uses one coin per request bit. Unary
precision `m` therefore receives at least `m` genuine fair coins. -/
noncomputable def uniformSampler : RandomizedBitAlgorithm := samplingAlgorithm Polynomial.X

/-- An exact-`m`-coin instance of the very same deterministic finite machine. -/
noncomputable def precisionSampler (m : ℕ) : RandomizedBitAlgorithm := samplingAlgorithm (Polynomial.C m)

end AdditiveDichotomyRebuild.BinaryFiniteCoinSampling
