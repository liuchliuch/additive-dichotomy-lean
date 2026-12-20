import AdditiveDichotomyRebuild.BinaryProductStateInitializationLoop
import AdditiveDichotomyRebuild.BinaryUnaryFixedPrecisionUpdateCore

/-! Exact computational-basis initialization at common precision `m+2`.
The request is `pack clock inputBits`; every physical input bit creates
one canonical vector-code payload in the output array stream. -/
namespace AdditiveDichotomyRebuild.BinaryProductStateInitialization

open ComputationalBitModel Computability BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryIntegerArithmetic BinaryComplexFixedPrecision
open BinaryUnaryFixedPrecisionUpdate (VectorData vectorCodec vectorValue)
open BinaryFramedListFold (stream)

def basisData (m : ℕ) (b : Bool) : VectorData :=
  if b then ((0, 0), ((2 : ℤ) ^ (m + 2), 0)) else (((2 : ℤ) ^ (m + 2), 0), (0, 0))

def scaleOutput (bits : Binary) : Binary :=
  pack [false] (BinaryNaturalPower.powerPayload
    (pack (encodeNat 2) (firstPayload bits ++ [true, true])))

theorem bitPolyTime_scaleOutput : BitPolyTime scaleOutput := by
  have hclock := (BinarySuffixMachine.bitPolyTime_append_fixed [true, true]).comp bitPolyTime_firstPayload
  have hp := BinaryNaturalPower.bitPolyTime_powerPayload.comp ((bitPolyTime_const (encodeNat 2)).pair hclock)
  have h := (bitPolyTime_const [false]).pair hp
  unfold scaleOutput
  simpa only [Function.comp_def, pack, binaryCodec] using h

theorem scaleOutput_formula (bits : Binary) :
    scaleOutput bits = integerCodec.put ((2 : ℤ) ^ ((firstPayload bits).length + 2)) := by
  have hn : ¬(2 : ℤ) ^ ((firstPayload bits).length + 2) < 0 := not_lt_of_ge (by positivity)
  simp only [scaleOutput, BinaryNaturalPower.powerPayload_formula, firstPayload_pack,
    secondPayload_pack, decode_encodeNat, List.length_append, List.length_cons,
    List.length_nil, Nat.zero_add, integerCodec_put, hn, decide_false, Int.natAbs_pow]
  rfl

def zeroOutput (bits : Binary) : Binary :=
  scaleOutput bits ++ integerCodec.put 0 ++ integerCodec.put 0 ++ integerCodec.put 0
def oneOutput (bits : Binary) : Binary :=
  integerCodec.put 0 ++ integerCodec.put 0 ++ scaleOutput bits ++ integerCodec.put 0

theorem bitPolyTime_zeroOutput : BitPolyTime zeroOutput :=
  ((bitPolyTime_scaleOutput.append (bitPolyTime_const (integerCodec.put 0))).append
    (bitPolyTime_const (integerCodec.put 0))).append (bitPolyTime_const (integerCodec.put 0))
theorem bitPolyTime_oneOutput : BitPolyTime oneOutput :=
  (((bitPolyTime_const (integerCodec.put 0)).append (bitPolyTime_const (integerCodec.put 0))).append
    bitPolyTime_scaleOutput).append (bitPolyTime_const (integerCodec.put 0))

theorem zeroOutput_formula (bits : Binary) :
    zeroOutput bits = vectorCodec.put (basisData (firstPayload bits).length false) := by
  simp only [zeroOutput, scaleOutput_formula, basisData, Bool.false_eq_true, ite_false,
    vectorCodec, pairCodec, Codec.pair, List.append_assoc]
theorem oneOutput_formula (bits : Binary) :
    oneOutput bits = vectorCodec.put (basisData (firstPayload bits).length true) := by
  simp only [oneOutput, scaleOutput_formula, basisData, ite_true,
    vectorCodec, pairCodec, Codec.pair, List.append_assoc]

def initializeOutput (bits : Binary) : Binary :=
  BinaryFramedArray.accumulator (unaryIteration mapStep
    (pack (BinaryFramedArray.state (zeroOutput bits) (oneOutput bits) [] (secondPayload bits))
      (BinaryUnaryLengthMachine.lengthClock (secondPayload bits))))

theorem bitPolyTime_initialize : BitPolyTime initializeOutput := by
  have hstate := BinaryFramedArray.bitPolyTime_state bitPolyTime_zeroOutput bitPolyTime_oneOutput
    (bitPolyTime_const []) bitPolyTime_secondPayload
  have hinput := hstate.pair
    (BinaryUnaryLengthMachine.bitPolyTime_lengthClock.comp bitPolyTime_secondPayload)
  have h := BinaryFramedArray.bitPolyTime_accumulator.comp (bitPolyTime_mapLoop.comp hinput)
  unfold initializeOutput
  simpa only [Function.comp_def, pack, binaryCodec] using h

/-- Total semantics includes every malformed request via the actual total
decoders; the raw basis bitstring itself has no syntax restriction. -/
theorem initialize_formula (bits : Binary) :
    initializeOutput bits = stream ((secondPayload bits).map
      (fun b => vectorCodec.put (basisData (firstPayload bits).length b))) := by
  simp only [initializeOutput, unaryIteration, firstPayload_pack, secondPayload_pack,
    BinaryUnaryLengthMachine.lengthClock_length, mapLoop_done _ _ _ _ _ le_rfl,
    BinaryFramedArray.accumulator_state, List.nil_append,
    zeroOutput_formula, oneOutput_formula, mapped, stream, List.flatMap_map]
  congr 1
  funext b
  cases b <;> rfl

theorem initialize_pack (clock x : Binary) :
    initializeOutput (pack clock x) = stream (x.map (fun b => vectorCodec.put (basisData clock.length b))) := by
  rw [initialize_formula, firstPayload_pack, secondPayload_pack]

theorem encodeNat_two_pow_length (m : ℕ) : (encodeNat (2 ^ m)).length ≤ m + 1 := by
  apply BinaryNaturalPower.canonical_length_le _ (BinaryAdditionMachine.canonical_encodeNat _)
  rw [BinaryAdditionMachine.valueBits_encodeNat, pow_succ]
  have hp : 0 < (2 : ℕ) ^ m := by positivity
  omega

theorem scaleOutput_length (bits : Binary) :
    (scaleOutput bits).length ≤ 2 * (firstPayload bits).length + 10 := by
  have h := encodeNat_two_pow_length ((firstPayload bits).length + 2)
  simp only [scaleOutput, BinaryNaturalPower.powerPayload_formula, firstPayload_pack,
    secondPayload_pack, decode_encodeNat, List.length_append, List.length_cons,
    List.length_nil, Nat.zero_add]
  simp only [pack, List.length_append, length_block, List.length_cons, List.length_nil]
  norm_num only at ⊢
  omega

theorem vectorCodec_basisData_length (m : ℕ) (b : Bool) :
    (vectorCodec.put (basisData m b)).length ≤ 2 * m + 22 := by
  let bits : Binary := pack (List.replicate m true) []
  have hl : (firstPayload bits).length = m := by simp [bits]
  have hs := scaleOutput_length bits
  rw [hl] at hs
  have hz : (integerCodec.put 0).length = 4 := by decide
  cases b
  · rw [← hl, ← zeroOutput_formula]
    simp only [zeroOutput, List.length_append, hz]
    omega
  · rw [← hl, ← oneOutput_formula]
    simp only [oneOutput, List.length_append, hz]
    omega

theorem basis_stream_length (m : ℕ) (x : Binary) :
    (stream (x.map (fun b => vectorCodec.put (basisData m b)))).length ≤ x.length * (4 * m + 45) := by
  induction x with
  | nil => simp
  | cons b x ih =>
      have hb := vectorCodec_basisData_length m b
      simp only [List.map_cons, BinaryFramedListFold.stream_cons, List.length_append,
        length_block, List.length_cons]
      nlinarith

/-- Explicit polynomial output length, derived from the actual finite
vector encoding and physical input bits, not a supplied growth premise. -/
theorem initialize_length (bits : Binary) :
    (initializeOutput bits).length ≤ bits.length * (4 * bits.length + 45) := by
  rw [initialize_formula]
  have h := basis_stream_length (firstPayload bits).length (secondPayload bits)
  have hc := BinaryNaturalPower.firstPayload_length_le bits
  have hx := BinaryNaturalPower.secondPayload_length_le bits
  exact h.trans (Nat.mul_le_mul hx (by omega))

theorem basisData_zero_coordinate (m : ℕ) (b : Bool) :
    vectorValue (basisData m b) (m + 2) 0 = if b then 0 else 1 := by
  have hp : (2 : ℝ) ^ (m + 2) ≠ 0 := by positivity
  cases b <;> simp [basisData, vectorValue, value, BinaryDyadicFixedPrecision.fixedValue, hp]

theorem basisData_one_coordinate (m : ℕ) (b : Bool) :
    vectorValue (basisData m b) (m + 2) 1 = if b then 1 else 0 := by
  have hp : (2 : ℝ) ^ (m + 2) ≠ 0 := by positivity
  cases b <;> simp [basisData, vectorValue, value, BinaryDyadicFixedPrecision.fixedValue, hp]

/-- Preserve the supplied precision clock and extract the circuit's full
input basis word from its actual second escaped block. -/
def initializeInstance (bits : Binary) : Binary :=
  initializeOutput (pack (firstPayload bits) (secondPayload (secondPayload bits)))

theorem bitPolyTime_initializeInstance : BitPolyTime initializeInstance := by
  have h := bitPolyTime_initialize.comp
    (bitPolyTime_firstPayload.pair (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload))
  unfold initializeInstance
  simpa only [Function.comp_def, pack, binaryCodec] using h

theorem initializeInstance_encoded {S : Signature} (clock : Binary) (i : Instance S) :
    initializeInstance (pack clock (encodeInstance i)) =
      stream (i.val.2.1.map (fun b => vectorCodec.put (basisData clock.length b))) := by
  have hx : secondPayload (encodeInstance i) = i.val.2.1 := by
    simp only [encodeInstance, rawCodec, Codec.pair, natCodec, binaryCodec, secondPayload,
      afterFirstBlock_block_append, firstPayload_block_append]
  rw [initializeInstance, firstPayload_pack, secondPayload_pack, hx, initialize_pack]

end AdditiveDichotomyRebuild.BinaryProductStateInitialization
