import AdditiveDichotomyRebuild.BinaryAlgebraicComplexFixedPrecisionShrink

/-! Disk-safe actual common-precision approximations to fixed algebraic
complex constants. Two guard tokens precede source approximation; four
tokens specify the shared output exponent. Exact denominator `2^M + 4`
implements contraction, then actual rational-to-dyadic machines round both
coordinates toward zero. No root code or arithmetic-runtime premise remains. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicComplexFixedPrecision

open ComputationalBitModel Computability BinaryIntegerArithmetic
open BinaryComplexFixedPrecision (Numerator pairCodec value)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const sumPayload_pack)
noncomputable section

def guardClock (bits : Binary) : Binary := bits ++ [true, true]
def targetClock (bits : Binary) : Binary := bits ++ [true, true, true, true]

@[simp] theorem guardClock_length (bits : Binary) : (guardClock bits).length = bits.length + 2 := by
  simp only [guardClock, List.length_append, List.length_cons, List.length_nil]
@[simp] theorem targetClock_length (bits : Binary) : (targetClock bits).length = bits.length + 4 := by
  simp only [targetClock, List.length_append, List.length_cons, List.length_nil]

def guardedPair (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) : Binary :=
  pairOutput z hz (guardClock bits)

def realNumeratorOutput (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) : Binary :=
  RationalToDyadic.normalizedNumerator (guardedPair z hz bits)

def imagNumeratorOutput (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) : Binary :=
  RationalToDyadic.normalizedNumerator (afterInteger (guardedPair z hz bits))

def denominatorPayload (bits : Binary) : Binary :=
  BinaryNaturalAddition.sumPayload (pack
    (BinaryNaturalPower.powerPayload (pack (encodeNat 2) (targetClock bits))) (encodeNat 4))

def roundCoordinate (f : Binary → Binary) (bits : Binary) : Binary :=
  RationalToDyadic.normalizedNumerator (RationalToDyadic.output
    (f bits ++ (block (denominatorPayload bits) ++ block (targetClock bits))))

def diskPairOutput (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) : Binary :=
  roundCoordinate (realNumeratorOutput z hz) bits ++ roundCoordinate (imagNumeratorOutput z hz) bits

def diskNumerator (z : ℂ) (hz : IsAlgebraic ℚ z) (precision : ℕ) : Numerator :=
  shrinkPair (commonNumerator z hz (precision + 2)) (precision + 4)

theorem bitPolyTime_guardClock : BitPolyTime guardClock := BinarySuffixMachine.bitPolyTime_append_fixed _
theorem bitPolyTime_targetClock : BitPolyTime targetClock := BinarySuffixMachine.bitPolyTime_append_fixed _

theorem bitPolyTime_guardedPair (z : ℂ) (hz : IsAlgebraic ℚ z) : BitPolyTime (guardedPair z hz) := by
  unfold guardedPair
  simpa only [Function.comp_def] using (bitPolyTime_pairOutput z hz).comp bitPolyTime_guardClock

theorem bitPolyTime_realNumeratorOutput (z : ℂ) (hz : IsAlgebraic ℚ z) :
    BitPolyTime (realNumeratorOutput z hz) := by
  unfold realNumeratorOutput
  simpa only [Function.comp_def] using RationalToDyadic.bitPolyTime_normalizedNumerator.comp
    (bitPolyTime_guardedPair z hz)

theorem bitPolyTime_imagNumeratorOutput (z : ℂ) (hz : IsAlgebraic ℚ z) :
    BitPolyTime (imagNumeratorOutput z hz) := by
  unfold imagNumeratorOutput
  simpa only [Function.comp_def] using RationalToDyadic.bitPolyTime_normalizedNumerator.comp
    (bitPolyTime_afterInteger.comp (bitPolyTime_guardedPair z hz))

theorem bitPolyTime_denominatorPayload : BitPolyTime denominatorPayload := by
  unfold denominatorPayload
  simpa only [Function.comp_def, pack, binaryCodec] using BinaryNaturalAddition.bitPolyTime_sumPayload.comp
    ((BinaryNaturalPower.bitPolyTime_powerPayload.comp
      ((bitPolyTime_const (encodeNat 2)).pair bitPolyTime_targetClock)).pair (bitPolyTime_const (encodeNat 4)))

theorem bitPolyTime_roundCoordinate {f : Binary → Binary} (hf : BitPolyTime f) :
    BitPolyTime (roundCoordinate f) := by
  unfold roundCoordinate
  simpa only [Function.comp_def] using RationalToDyadic.bitPolyTime_normalizedNumerator.comp
    (RationalToDyadic.bitPolyTime_output.comp
      (hf.append ((BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_denominatorPayload).append
        (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_targetClock))))

/-- The actual finite runtime theorem needs algebraicity only to select
the fixed source machine; unit-disk membership is not a runtime premise. -/
theorem bitPolyTime_diskPairOutput (z : ℂ) (hz : IsAlgebraic ℚ z) : BitPolyTime (diskPairOutput z hz) := by
  unfold diskPairOutput
  exact (bitPolyTime_roundCoordinate (bitPolyTime_realNumeratorOutput z hz)).append
    (bitPolyTime_roundCoordinate (bitPolyTime_imagNumeratorOutput z hz))

theorem guardedPair_formula (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) :
    guardedPair z hz bits = pairCodec.put (commonNumerator z hz (bits.length + 2)) := by
  rw [guardedPair, pairOutput_formula, guardClock_length]

theorem realNumeratorOutput_formula (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) :
    realNumeratorOutput z hz bits = integerCodec.put (commonNumerator z hz (bits.length + 2)).1 := by
  rw [realNumeratorOutput, guardedPair_formula, RationalToDyadic.normalizedNumerator_formula]
  exact congrArg integerCodec.put (integerCodec_get_parts _ _ _
    (integerCodec.get_put (commonNumerator z hz (bits.length + 2)).1
      (integerCodec.put (commonNumerator z hz (bits.length + 2)).2))).1

theorem imagNumeratorOutput_formula (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) :
    imagNumeratorOutput z hz bits = integerCodec.put (commonNumerator z hz (bits.length + 2)).2 := by
  let a := commonNumerator z hz (bits.length + 2)
  have ht : afterInteger (pairCodec.put a) = integerCodec.put a.2 :=
    (integerCodec_get_parts _ _ _ (integerCodec.get_put a.1 (integerCodec.put a.2))).2
  have hv : partsValue (integerCodec.put a.2) = a.2 :=
    (integerCodec_get_parts _ [] a.2 (by simpa using integerCodec.get_put a.2 [])).1
  rw [imagNumeratorOutput, guardedPair_formula, ht, RationalToDyadic.normalizedNumerator_formula, hv]

theorem denominatorPayload_formula (bits : Binary) :
    denominatorPayload bits = encodeNat (2 ^ (targetClock bits).length + 4) := by
  simp only [denominatorPayload, sumPayload_pack, BinaryNaturalPower.powerPayload_formula,
    firstPayload_pack, secondPayload_pack, decode_encodeNat]

theorem roundCoordinate_formula (f : Binary → Binary) (bits : Binary) (a : ℤ)
    (hf : f bits = integerCodec.put a) :
    roundCoordinate f bits = integerCodec.put
      (roundRational a (2 ^ (targetClock bits).length + 4) (targetClock bits).length) := by
  rw [roundCoordinate, hf, denominatorPayload_formula]
  change RationalToDyadic.normalizedNumerator (RationalToDyadic.output
    (integerCodec.put a ++ (natCodec.put (2 ^ (targetClock bits).length + 4) ++ block (targetClock bits)))) = _
  have h := RationalToDyadic.output_accepted_exact
    (integerCodec.put a ++ (natCodec.put (2 ^ (targetClock bits).length + 4) ++ block (targetClock bits)))
    (natCodec.put (2 ^ (targetClock bits).length + 4) ++ block (targetClock bits))
    (block (targetClock bits)) [] a (2 ^ (targetClock bits).length + 4) (targetClock bits)
    (integerCodec.get_put a _) (natCodec.get_put _ _)
    (by simpa using readBlock_block_append (targetClock bits) []) (by positivity)
  rw [h]
  exact normalizedNumerator_dyadic_accepted _ [] _ (by simpa using (dyadicCodec.get_put
    (RationalToDyadic.approximation a (2 ^ (targetClock bits).length + 4) (targetClock bits).length) []))

theorem diskPairOutput_formula (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) :
    diskPairOutput z hz bits = pairCodec.put (diskNumerator z hz bits.length) := by
  rw [diskPairOutput,
    roundCoordinate_formula _ _ _ (realNumeratorOutput_formula z hz bits),
    roundCoordinate_formula _ _ _ (imagNumeratorOutput_formula z hz bits), targetClock_length]
  rfl

theorem guard_error_budget (precision : ℕ) :
    (2 : ℝ) ^ (-((precision + 2 : ℕ) : ℤ)) = 4 / (2 : ℝ) ^ (precision + 4) := by
  simp only [zpow_neg, zpow_natCast, pow_add]
  norm_num
  field_simp
  norm_num

theorem final_error_budget (precision : ℕ) :
    2 * (4 / (2 : ℝ) ^ (precision + 4)) + 2 / (2 : ℝ) ^ (precision + 4) ≤
      (2 : ℝ) ^ (-(precision : ℤ)) := by
  have he : 2 * (4 / (2 : ℝ) ^ (precision + 4)) + 2 / (2 : ℝ) ^ (precision + 4) =
      (10 / 16 : ℝ) * (1 / (2 : ℝ) ^ precision) := by
    rw [pow_add]
    norm_num
    ring
  rw [he, zpow_neg, zpow_natCast, ← one_div]
  calc
    (10 / 16 : ℝ) * (1 / (2 : ℝ) ^ precision) ≤ 1 * (1 / (2 : ℝ) ^ precision) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := one_mul _

theorem diskNumerator_safe (z : ℂ) (hz : IsAlgebraic ℚ z) (hunit : ‖z‖ ≤ 1) (bits : Binary) :
    ‖value (diskNumerator z hz bits.length) (bits.length + 4)‖ ≤ 1 ∧
      ‖value (diskNumerator z hz bits.length) (bits.length + 4) - z‖ ≤
        (2 : ℝ) ^ (-(bits.length : ℤ)) := by
  have hsource := commonNumerator_error z hz (guardClock bits)
  rw [guardClock_length, guard_error_budget] at hsource
  have hs := shrinkPair_safe (commonNumerator z hz (bits.length + 2)) (bits.length + 4) z hunit hsource
  exact ⟨hs.1, hs.2.trans (final_error_budget bits.length)⟩

/-- A fixed algebraic unit-disk source produces a canonical signed pair
at exact common exponent `input.length + 4`, stays in the unit disk, and
has error at most `2^(-input.length)`. All finite numeric data are internal. -/
theorem diskPairOutput_correct (z : ℂ) (hz : IsAlgebraic ℚ z) (hunit : ‖z‖ ≤ 1) (bits : Binary) :
    ∃ a : Numerator, pairCodec.decode (diskPairOutput z hz bits) = some a ∧
      ‖value a (bits.length + 4)‖ ≤ 1 ∧
      ‖value a (bits.length + 4) - z‖ ≤ (2 : ℝ) ^ (-(bits.length : ℤ)) := by
  refine ⟨diskNumerator z hz bits.length, ?_, diskNumerator_safe z hz hunit bits⟩
  rw [diskPairOutput_formula]
  exact pairCodec.decode_put _

end
end AdditiveDichotomyRebuild.BinaryAlgebraicComplexFixedPrecision
