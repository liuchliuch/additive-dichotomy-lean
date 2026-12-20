import AdditiveDichotomyRebuild.BinaryProductStateSize
import AdditiveDichotomyRebuild.BinaryUnaryClockMultiplication

/-! A concrete unary capacity word with exactly `n * (16*m + 113)`
tokens. Both `n` and `m` are charged by physical input words; no decoded
binary width or precision is expanded into an iteration clock. -/
namespace AdditiveDichotomyRebuild.BinaryProductStateSize

open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)

def repeatFixed : ℕ → Binary → Binary
  | 0, _ => []
  | k + 1, bits => bits ++ repeatFixed k bits

theorem bitPolyTime_repeatFixed (k : ℕ) : BitPolyTime (repeatFixed k) := by
  induction k with
  | zero => exact bitPolyTime_const []
  | succ k ih =>
      change BitPolyTime (fun bits => bits ++ repeatFixed k bits)
      exact bitPolyTime_id.append ih

theorem repeatFixed_length (k : ℕ) (bits : Binary) : (repeatFixed k bits).length = k * bits.length := by
  induction k with
  | zero => simp [repeatFixed]
  | succ k ih => simp only [repeatFixed, List.length_append, ih, Nat.succ_mul]; omega

def perWireClock (bits : Binary) : Binary :=
  repeatFixed 16 (firstPayload bits) ++ List.replicate 113 true

theorem bitPolyTime_perWireClock : BitPolyTime perWireClock := by
  have h := (BinarySuffixMachine.bitPolyTime_append_fixed (List.replicate 113 true)).comp
    ((bitPolyTime_repeatFixed 16).comp bitPolyTime_firstPayload)
  unfold perWireClock
  simpa only [Function.comp_def] using h

@[simp] theorem perWireClock_length (bits : Binary) :
    (perWireClock bits).length = 16 * (firstPayload bits).length + 113 := by
  simp only [perWireClock, List.length_append, repeatFixed_length, List.length_replicate]

def capClock (bits : Binary) : Binary :=
  BinaryUnaryClockMultiplication.multiplyClocks (pack (secondPayload bits) (perWireClock bits))

theorem bitPolyTime_capClock : BitPolyTime capClock := by
  have h := BinaryUnaryClockMultiplication.bitPolyTime_multiplyClocks.comp
    (bitPolyTime_secondPayload.pair bitPolyTime_perWireClock)
  unfold capClock
  simpa only [Function.comp_def, pack, binaryCodec] using h

theorem capClock_formula (bits : Binary) :
    capClock bits = List.replicate
      ((secondPayload bits).length * (16 * (firstPayload bits).length + 113)) true := by
  rw [capClock, BinaryUnaryClockMultiplication.multiplyClocks_pack, perWireClock_length]

@[simp] theorem capClock_length (bits : Binary) :
    (capClock bits).length = (secondPayload bits).length * (16 * (firstPayload bits).length + 113) := by
  rw [capClock_formula, List.length_replicate]

theorem capClock_pack (clock x : Binary) :
    capClock (pack clock x) = List.replicate (x.length * (16 * clock.length + 113)) true := by
  rw [capClock_formula, firstPayload_pack, secondPayload_pack]

end AdditiveDichotomyRebuild.BinaryProductStateSize
