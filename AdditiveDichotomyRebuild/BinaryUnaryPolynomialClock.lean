import AdditiveDichotomyRebuild.BinaryUnaryClockMultiplication

/-! Fixed-degree polynomial physical clocks, built with actual unary clock
multiplication. Natural parameters are fixed program constants. -/
namespace AdditiveDichotomyRebuild.BinaryUnaryPolynomialClock
open ComputationalBitModel BinaryUnaryClockMultiplication
open BinaryNaturalPower (pack)
open BinaryNaturalDivision (bitPolyTime_const)

set_option backward.isDefEq.respectTransparency false

def powerClock : ℕ → Binary → Binary
  | 0, _ => [true]
  | d+1, bits => multiplyClocks (pack (powerClock d bits) bits)

theorem bitPolyTime_powerClock (d : ℕ) : BitPolyTime (powerClock d) := by
  induction d with
  | zero => exact bitPolyTime_const [true]
  | succ d ih =>
    change BitPolyTime (fun bits => multiplyClocks (pack (powerClock d bits) bits))
    simpa only [Function.comp_def,pack,binaryCodec,id_eq] using
      bitPolyTime_multiplyClocks.comp (ih.pair bitPolyTime_id)

theorem powerClock_formula (d : ℕ) (bits : Binary) :
    powerClock d bits = List.replicate (bits.length^d) true := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [powerClock,multiplyClocks_pack,ih,List.length_replicate,pow_succ]

def polynomialClock (C d : ℕ) (bits : Binary) : Binary :=
  multiplyClocks (pack (List.replicate C true) (powerClock d bits))

theorem bitPolyTime_polynomialClock (C d : ℕ) : BitPolyTime (polynomialClock C d) := by
  unfold polynomialClock
  simpa only [Function.comp_def,pack,binaryCodec] using
    bitPolyTime_multiplyClocks.comp ((bitPolyTime_const (List.replicate C true)).pair
      (bitPolyTime_powerClock d))

theorem polynomialClock_formula (C d : ℕ) (bits : Binary) :
    polynomialClock C d bits = List.replicate (C*bits.length^d) true := by
  simp only [polynomialClock,multiplyClocks_pack,List.length_replicate,powerClock_formula]

@[simp] theorem polynomialClock_length (C d : ℕ) (bits : Binary) :
    (polynomialClock C d bits).length = C*bits.length^d := by
  simp [polynomialClock_formula]

end AdditiveDichotomyRebuild.BinaryUnaryPolynomialClock
