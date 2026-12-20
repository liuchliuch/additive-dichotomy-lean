import AdditiveDichotomyRebuild.BinaryFramedListFold

/-! Multiplication of two physical unary clock lengths. No binary number
is expanded into unary. An actual loop appends one stored clock per token
of the second clock, with an internally proved quadratic size bound. -/
namespace AdditiveDichotomyRebuild.BinaryUnaryClockMultiplication

open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryUnaryLengthMachine BitMachineComposition
set_option backward.isDefEq.respectTransparency false

def repeatStep (bits : Binary) : Binary :=
  pack (firstPayload bits) (secondPayload bits ++ firstPayload bits)

theorem bitPolyTime_repeatStep : BitPolyTime repeatStep :=
  bitPolyTime_firstPayload.pair (bitPolyTime_secondPayload.append bitPolyTime_firstPayload)

theorem firstPayload_iterate (bits : Binary) (count : ℕ) :
    firstPayload (repeatStep^[count] bits) = firstPayload bits := by
  induction count with
  | zero => rfl
  | succ count ih => rw [Function.iterate_succ_apply']; simp only [repeatStep, firstPayload_pack, ih]

theorem secondPayload_iterate_length (bits : Binary) (count : ℕ) :
    (secondPayload (repeatStep^[count] bits)).length =
      (secondPayload bits).length + count * (firstPayload bits).length := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Function.iterate_succ_apply']
    simp only [repeatStep, secondPayload_pack, List.length_append, ih, firstPayload_iterate]
    simp only [Nat.add_mul, Nat.one_mul]
    omega

theorem repeatStep_intermediateSize :
    PolynomialIntermediateSize repeatStep (2*Polynomial.X^2+4*Polynomial.X+2) := by
  intro bits count stage hs
  have ha := BinaryNaturalPower.firstPayload_length_le bits
  have hb := BinaryNaturalPower.secondPayload_length_le bits
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_X]
  cases stage with
  | zero => simp; nlinarith
  | succ stage =>
    rw [Function.iterate_succ_apply']
    simp only [repeatStep, pack, List.length_append, length_block]
    rw [firstPayload_iterate, secondPayload_iterate_length]
    have hm := Nat.mul_le_mul hs ha
    nlinarith

theorem repeatStep_pack_clock (clock acc : Binary) (count : ℕ)
    (hclock : clock = List.replicate clock.length true)
    (hacc : acc = List.replicate acc.length true) :
    secondPayload (repeatStep^[count] (pack clock acc)) =
      List.replicate (acc.length + count*clock.length) true := by
  induction count with
  | zero => simpa only [Function.iterate_zero_apply, secondPayload_pack, zero_mul, add_zero] using hacc
  | succ count ih =>
    rw [Function.iterate_succ_apply']
    simp only [repeatStep, secondPayload_pack, firstPayload_iterate, firstPayload_pack, ih]
    rw [hclock, ← List.replicate_add]
    congr 1
    simp only [List.length_replicate, Nat.add_mul, Nat.one_mul]
    omega

def iterationInput (bits : Binary) : Binary :=
  pack (pack (lengthClock (firstPayload bits)) []) (secondPayload bits)

def multiplyClocks (bits : Binary) : Binary :=
  secondPayload (unaryIteration repeatStep (iterationInput bits))

theorem bitPolyTime_iterationInput : BitPolyTime iterationInput :=
  ((bitPolyTime_lengthClock.comp bitPolyTime_firstPayload).pair (bitPolyTime_const [])).pair
    bitPolyTime_secondPayload

theorem bitPolyTime_multiplyClocks : BitPolyTime multiplyClocks := by
  unfold multiplyClocks
  have hloop := bitPolyTime_repeatStep.unaryIteration _ repeatStep_intermediateSize
  simpa only [Function.comp_def] using bitPolyTime_secondPayload.comp
    (hloop.comp bitPolyTime_iterationInput)

theorem multiplyClocks_formula (bits : Binary) :
    multiplyClocks bits = List.replicate
      ((firstPayload bits).length * (secondPayload bits).length) true := by
  simp only [multiplyClocks, unaryIteration, iterationInput, firstPayload_pack, secondPayload_pack]
  rw [repeatStep_pack_clock _ _ _ (by simp [lengthClock]) rfl]
  simp only [List.length_nil, lengthClock_length, zero_add, Nat.mul_comm]

@[simp] theorem multiplyClocks_pack (a b : Binary) :
    multiplyClocks (pack a b) = List.replicate (a.length*b.length) true := by
  simp only [multiplyClocks_formula, firstPayload_pack, secondPayload_pack]

end AdditiveDichotomyRebuild.BinaryUnaryClockMultiplication
