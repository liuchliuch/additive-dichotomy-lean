import AdditiveDichotomyRebuild.CommutatorRefinementSchedule
import AdditiveDichotomyRebuild.RationalToDyadicPrimitives
import AdditiveDichotomyRebuild.BinaryUnaryPolynomialClock

/-! Physical recursion depth and a polynomial supply of work tokens for
the native compiler. Depth counts the significant bits of the requested
inverse accuracy; the branching factor is fixed in the program. -/
namespace AdditiveDichotomyRebuild.NativeCompilerClocks

open ComputationalBitModel Computability CommutatorRefinementSchedule
open BinaryUnaryLengthMachine BinaryUnaryPolynomialClock
open BinaryNaturalDivision (bitPolyTime_const)

set_option backward.isDefEq.respectTransparency false

theorem encodeNat_length_refinementDepth (k : ℕ) :
    (encodeNat k).length = refinementDepth k := by
  apply Nat.le_antisymm
  · apply BinaryNaturalPower.canonical_length_le _
      (BinaryAdditionMachine.canonical_encodeNat _)
    rw [BinaryAdditionMachine.valueBits_encodeNat]
    exact Nat.lt_of_succ_le (inverse_accuracy_le_power k)
  · unfold refinementDepth
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have h := BinaryNaturalPower.valueBits_lt_two_pow_length (encodeNat k)
    rw [BinaryAdditionMachine.valueBits_encodeNat] at h
    exact Nat.succ_le_of_lt h

def depthClock (bits : Binary) : Binary :=
  lengthClock (RationalToDyadic.lengthPayload bits)

theorem bitPolyTime_depthClock : BitPolyTime depthClock :=
  bitPolyTime_lengthClock.comp RationalToDyadic.bitPolyTime_lengthPayload

@[simp] theorem depthClock_length (bits : Binary) :
    (depthClock bits).length = refinementDepth bits.length := by
  simp only [depthClock, lengthClock_length, RationalToDyadic.lengthPayload_formula,
    encodeNat_length_refinementDepth]

def incrementClock (bits : Binary) : Binary := bits ++ [true]

theorem bitPolyTime_incrementClock : BitPolyTime incrementClock :=
  bitPolyTime_id.append (bitPolyTime_const [true])

@[simp] theorem incrementClock_length (bits : Binary) :
    (incrementClock bits).length = bits.length + 1 := by
  simp [incrementClock]

/-- A fixed exponent for the branching recurrence and continuation
operations.  The output itself is unary. -/
def fuelDegree (children : ℕ) : ℕ := Nat.clog 2 (children + 4)

def fuelClock (children : ℕ) (bits : Binary) : Binary :=
  polynomialClock (2 ^ fuelDegree children) (fuelDegree children) (incrementClock bits)

theorem bitPolyTime_fuelClock (children : ℕ) : BitPolyTime (fuelClock children) := by
  unfold fuelClock
  simpa only [Function.comp_def] using
    (bitPolyTime_polynomialClock (2 ^ fuelDegree children) (fuelDegree children)).comp
      bitPolyTime_incrementClock

@[simp] theorem fuelClock_length (children : ℕ) (bits : Binary) :
    (fuelClock children bits).length = (2 * (bits.length + 1)) ^ fuelDegree children := by
  rw [fuelClock, polynomialClock_length, incrementClock_length, mul_pow]

theorem cost_le_branching_power (children : ℕ) (cost : ℕ → ℕ)
    (hzero : cost 0 ≤ 1) (hstep : ∀ j, cost (j + 1) ≤ (children + 1) * cost j + 3)
    (depth : ℕ) : cost depth ≤ (children + 4) ^ depth := by
  induction depth with
  | zero => simpa only [pow_zero] using hzero
  | succ j ih =>
    have hpositive : 1 ≤ (children + 4) ^ j := Nat.one_le_pow j _ (by omega)
    calc
      cost (j + 1) ≤ (children + 1) * cost j + 3 := hstep j
      _ ≤ (children + 1) * ((children + 4) ^ j) + 3 * ((children + 4) ^ j) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) (by omega)
      _ = (children + 4) ^ (j + 1) := by rw [pow_succ]; ring

theorem fuelClock_sufficient (children : ℕ) (cost : ℕ → ℕ)
    (hzero : cost 0 ≤ 1) (hstep : ∀ j, cost (j + 1) ≤ (children + 1) * cost j + 3)
    (bits : Binary) : cost (depthClock bits).length ≤ (fuelClock children bits).length := by
  rw [depthClock_length, fuelClock_length]
  calc
    cost (refinementDepth bits.length) ≤ (children + 4) ^ refinementDepth bits.length :=
      cost_le_branching_power children cost hzero hstep _
    _ ≤ (2 ^ fuelDegree children) ^ refinementDepth bits.length :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ = (2 ^ refinementDepth bits.length) ^ fuelDegree children := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (power_depth_le bits.length) _

end AdditiveDichotomyRebuild.NativeCompilerClocks
