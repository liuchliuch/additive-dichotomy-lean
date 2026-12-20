import AdditiveDichotomyRebuild.BinaryAlgebraicApproximationMachine
import AdditiveDichotomyRebuild.BinaryAlgebraicApproximationError
import AdditiveDichotomyRebuild.AlgebraicIntegerCode
import AdditiveDichotomyRebuild.AlgebraicFixedRootCode

/-! Every fixed real algebraic constant has an actual finite polynomial-time
dyadic approximator. Accepted root data, integer coefficient clearing, the
initial shared denominator, and the width offset are chosen internally as
fixed preprocessing. The sole varying input is a unary precision word. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicApproximation

open ComputationalBitModel BinaryAlgebraicBisection
open AlgebraicIntegerCode
open AdditiveDichotomyReconstruction.AlgebraicBisectionBits
open AdditiveDichotomyReconstruction.AlgebraicComplexCoordinates

def codeInitial (c : RealCode) : State := ofInterval c.interval

noncomputable def codeOutput (c : RealCode) : Binary → Binary :=
  machineOutput (integerCoefficients c.coefficients) (codeInitial c) (widthOffset c)

noncomputable def codeApproximation (c : RealCode) (precision : ℕ) : ComputationalBitModel.Dyadic :=
  dyadicApproximation (integerCoefficients c.coefficients) (codeInitial c) (widthOffset c) precision

/-- The supplied finite code is fixed in the machine; no acceptance or
isolation condition is used to assert the actual runtime bound. -/
theorem bitPolyTime_codeOutput (c : RealCode) : BitPolyTime (codeOutput c) :=
  bitPolyTime_machineOutput _ _ _

theorem codeOutput_formula (c : RealCode) (bits : Binary) :
    codeOutput c bits = dyadicCodec.put (codeApproximation c bits.length) :=
  machineOutput_formula _ _ _ _ (ofInterval_positive c.interval)

theorem codeApproximation_midpoint_error (c : RealCode) (precision : ℕ) :
    |(codeApproximation c precision).value - (c.approx (precision + widthOffset c) : ℝ)| ≤
      1 / (2 : ℝ) ^ (precision + 1) := by
  have h := dyadicApproximation_midpoint_error (integerCoefficients c.coefficients)
    (codeInitial c) (widthOffset c) precision (ofInterval_positive c.interval)
  have he : interval (refinedState (integerCoefficients c.coefficients)
      (codeInitial c) (widthOffset c) precision) =
      AdditiveDichotomyReconstruction.AlgebraicBisection.refine c.coefficients c.interval
        (precision + widthOffset c) := by
    rw [refinedState, refineZ_map_integerCoefficients_eq, codeInitial, refineZ_ofInterval]
  rw [he] at h
  exact h

/-- Exact decoding and final precision for every unary word, regardless
of its bit contents. Negative-zero and other noncanonical intermediate
input conventions are covered by the imported actual arithmetic machines. -/
theorem codeOutput_correct (c : RealCode) (x : ℝ) (hv : c.ValidFor x) (bits : Binary) :
    ∃ dy : ComputationalBitModel.Dyadic, dyadicCodec.decode (codeOutput c bits) = some dy ∧
      |dy.value - x| ≤ (2 : ℝ) ^ (-(bits.length : ℤ)) := by
  refine ⟨codeApproximation c bits.length, ?_, ?_⟩
  · rw [codeOutput_formula]
    exact dyadicCodec.decode_put _
  · exact dyadic_approximation_error_widthOffset c x hv bits.length _
      (codeApproximation_midpoint_error c bits.length)

/-- The code and all initialization constants come from algebraicity,
before the precision word is supplied. No root-isolation input is required. -/
noncomputable def algebraicOutput (x : ℝ) (hx : IsAlgebraic ℚ x) : Binary → Binary :=
  codeOutput (AlgebraicFixedRootCode.fixedRealCode x hx)

theorem bitPolyTime_algebraicOutput (x : ℝ) (hx : IsAlgebraic ℚ x) :
    BitPolyTime (algebraicOutput x hx) := bitPolyTime_codeOutput _

theorem algebraicOutput_correct (x : ℝ) (hx : IsAlgebraic ℚ x) (bits : Binary) :
    ∃ dy : ComputationalBitModel.Dyadic, dyadicCodec.decode (algebraicOutput x hx bits) = some dy ∧
      |dy.value - x| ≤ (2 : ℝ) ^ (-(bits.length : ℤ)) :=
  codeOutput_correct _ x (AlgebraicFixedRootCode.fixedRealCode_valid x hx) bits

/-- Actual bit-polynomial-time approximation of every fixed algebraic real.
Only algebraicity is assumed; numerical codes and runtime bounds are
constructed by the preceding fixed preprocessing and finite machines. -/
theorem exists_bitPolyTime_approximator (x : ℝ) (hx : IsAlgebraic ℚ x) :
    ∃ f : Binary → Binary, BitPolyTime f ∧ ∀ bits,
      ∃ dy : ComputationalBitModel.Dyadic, dyadicCodec.decode (f bits) = some dy ∧
        |dy.value - x| ≤ (2 : ℝ) ^ (-(bits.length : ℤ)) :=
  ⟨algebraicOutput x hx, bitPolyTime_algebraicOutput x hx, algebraicOutput_correct x hx⟩

end AdditiveDichotomyRebuild.BinaryAlgebraicApproximation
