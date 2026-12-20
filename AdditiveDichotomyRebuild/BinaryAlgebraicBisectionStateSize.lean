import AdditiveDichotomyRebuild.BinaryAlgebraicBisectionIntegerSize
import AdditiveDichotomyRebuild.BinaryAlgebraicBisectionCore

/-! Actual state bounds independent of the sign branch or step-machine
implementation. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicBisection

open ComputationalBitModel Computability BinaryIntegerArithmetic
open AdditiveDichotomyReconstruction.AlgebraicBisectionBits
set_option backward.isDefEq.respectTransparency false

theorem decodeState_fits (bits : Binary) :
    fitsState (2 * bits.length + 3) (decodeState bits) := by
  refine ⟨partsValue_fits bits, ?_, ?_⟩
  · exact fits_mono (by have := afterInteger_length_le bits; omega) (partsValue_fits _)
  · have hlen := (afterInteger_length_le (afterInteger bits)).trans (afterInteger_length_le bits)
    exact fits_mono (by omega) (partsValue_fits _)

theorem encodeState_length_of_fits {b : ℕ} {s : State} (hs : fitsState b s) :
    (encodeState s).length ≤ 6 * b + 18 := by
  obtain ⟨hl,hr,hd⟩ := hs
  have hll := integerCodec_length_of_fits hl
  have hrl := integerCodec_length_of_fits hr
  have hdl := integerCodec_length_of_fits hd
  simp only [encodeState,List.length_append]
  omega

/-- Either branch increases the shared signed-magnitude exponent by just
one, independently of the polynomial and of its sign-test result. -/
theorem nextState_iterate_fits (coeffs : List ℤ) {b : ℕ} {s : State}
    (hs : fitsState b s) (stage : ℕ) :
    fitsState (b + stage) ((nextState coeffs)^[stage] s) := by
  induction stage with
  | zero => simpa using hs
  | succ stage ih =>
      simpa only [Function.iterate_succ_apply',Nat.add_assoc] using nextState_fits coeffs ih

end AdditiveDichotomyRebuild.BinaryAlgebraicBisection
