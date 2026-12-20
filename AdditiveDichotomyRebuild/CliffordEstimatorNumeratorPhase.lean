import AdditiveDichotomyRebuild.CliffordCircuitEstimator
import AdditiveDichotomyRebuild.BinaryComplexFixedPrecisionCore

/-! The signed Pauli action needs no phase approximation. Its exact real
sign is encoded at the same dyadic exponent as the two endpoint products. -/
namespace AdditiveDichotomyRebuild.CliffordEstimatorNumerator
open GateSemantics ComputationalBitModel
open CliffordCircuitEstimator PauliSamplingCoordinates
open BinaryComplexFixedPrecision (Numerator value)
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

def signValue (negative : Bool) : ℂ := if negative then -1 else 1

def signNumerator (negative : Bool) (M : ℕ) : Numerator :=
  ((if negative then -((2^M : ℕ):ℤ) else ((2^M : ℕ):ℤ)),0)

theorem value_signNumerator (negative : Bool) (M : ℕ) :
    value (signNumerator negative M) M = signValue negative := by
  cases negative <;> simp [signNumerator,signValue,value,BinaryDyadicFixedPrecision.fixedValue]

theorem signValue_norm (negative : Bool) : ‖signValue negative‖ = 1 := by
  cases negative <;> simp [signValue]

theorem circuitPhase_cases (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    {n : ℕ} (c : Circuit G n) (p : PauliSamplingCoordinates.Label n) :
    circuitPhase V h c p = 1 ∨ circuitPhase V h c p = -1 := by
  rcases imageSign_cases (inFrame V (evaluate c))
    (circuit_inFrame_isClifford V h c) p with hp | hp
  · left
    simp only [circuitPhase,signedPhase,hp,Complex.ofReal_one]
  · right
    simp only [circuitPhase,signedPhase,hp,Complex.ofReal_neg,Complex.ofReal_one]

def phaseNegative (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    {n : ℕ} (c : Circuit G n) (p : PauliSamplingCoordinates.Label n) : Bool :=
  decide (circuitPhase V h c p = -1)

theorem signValue_phaseNegative (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    {n : ℕ} (c : Circuit G n) (p : PauliSamplingCoordinates.Label n) :
    signValue (phaseNegative G V h c p) = circuitPhase V h c p := by
  rcases circuitPhase_cases G V h c p with hp | hp <;> norm_num [phaseNegative,signValue,hp]

def phaseNumerator (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (clock : Binary) {n : ℕ} (c : Circuit G n) (p : PauliSamplingCoordinates.Label n) : Numerator :=
  signNumerator (phaseNegative G V h c p) (clock.length+4)

theorem phaseNumerator_value (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (clock : Binary) {n : ℕ} (c : Circuit G n) (p : PauliSamplingCoordinates.Label n) :
    value (phaseNumerator G V h clock c p) (clock.length+4) = circuitPhase V h c p := by
  rw [phaseNumerator,value_signNumerator,signValue_phaseNegative]

theorem phaseNumerator_norm (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (clock : Binary) {n : ℕ} (c : Circuit G n) (p : PauliSamplingCoordinates.Label n) :
    ‖value (phaseNumerator G V h clock c p) (clock.length+4)‖ ≤ 1 := by
  rw [phaseNumerator_value,circuitPhase_norm]

end
end AdditiveDichotomyRebuild.CliffordEstimatorNumerator
