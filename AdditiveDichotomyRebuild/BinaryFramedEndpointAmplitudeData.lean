import AdditiveDichotomyRebuild.BinaryAlgebraicBasisSamplingAlgorithm
import AdditiveDichotomyRebuild.BinaryMonomialPhaseCircuitMachine

/-! Disk-safe fixed algebraic entries and the stable rounded product for
the actual framed basis amplitude (V†)^⊗n[z,x]. -/
namespace AdditiveDichotomyRebuild.BinaryFramedEndpointAmplitude
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport
open CollectiveConservation MonomialCircuitEstimator
open BinaryAlgebraicBasisSampling (frame_row_mass)
open BinaryComplexFixedPrecision (Numerator value pairCodec)
open BinaryAlgebraicComplexFixedPrecision (diskNumerator diskNumerator_safe)
open ProductSimulationError (roundedProduct)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def entry (V : UnaryFrame) (x z : Bit) : ℂ := star (V.matrix x z)

theorem entry_algebraic (V : UnaryFrame) (hV : AlgebraicFrame V) (x z : Bit) :
    IsAlgebraic ℚ (entry V x z) := CollectiveConservation.algebraic_star (hV x z)

theorem entry_norm_le_one (V : UnaryFrame) (x z : Bit) : ‖entry V x z‖ ≤ 1 := by
  have h := frame_row_mass V x
  fin_cases z <;> simp only [entry,norm_star]
  · change ‖V.matrix x 0‖ ≤ 1
    nlinarith [sq_nonneg ‖V.matrix x 1‖,norm_nonneg (V.matrix x 0)]
  · change ‖V.matrix x 1‖ ≤ 1
    nlinarith [sq_nonneg ‖V.matrix x 0‖,norm_nonneg (V.matrix x 1)]

def entryNumerator (V : UnaryFrame) (hV : AlgebraicFrame V) (clock : Binary)
    (x z : Bit) : Numerator :=
  diskNumerator (entry V x z) (entry_algebraic V hV x z) clock.length

theorem entryNumerator_safe (V : UnaryFrame) (hV : AlgebraicFrame V) (clock : Binary)
    (x z : Bit) :
    ‖value (entryNumerator V hV clock x z) (clock.length+4)‖ ≤ 1 ∧
      ‖value (entryNumerator V hV clock x z) (clock.length+4) - entry V x z‖ ≤
        (2 : ℝ)^(-(clock.length : ℤ)) :=
  diskNumerator_safe _ _ (entry_norm_le_one V x z) clock

def endpointNumerator (V : UnaryFrame) (hV : AlgebraicFrame V) (clock : Binary)
    {n : ℕ} (x z : Bits n) : Numerator :=
  roundedProduct (fun i => entryNumerator V hV clock (x i) (z i)) (clock.length+4)

theorem endpointNumerator_safe (V : UnaryFrame) (hV : AlgebraicFrame V) (clock : Binary)
    {n : ℕ} (x z : Bits n) :
    ‖value (endpointNumerator V hV clock x z) (clock.length+4)‖ ≤ 1 ∧
      ‖value (endpointNumerator V hV clock x z) (clock.length+4) - framedEndpoint V x z‖ ≤
        2 * (n : ℝ) * (2 : ℝ)^(-(clock.length : ℤ)) := by
  have h := ProductSimulationError.roundedProduct_error
    (fun i => entryNumerator V hV clock (x i) (z i))
    (fun i => entry V (x i) (z i)) (clock.length+4) ((2 : ℝ)^(-(clock.length : ℤ)))
    (fun i => (entryNumerator_safe V hV clock (x i) (z i)).1)
    (fun i => entry_norm_le_one V (x i) (z i))
    (fun i => (entryNumerator_safe V hV clock (x i) (z i)).2)
  have hp : (∏ i, entry V (x i) (z i)) = framedEndpoint V x z := by
    rw [framedEndpoint_eq_product]
    rfl
  rw [hp] at h
  refine ⟨h.1,h.2.trans ?_⟩
  have hb : 2 / (2 : ℝ)^(clock.length+4) ≤ (2 : ℝ)^(-(clock.length : ℤ)) := by
    have he : 2 / (2 : ℝ)^(clock.length+4) =
        (1/8 : ℝ)*(2 : ℝ)^(-(clock.length : ℤ)) := by
      rw [zpow_neg,zpow_natCast,pow_add]
      norm_num
      ring
    rw [he]
    simpa using mul_le_mul_of_nonneg_right (show (1/8 : ℝ) ≤ 1 by norm_num)
      (show 0 ≤ (2 : ℝ)^(-(clock.length : ℤ)) by positivity)
  calc
    (n : ℝ)*((2 : ℝ)^(-(clock.length : ℤ))+2/(2 : ℝ)^(clock.length+4)) ≤
        (n : ℝ)*((2 : ℝ)^(-(clock.length : ℤ))+(2 : ℝ)^(-(clock.length : ℤ))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (by positivity)
    _ = _ := by ring

end
end AdditiveDichotomyRebuild.BinaryFramedEndpointAmplitude
