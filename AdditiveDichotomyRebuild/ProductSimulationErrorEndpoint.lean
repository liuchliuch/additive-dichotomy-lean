import AdditiveDichotomyRebuild.ProductSimulationErrorPropagation
import AdditiveDichotomyRebuild.ProductSimulationErrorProduct
import AdditiveDichotomyRebuild.ProductSimulationErrorPrecision
import AdditiveDichotomyRebuild.BinaryProductStateInitializationCoordinates
import AdditiveDichotomyRebuild.DyadicSquareEstimation

/-! Complete numerical error statement for the original native product
circuit. Initialization, ordered old-array updates, selected coordinates,
disk-safe rational rounding, rounded products and the actual modulus machine
are joined here without an entry-approximation premise. -/
namespace AdditiveDichotomyRebuild.ProductSimulationError

open GateSemantics ComputationalBitModel BinaryComplexFixedPrecision
open BinaryUnaryFixedPrecisionUpdate BinaryAlgebraicUnaryUpdate
open ProductStateCircuitPropagation BinaryProductStateInitialization
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def selectCoordinate (v : VectorData) (b : Bit) : Numerator := ![v.1, v.2] b

@[simp] theorem value_selectCoordinate (v : VectorData) (M : ℕ) (b : Bit) :
    value (selectCoordinate v b) M = vectorValue v M b := by
  fin_cases b <;> rfl

def simulatedFactors (G : GateLibrary) (hG : SatisfiesProductCondition G) (m : ℕ)
    (i : Instance (nativeSignature G)) : Fin i.width → Numerator :=
  fun j => selectCoordinate
    (propagateNumerators G hG m i.circuit (initialNumerators i m) j) (i.output j)

def endpointWord (G : GateLibrary) (hG : SatisfiesProductCondition G) (m K : ℕ)
    (i : Instance (nativeSignature G)) (clock : Binary) : Binary :=
  BinaryFixedPrecisionModulus.outputNorm
    (modulusInput (roundedProduct (fun j => roundedPair (simulatedFactors G hG m i j)
      (2 ^ clock.length + 48 * K) clock.length) clock.length) clock)

theorem instance_endpoint_error (G : GateLibrary) (hG : SatisfiesProductCondition G)
    (m K : ℕ) (i : Instance (nativeSignature G)) (clock : Binary)
    (hclock : clock.length = m+2) (hcount : i.circuit.length ≤ K)
    (hbudget : 12 * (K : ℝ) * delta m ≤ 1) :
    ∃ d : ComputationalBitModel.Dyadic,
      dyadicCodec.decode (endpointWord G hG m K i clock) = some d ∧
      0 ≤ d.value ∧ |d.value - i.modulus| ≤ endpointBudget i.width K m := by
  let z : Fin i.width → ℂ := fun j => (simulate G hG i.circuit i.input).unary j (i.output j)
  have hc := simulate_selected_coordinate_error G hG m K i.circuit i.input i.output
    (initialNumerators i m) hcount hbudget (initialNumerators_vector i m)
  have hz (j : Fin i.width) : ‖z j‖ ≤ 1 := (hc j).2
  have he (j : Fin i.width) :
      ‖value (simulatedFactors G hG m i j) clock.length - z j‖ ≤
        48 * (K : ℝ) / (2 : ℝ) ^ clock.length := by
    rw [hclock, ← wire_budget_eq_shrink]
    simpa only [simulatedFactors, value_selectCoordinate, z] using (hc j).1
  have hmod : ‖∏ j : Fin i.width, z j‖ = i.modulus := by
    change ‖∏ j : Fin i.width, (simulate G hG i.circuit i.input).unary j (i.output j)‖ =
      GateSemantics.modulus i.circuit i.input i.output
    rw [modulus_product, norm_prod]
  obtain ⟨d, hd, hp, herr⟩ := shrink_roundedProduct_modulus_output
    (simulatedFactors G hG m i) z clock K hz he
  refine ⟨d, hd, hp, ?_⟩
  rw [hmod, hclock, ← wire_budget_eq_shrink] at herr
  exact herr

/-- Linear precision in a physical length bound guarantees the final
inverse-accuracy contract for the original complete circuit endpoints. -/
theorem instance_endpoint_approximates (G : GateLibrary) (hG : SatisfiesProductCondition G)
    (m K a : ℕ) (i : Instance (nativeSignature G)) (clock : Binary)
    (hclock : clock.length = m+2) (hwidth : i.width ≤ K) (hcount : i.circuit.length ≤ K)
    (ha : a ≤ K) (hm : 3*K+5 ≤ m) :
    DyadicSquareEstimation.Approximates i.modulus (1 / ((a : ℝ)+1))
      (endpointWord G hG m K i clock) := by
  have hb := linear_precision_sufficient i.width a K m hwidth ha hm
  obtain ⟨d, hd, _, he⟩ := instance_endpoint_error G hG m K i clock hclock hcount hb.1
  exact ⟨d, hd, he.trans hb.2⟩

end
end AdditiveDichotomyRebuild.ProductSimulationError
