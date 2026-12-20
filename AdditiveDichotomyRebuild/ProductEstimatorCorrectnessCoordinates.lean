import AdditiveDichotomyRebuild.ProductSimulationErrorEndpoint
import AdditiveDichotomyRebuild.BinaryProductEndpoint
import AdditiveDichotomyRebuild.CodecSizeBounds

/-! Canonical request and basis-selection coordinates for the actual
product estimator. The raw output bits are identified with the exact
complete computational output string before applying the numerical bounds. -/
namespace AdditiveDichotomyRebuild.ProductEstimatorCorrectness

open GateSemantics ComputationalBitModel ProductSimulationError
open BinaryComplexFixedPrecision BinaryUnaryFixedPrecisionUpdate
open BinaryProductGateUpdate BinaryProductStateInitialization ProductStateCircuitPropagation
open DyadicSquareEstimation
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def outputBools {S : Signature} (i : Instance S) : Fin i.width → Bool :=
  fun j => i.val.2.2.1[j.val]'(by
    have hy := i.property.2.1
    have hj := j.isLt
    change j.val < i.val.1 at hj
    omega)

theorem outputBools_ofFn {S : Signature} (i : Instance S) : List.ofFn (outputBools i) = i.val.2.2.1 := by
  apply List.ext_getElem
  · simp only [List.length_ofFn]
    exact i.property.2.1.symm
  · intro j hj hj'
    simp only [List.getElem_ofFn, outputBools]

theorem component_output_value {S : Signature} (i : Instance S) (j : Fin i.width)
    (v : VectorData) (M : ℕ) :
    value (BinaryProductEndpoint.component v (outputBools i j)) M = vectorValue v M (i.output j) := by
  change value (if outputBools i j then v.2 else v.1) M =
    vectorValue v M (if outputBools i j then 1 else 0)
  cases outputBools i j <;> rfl

theorem request_length_bounds (G : GateLibrary) (i : Instance (nativeSignature G)) (a s : ℕ) :
    i.width ≤ (estimationRequest (encodeInstance i) a s).length ∧
    i.circuit.length ≤ (estimationRequest (encodeInstance i) a s).length ∧
    a ≤ (estimationRequest (encodeInstance i) a s).length := by
  have hw := width_le_encoding_length i
  have hg := gate_count_le_decoded_input_length (decode_encode_instance i)
  have hlen := length_estimationRequest (encodeInstance i) a s
  simp only [Instance.circuit, List.length_map, List.length_attach]
  omega

theorem selected_product_modulus (G : GateLibrary) (hG : SatisfiesProductCondition G)
    (i : Instance (nativeSignature G)) :
    ‖∏ j : Fin i.width, (simulate G hG i.circuit i.input).unary j (i.output j)‖ = i.modulus := by
  change ‖∏ j : Fin i.width, (simulate G hG i.circuit i.input).unary j (i.output j)‖ =
    GateSemantics.modulus i.circuit i.input i.output
  rw [modulus_product, norm_prod]

/-- The real endpoint program, with the actual final numerator array and
the original basis-output bits, obeys the complete native modulus contract. -/
theorem endpoint_output_approximates (G : GateLibrary) (hG : SatisfiesProductCondition G)
    (clock budget : Binary) (i : Instance (nativeSignature G)) (a : ℕ)
    (hwidth : i.width ≤ budget.length) (hcount : i.circuit.length ≤ budget.length)
    (ha : a ≤ budget.length) (hm : 3 * budget.length + 5 ≤ clock.length) :
    Approximates i.modulus (1 / ((a : ℝ)+1))
      (BinaryProductEndpoint.output (BinaryProductEndpoint.request clock
        (arrayCode (propagateNumerators G hG clock.length i.circuit (initialNumerators i clock.length)))
        i.val.2.2.1 budget)) := by
  let v := propagateNumerators G hG clock.length i.circuit (initialNumerators i clock.length)
  let z : Fin i.width → ℂ := fun j => (simulate G hG i.circuit i.input).unary j (i.output j)
  have hb := linear_precision_sufficient i.width a budget.length clock.length hwidth ha hm
  have hc := simulate_selected_coordinate_error G hG clock.length budget.length i.circuit i.input i.output
    (initialNumerators i clock.length) hcount hb.1 (initialNumerators_vector i clock.length)
  have hz (j : Fin i.width) : ‖z j‖ ≤ 1 := (hc j).2
  have he (j : Fin i.width) :
      ‖value (BinaryProductEndpoint.component (v j) (outputBools i j)) (clock.length+2) - z j‖ ≤
        48 * (budget.length : ℝ) / (2 : ℝ) ^ (clock.length+2) := by
    rw [component_output_value, ← wire_budget_eq_shrink]
    exact (hc j).1
  obtain ⟨d, hd, _, herr⟩ := BinaryProductEndpoint.output_correct clock budget v (outputBools i) z hz he
  refine ⟨d, ?_, ?_⟩
  · simpa only [outputBools_ofFn, arrayCode, v] using hd
  · have hmod : ‖∏ j : Fin i.width, z j‖ = i.modulus := selected_product_modulus G hG i
    rw [hmod, ← wire_budget_eq_shrink] at herr
    exact herr.trans hb.2

end
end AdditiveDichotomyRebuild.ProductEstimatorCorrectness
