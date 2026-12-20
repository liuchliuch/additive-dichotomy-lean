import AdditiveDichotomyRebuild.ProductEstimatorCorrectnessCoordinates
import AdditiveDichotomyRebuild.BinaryProductEstimatorMachine
import AdditiveDichotomyRebuild.BinaryProductCircuitSimulation
import AdditiveDichotomyRebuild.DeterministicAdditiveEstimation
import AdditiveDichotomyRebuild.AdditiveFBPPSquaring

/-! The original product condition implies actual additive estimation in
the finite bit-machine model. The complete program's output is proved
correct on every original native instance and every accuracy/confidence
request. A zero-coin machine then gives modulus estimation, and actual
dyadic squaring gives probability estimation. -/
namespace AdditiveDichotomyRebuild.ProductEstimatorCorrectness

open GateSemantics ComputationalBitModel ProductSimulationError
open BinaryAlgebraicUnaryUpdate DyadicSquareEstimation
noncomputable section
set_option maxHeartbeats 1000000

/-- No runtime, factorization table, precision certificate, or local-error
oracle is a premise: every such ingredient is supplied by the actual fixed
library program and the internally chosen linear request clock. -/
theorem output_correct (G : GateLibrary) (hG : SatisfiesProductCondition G)
    (i : Instance (nativeSignature G)) (a s : ℕ) :
    Approximates i.modulus (1 / ((a : ℝ)+1))
      (BinaryProductEstimator.output G hG (estimationRequest (encodeInstance i) a s)) := by
  let req := estimationRequest (encodeInstance i) a s
  have hbounds := request_length_bounds G i a s
  have hprecision : 3 * req.length + 5 ≤ (BinaryProductEstimator.clock req).length := by
    rw [BinaryProductEstimator.clock_length]
  have hb := linear_precision_sufficient i.width a req.length
    (BinaryProductEstimator.clock req).length hbounds.1 hbounds.2.2 hprecision
  have hcount : (i.circuit.length : ℝ) ≤ (req.length : ℝ) := by exact_mod_cast hbounds.2.1
  have hbudget : 12 * (i.circuit.length : ℝ) * delta (BinaryProductEstimator.clock req).length ≤ 1 := by
    have hd := (delta_pos (BinaryProductEstimator.clock req).length).le
    have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount (by norm_num : (0 : ℝ) ≤ 12)) hd
    exact hle.trans hb.1
  rw [BinaryProductEstimator.output_on_request, BinaryProductEstimator.simulation_on_request,
    BinaryProductCircuitSimulation.output_on_instance G hG
      (BinaryProductEstimator.clock req) i hbudget]
  apply endpoint_output_approximates G hG (BinaryProductEstimator.clock req)
    (BinaryProductEstimator.budget req) i a
  · simpa only [BinaryProductEstimator.budget_length] using hbounds.1
  · simpa only [BinaryProductEstimator.budget_length] using hbounds.2.1
  · simpa only [BinaryProductEstimator.budget_length] using hbounds.2.2
  · simpa only [BinaryProductEstimator.budget_length] using hprecision

/-- A genuine deterministic polynomial-time dyadic estimator for every
fixed original product-preserving native library. -/
theorem exists_polynomial_modulus_estimator (G : GateLibrary) (hG : SatisfiesProductCondition G) :
    ∃ program : Binary → Binary, BitPolyTime program ∧
      ∀ (i : Instance (nativeSignature G)) (a s : ℕ),
        Approximates i.modulus (1 / ((a : ℝ)+1))
          (program (estimationRequest (encodeInstance i) a s)) :=
  ⟨BinaryProductEstimator.output G hG, BinaryProductEstimator.bitPolyTime_output G hG,
    output_correct G hG⟩

theorem product_modulus_additiveFBPP (G : GateLibrary) (hG : SatisfiesProductCondition G) :
    AdditiveFBPP (S := nativeSignature G) Instance.modulus :=
  DeterministicAdditiveEstimation.deterministic_error_gives_additiveFBPP
    (BinaryProductEstimator.bitPolyTime_output G hG) (output_correct G hG)

theorem product_probability_additiveFBPP (G : GateLibrary) (hG : SatisfiesProductCondition G) :
    AdditiveFBPP (S := nativeSignature G) Instance.probability :=
  AdditiveFBPPSquaring.modulus_estimator_gives_probability (product_modulus_additiveFBPP G hG)

/-- Both original additive-estimation problems are efficient from the
source product condition alone, in the actual finite-bit computational model. -/
theorem product_condition_gives_additiveFBPP (G : GateLibrary) :
    SatisfiesProductCondition G →
      AdditiveFBPP (S := nativeSignature G) Instance.modulus ∧
      AdditiveFBPP (S := nativeSignature G) Instance.probability := by
  intro hG
  exact ⟨product_modulus_additiveFBPP G hG, product_probability_additiveFBPP G hG⟩

end
end AdditiveDichotomyRebuild.ProductEstimatorCorrectness
