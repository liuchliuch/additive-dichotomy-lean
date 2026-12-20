import AdditiveDichotomyRebuild.PlacementUnitary
import AdditiveDichotomyRebuild.PromiseGapArithmetic

/-!
# Complete native endpoints and fixed promise thresholds

Suppose a native amplitude approximates the target acceptance probability
`q` up to a phase and error `ε`. The modulus then approximates `q` to
error `ε` and the probability approximates `q²` to error `2ε`.
Unitarity of the two circuits supplies the required interval bounds.
The fixed promise thresholds use the same endpoints and assume an
amplitude error of at most `1/100`.
-/

namespace AdditiveDichotomyRebuild.CircuitPromiseBridge

open GateSemantics

/-- A phase-accurate complete native endpoint gives both numerical error
budgets. The native circuit's modulus is at most one by a separate concrete
unitarity proof; no success-amplitude normalization is performed. -/
theorem native_endpoint_error_budgets
    {G : GateLibrary} {n : ℕ} (c : Circuit G n) (x y : Bits n)
    {q ε : ℝ} {ζ : ℂ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hζ : ‖ζ‖ = 1)
    (herr : ‖amplitude c x y - ζ * (q : ℂ)‖ ≤ ε) :
    |modulus c x y - q| ≤ ε ∧
      |probability c x y - q ^ 2| ≤ 2 * ε := by
  have hm := PromiseGapArithmetic.modulus_error_of_phase_error hq.1 hζ herr
  change |modulus c x y - q| ≤ ε at hm
  refine ⟨hm, ?_⟩
  simpa only [probability] using
    PromiseGapArithmetic.squared_error_le_twice
      (modulus_nonneg c x y) (modulus_le_one c x y) hq.1 hq.2 hm

/-- Both fixed promise thresholds refer to the same full endpoint strings.
This is a conditional numerical consequence of an actual amplitude bound,
not an existence or complexity statement for a native circuit. -/
theorem native_fixed_promises_of_phase_error
    {G : GateLibrary} {n : ℕ} (c : Circuit G n) (x y : Bits n)
    {q : ℝ} {ζ : ℂ} (hq : 0 ≤ q) (hζ : ‖ζ‖ = 1)
    (herr : ‖amplitude c x y - ζ * (q : ℂ)‖ ≤ (1 / 100 : ℝ)) :
    (q ≤ 1 / 3 → modulus c x y ≤ 2 / 5 ∧ probability c x y ≤ 1 / 6) ∧
      ((2 / 3 : ℝ) ≤ q → 3 / 5 ≤ modulus c x y ∧
        (1 / 3 : ℝ) ≤ probability c x y) := by
  have hm := PromiseGapArithmetic.modulus_error_of_phase_error hq hζ herr
  simpa only [modulus, probability] using
    PromiseGapArithmetic.amplitude_fixed_promises hm

/-- The target circuit supplies the acceptance probability's interval bounds;
no abstract probability or column-normalization oracle is needed. The source
and target libraries, register widths, and complete endpoint strings may differ. -/
theorem native_error_budgets_from_target_circuit
    {G H : GateLibrary} {n m : ℕ}
    (native : Circuit G n) (x y : Bits n)
    (target : Circuit H m) (accepts : Bits m → Bool) (base : Bits m)
    {ε : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (herr : ‖amplitude native x y - ζ *
      (AcceptanceAmplitude.acceptanceProbability (evaluate target) accepts base : ℂ)‖ ≤ ε) :
    |modulus native x y -
      AcceptanceAmplitude.acceptanceProbability (evaluate target) accepts base| ≤ ε ∧
    |probability native x y -
      (AcceptanceAmplitude.acceptanceProbability (evaluate target) accepts base) ^ 2| ≤
      2 * ε := by
  exact native_endpoint_error_budgets native x y
    (acceptanceProbability_evaluate_mem_unitInterval target accepts base) hζ herr

/-- The endpoint and target-circuit models are connected to the paper's fixed
thresholds, still conditional on the clean compiler's required error bound. -/
theorem native_promises_from_target_circuit
    {G H : GateLibrary} {n m : ℕ}
    (native : Circuit G n) (x y : Bits n)
    (target : Circuit H m) (accepts : Bits m → Bool) (base : Bits m)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (herr : ‖amplitude native x y - ζ *
      (AcceptanceAmplitude.acceptanceProbability (evaluate target) accepts base : ℂ)‖ ≤
      (1 / 100 : ℝ)) :
    (AcceptanceAmplitude.acceptanceProbability (evaluate target) accepts base ≤ 1 / 3 →
      modulus native x y ≤ 2 / 5 ∧ probability native x y ≤ 1 / 6) ∧
    ((2 / 3 : ℝ) ≤ AcceptanceAmplitude.acceptanceProbability
        (evaluate target) accepts base →
      3 / 5 ≤ modulus native x y ∧ (1 / 3 : ℝ) ≤ probability native x y) := by
  exact native_fixed_promises_of_phase_error native x y
    (AcceptanceAmplitude.acceptanceProbability_nonneg (evaluate target) accepts base)
    hζ herr

end AdditiveDichotomyRebuild.CircuitPromiseBridge
