import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixGram
import AdditiveDichotomyRebuild.NativeFixedMatrixGramError
import AdditiveDichotomyRebuild.FixedMatrixLogPrecision

/-! Uniform precision for the actual rounded trace-Gram program. The
fixed dimension and trace-functional norm determine an internal clock
shift; no numerical stability coefficient is supplied by the caller. -/
namespace AdditiveDichotomyRebuild.NativeWordGramComputation

open BinaryFixedComplexMatrix NativeLocalMatrixLog NativeWordBracketCoordinates
open NativeFixedMatrixGramError
open FixedMatrixLogPrecision (δ)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def complexTraceGram {D r : ℕ} (E : Fin r → Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin r) (Fin r) ℂ := (traceGram E).map (algebraMap ℝ ℂ)

def gramCoefficient (D r : ℕ) : ℝ :=
  (r : ℝ) ^ 2 * (5 * traceBound (Fin D) + 2 * (D : ℝ) ^ 2)

theorem delta_nonneg (B : ℕ) : 0 ≤ δ B := by unfold δ; positivity

theorem delta_le_one (B : ℕ) : δ B ≤ 1 := by
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ B := one_le_pow₀ (by norm_num)
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp
  simpa only [δ, div_one] using h

theorem gramTarget_eq_complexTraceGram {D r : ℕ} (F : Fin r → Data D) (m : ℕ) :
    gramTarget F m = complexTraceGram (fun i => matrixValue (F i) m) := rfl

theorem numerical_family_norm_le_three {D r : ℕ}
    (E : Fin r → Matrix (Fin D) (Fin D) ℂ) (F : Fin r → Data D) (m B : ℕ)
    (hE : ∀ i, ‖E i‖ ≤ 2)
    (hclose : ∀ i, ‖matrixValue (F i) m - E i‖ ≤ δ B) :
    ∀ i, ‖matrixValue (F i) m‖ ≤ 3 := by
  intro i
  calc
    ‖matrixValue (F i) m‖ = ‖(matrixValue (F i) m - E i) + E i‖ := by rw [sub_add_cancel]
    _ ≤ ‖matrixValue (F i) m - E i‖ + ‖E i‖ := norm_add_le _ _
    _ ≤ δ B + 2 := add_le_add (hclose i) (hE i)
    _ ≤ 3 := by linarith [delta_le_one B]

theorem gram_target_entry_error {D r : ℕ}
    (E : Fin r → Matrix (Fin D) (Fin D) ℂ) (F : Fin r → Data D) (m B : ℕ)
    (hE : ∀ i, ‖E i‖ ≤ 2)
    (hclose : ∀ i, ‖matrixValue (F i) m - E i‖ ≤ δ B) (i j : Fin r) :
    ‖gramTarget F m i j - complexTraceGram E i j‖ ≤ 5 * traceBound (Fin D) * δ B := by
  have hF := numerical_family_norm_le_three E F m B hE hclose
  have h := traceGram_entry_error (fun k => matrixValue (F k) m) E
    (3 : ℝ) 2 (δ B) (by norm_num) (by norm_num) (delta_nonneg B) hF hE hclose i j
  change ‖((traceGram (fun k => matrixValue (F k) m) i j : ℝ) : ℂ) -
    ((traceGram E i j : ℝ) : ℂ)‖ ≤ _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  convert h using 1; ring

/-- The total error includes the numerical input perturbation and the
actual matrix multiplication rounding used by the Gram bit program. -/
theorem gram_operator_error {D r : ℕ}
    (E : Fin r → Matrix (Fin D) (Fin D) ℂ) (F : Fin r → Data D) (m B : ℕ)
    (hE : ∀ i, ‖E i‖ ≤ 2)
    (hclose : ∀ i, ‖matrixValue (F i) m - E i‖ ≤ δ B) (hM : B ≤ m) :
    operatorNorm (matrixValue (gramData F m) m - complexTraceGram E) ≤
      gramCoefficient D r * δ B := by
  have hsemantic := NativeFixedMatrixEntryError.operatorNorm_sub_le_of_fin_entries r
    (gramTarget F m) (complexTraceGram E) (5 * traceBound (Fin D) * δ B)
    (gram_target_entry_error E F m B hE hclose)
  have hrounded := BinaryFixedComplexMatrix.gramData_operator_error F m
  have hpow : (2 : ℝ) ^ B ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hM
  have hdelta : δ m ≤ δ B := by
    unfold δ
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hscale := mul_le_mul_of_nonneg_left hdelta
    (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 2 * (D : ℝ) ^ 2)
  have hrounded' : operatorNorm (matrixValue (gramData F m) m - gramTarget F m) ≤
      2 * (r : ℝ) ^ 2 * (D : ℝ) ^ 2 * δ B := by
    apply hrounded.trans
    simpa only [δ, mul_one_div] using hscale
  have heq : matrixValue (gramData F m) m - complexTraceGram E =
      (matrixValue (gramData F m) m - gramTarget F m) +
        (gramTarget F m - complexTraceGram E) := by abel
  calc
    _ ≤ operatorNorm (matrixValue (gramData F m) m - gramTarget F m) +
        operatorNorm (gramTarget F m - complexTraceGram E) := by
      rw [heq]
      simpa only [operatorNorm_eq] using norm_add_le
        (matrixValue (gramData F m) m - gramTarget F m) (gramTarget F m - complexTraceGram E)
    _ ≤ 2 * (r : ℝ) ^ 2 * (D : ℝ) ^ 2 * δ B +
        (r : ℝ) ^ 2 * (5 * traceBound (Fin D) * δ B) :=
      add_le_add hrounded' hsemantic
    _ = gramCoefficient D r * δ B := by unfold gramCoefficient; ring

theorem exists_gramShift (D r : ℕ) : ∃ s : ℕ, gramCoefficient D r ≤ (2 : ℝ) ^ s := by
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (gramCoefficient D r)
    (by norm_num : (1 : ℝ) < 2)
  exact ⟨s, hs.le⟩

def gramShift (D r : ℕ) : ℕ := Classical.choose (exists_gramShift D r)

theorem gramCoefficient_le_two_pow (D r : ℕ) :
    gramCoefficient D r ≤ (2 : ℝ) ^ gramShift D r :=
  Classical.choose_spec (exists_gramShift D r)

/-- Adding the internally selected fixed Gram shift pays for the complete
trace and multiplication error coefficient. -/
theorem gram_precision (D r L : ℕ) :
    gramCoefficient D r * δ (L + gramShift D r) ≤ δ L := by
  have hc := gramCoefficient_le_two_pow D r
  unfold δ
  rw [mul_one_div, pow_add]
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ L * 2 ^ gramShift D r)
    (by positivity : (0 : ℝ) < 2 ^ L)).mpr
  simpa only [one_mul, mul_comm] using
    mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 ^ L)

end
end AdditiveDichotomyRebuild.NativeWordGramComputation
