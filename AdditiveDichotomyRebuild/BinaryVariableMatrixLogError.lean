import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixRescale
import AdditiveDichotomyRebuild.NativeFixedMatrixLogTaylorError
import AdditiveDichotomyRebuild.FixedMatrixLogPrecision

/-! Robust semantics for the actual variable-input matrix logarithm.
Only the original target is normal; the rescaled numerical matrix may
be arbitrary. All rounding and Taylor truncation are charged explicitly. -/
namespace AdditiveDichotomyRebuild.BinaryVariableMatrixLog

open BinaryFixedComplexMatrix NativeLocalMatrixLog
open FixedMatrixLogPrecision (δ coefficientExponent basePrecision workingPrecision terms)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def shiftData {d : ℕ} (A : Data d) (inputM outputM : ℕ) : Data d :=
  rescaleData A inputM outputM - identityData d outputM

theorem matrixValue_shiftData {d : ℕ} (A : Data d) (inputM outputM : ℕ) :
    matrixValue (shiftData A inputM outputM) outputM =
      matrixValue (rescaleData A inputM outputM) outputM - 1 := by
  rw [shiftData, matrixValue_subtract, matrixValue_identity]

def logData {d : ℕ} (A : Data d) (inputM L : ℕ) : Data d :=
  logTaylorData (shiftData A inputM (workingPrecision L (coefficientExponent d)))
    (workingPrecision L (coefficientExponent d)) (L + 5)

attribute [local irreducible] matrixValue rescaleData logTaylorData shiftData

theorem logData_error {d : ℕ} (A : Data d) (inputM L : ℕ)
    (U : Matrix (Fin d) (Fin d) ℂ) [IsStarNormal U]
    (hnear : operatorNorm (U - 1) ≤ 1 / 2)
    (hin : operatorNorm (matrixValue A inputM - U) ≤ 1 / 4) :
    operatorNorm (matrixValue (logData A inputM L)
      (workingPrecision L (coefficientExponent d)) - principalLog U) ≤
        δ L + ((L + 5 : ℕ) : ℝ) * operatorNorm (matrixValue A inputM - U) := by
  by_cases hd : d = 0
  · subst d
    have he : matrixValue (logData A inputM L)
        (workingPrecision L (coefficientExponent 0)) = principalLog U := Subsingleton.elim _ _
    rw [he, sub_self]
    simp only [operatorNorm_eq, norm_zero]
    unfold δ
    positivity
  · let : NeZero d := ⟨hd⟩
    let : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    let b := basePrecision L (coefficientExponent d)
    let M := workingPrecision L (coefficientExponent d)
    let k := terms L
    let V := matrixValue A inputM
    let B := matrixValue (rescaleData A inputM M) M
    let ρ : ℝ := 2 * (d : ℝ) ^ 2 / (2 : ℝ) ^ M
    let q : ℝ := 2 * (d : ℝ) ^ 2 / (2 : ℝ) ^ M + 2 * (d : ℝ) ^ 3 / (2 : ℝ) ^ M
    have hM : M = b + 2 := rfl
    have hρeq : ρ = (1 / 2 : ℝ) * ((d : ℝ) ^ 2 * δ b) := by
      dsimp only [ρ]
      rw [hM, pow_add]
      norm_num
      unfold δ
      field_simp
      ring
    have hs : (d : ℝ) ^ 2 * δ b ≤ 1 / 2 := FixedMatrixLogPrecision.chosen_precision_small d L
    have hsnonneg : 0 ≤ (d : ℝ) ^ 2 * δ b := by unfold δ; positivity
    have hρquarter : ρ ≤ 1 / 4 := by rw [hρeq]; linarith
    have hρbase : ρ ≤ (d : ℝ) ^ 2 * δ b := by rw [hρeq]; linarith
    have hrscale : ‖B - V‖ ≤ ρ := rescaleData_operator_error A inputM M
    have hnear' : ‖U - 1‖ ≤ 1 / 2 := hnear
    have hin' : ‖V - U‖ ≤ 1 / 4 := hin
    have hBU : ‖B - U‖ ≤ ρ + ‖V - U‖ := by
      calc
        _ ≤ ‖B - V‖ + ‖V - U‖ := norm_sub_le_norm_sub_add_norm_sub B V U
        _ ≤ ρ + ‖V - U‖ := add_le_add hrscale (le_refl ‖V - U‖)
    have hBnear : ‖B - 1‖ ≤ 1 := by
      have ht := norm_sub_le_norm_sub_add_norm_sub B U 1
      linarith
    have hshift : operatorNorm (matrixValue (shiftData A inputM M) M) ≤ 1 := by
      rw [matrixValue_shiftData]
      exact hBnear
    have hrounded := logTaylorData_operator_error (shiftData A inputM M) M (k + 1) hshift
    rw [matrixValue_shiftData] at hrounded
    have htaylor := NativeLocalMatrixLogApproximation.robust_principalLog_taylor U B hnear' hBnear k
    rw [← FixedMatrixLogPrecision.δ_eq_zpow k] at htaylor
    have hUB : ‖U - B‖ ≤ ρ + ‖V - U‖ := by rw [norm_sub_rev]; exact hBU
    have hpoly : ‖logTaylor (k + 1) (B - 1) - principalLog U‖ ≤
        δ k + ((k + 1 : ℕ) : ℝ) * (ρ + ‖V - U‖) := by
      rw [norm_sub_rev]
      exact htaylor.trans (add_le_add (le_refl (δ k))
        (mul_le_mul_of_nonneg_left hUB (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))))
    have hbudget : δ k + ((k : ℝ) + 1) * ((d : ℝ) ^ 2 * δ b + q) ≤ δ L := by
      simpa only [k, M, b, q, add_assoc] using FixedMatrixLogPrecision.chosen_precision_error d L
    have hρbudget : δ k + ((k + 1 : ℕ) : ℝ) * (ρ + q) ≤ δ L := by
      have hh := mul_le_mul_of_nonneg_left hρbase
        (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      simp only [Nat.cast_add, Nat.cast_one]
      nlinarith [hh]
    have htotal :
        ‖matrixValue (logTaylorData (shiftData A inputM M) M (k + 1)) M - principalLog U‖ ≤
          δ L + ((k + 1 : ℕ) : ℝ) * ‖V - U‖ := by
      have ht := norm_sub_le_norm_sub_add_norm_sub
        (matrixValue (logTaylorData (shiftData A inputM M) M (k + 1)) M)
        (logTaylor (k + 1) (B - 1)) (principalLog U)
      change ‖matrixValue (logTaylorData (shiftData A inputM M) M (k + 1)) M -
        logTaylor (k + 1) (B - 1)‖ ≤ ((k + 1 : ℕ) : ℝ) * q at hrounded
      nlinarith
    have hcount : k + 1 = L + 5 := by dsimp [k, terms]
    simpa only [logData, ← hcount, M, V, operatorNorm_eq] using htotal

end
end AdditiveDichotomyRebuild.BinaryVariableMatrixLog
