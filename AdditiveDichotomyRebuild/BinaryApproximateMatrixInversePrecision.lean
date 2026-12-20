import AdditiveDichotomyRebuild.NativeFixedMatrixInverseError
import AdditiveDichotomyRebuild.FixedMatrixLogPrecision

/-! Internally selected precision shifts for inversion near an actual
fixed nonsingular complex matrix. The dimension-zero case is included. -/
namespace AdditiveDichotomyRebuild.BinaryApproximateMatrixInverse

open NativeLocalMatrixLog
open FixedMatrixLogPrecision (δ C coefficientExponent coefficient_le_two_pow)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem delta_add (L c : ℕ) : δ (L + c) = δ L * δ c := by
  simp only [δ, pow_add, one_div, mul_inv_rev]
  ring

theorem delta_nonneg (L : ℕ) : 0 ≤ δ L := by unfold δ; positivity

theorem delta_le_one (L : ℕ) : δ L ≤ 1 := by
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp
  simpa only [δ, div_one] using h

/-- The local radius and Lipschitz constant come from the actual matrix;
neither is an input to the precision-selection interface. -/
theorem exists_shift {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0) :
    ∃ c : ℕ, ∀ (L : ℕ) (B : Matrix (Fin d) (Fin d) ℂ),
      operatorNorm (B - A) ≤ δ (L + c) → B.det ≠ 0 ∧
        operatorNorm (B⁻¹ - A⁻¹) ≤ δ L / 2 := by
  by_cases hd : d = 0
  · subst d
    refine ⟨0, ?_⟩
    intro L B _
    have hBA : B = A := Subsingleton.elim _ _
    subst B
    refine ⟨hA, ?_⟩
    rw [sub_self, operatorNorm_eq, norm_zero]
    unfold δ
    positivity
  · let : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    obtain ⟨K, hK, r, hr, hlocal⟩ :=
      NativeFixedMatrixInverseError.matrix_inverse_local_bound A hA
    obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (max r⁻¹ (2 * K))
      (by norm_num : (1 : ℝ) < 2)
    have hcr : r⁻¹ < (2 : ℝ) ^ c := (le_max_left _ _).trans_lt hc
    have hcK : 2 * K < (2 : ℝ) ^ c := (le_max_right _ _).trans_lt hc
    have hsmall : δ c < r := by
      unfold δ
      apply (one_div_lt (by positivity : (0 : ℝ) < 2 ^ c) hr).mpr
      simpa only [one_div] using hcr
    have hhalf : K * δ c ≤ (1 / 2 : ℝ) := by
      unfold δ
      rw [mul_one_div]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ c)).mpr (by linarith)
    refine ⟨c, ?_⟩
    intro L B hB
    have hdelta : δ (L + c) ≤ δ c := by
      rw [delta_add]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (delta_le_one L) (delta_nonneg c)
    obtain ⟨hdet, herror⟩ := hlocal B (hB.trans_lt (hdelta.trans_lt hsmall))
    refine ⟨hdet, ?_⟩
    calc
      operatorNorm (B⁻¹ - A⁻¹) ≤ K * operatorNorm (B - A) := herror
      _ ≤ K * δ (L + c) := mul_le_mul_of_nonneg_left hB hK.le
      _ = δ L * (K * δ c) := by rw [delta_add]; ring
      _ ≤ δ L * (1 / 2) := mul_le_mul_of_nonneg_left hhalf (delta_nonneg L)
      _ = δ L / 2 := by ring

def shiftConstant {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0) : ℕ :=
  Classical.choose (exists_shift A hA)

theorem inverse_error_of_shifted_approximation {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0) (L : ℕ)
    (B : Matrix (Fin d) (Fin d) ℂ)
    (hB : operatorNorm (B - A) ≤ δ (L + shiftConstant A hA)) :
    B.det ≠ 0 ∧ operatorNorm (B⁻¹ - A⁻¹) ≤ δ L / 2 :=
  Classical.choose_spec (exists_shift A hA) L B hB

/-- The final dyadic matrix rounding uses a fixed dimension-dependent
additive clock constant, selected by the already proved coefficient bound. -/
theorem rounding_precision (d L : ℕ) :
    2 * (d : ℝ) ^ 2 / (2 : ℝ) ^ (L + coefficientExponent d + 2) ≤ δ L / 4 := by
  have hd : 2 * (d : ℝ) ^ 2 ≤ C d := by
    unfold C
    nlinarith [sq_nonneg (d : ℝ), show (0 : ℝ) ≤ (d : ℝ) ^ 3 by positivity]
  have he := hd.trans (coefficient_le_two_pow d)
  have htarget : δ L / 4 = 1 / (4 * (2 : ℝ) ^ L) := by unfold δ; ring
  rw [htarget]
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (L + coefficientExponent d + 2))
    (by positivity : (0 : ℝ) < 4 * 2 ^ L)).mpr
  rw [one_mul, pow_add, pow_add]
  norm_num
  have hs := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 4 * 2 ^ L)
  nlinarith [hs]

end
end AdditiveDichotomyRebuild.BinaryApproximateMatrixInverse
