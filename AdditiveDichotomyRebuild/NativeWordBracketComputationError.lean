import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixCommutator
import AdditiveDichotomyRebuild.FixedMatrixLogPrecision

/-! Perturbation and internally chosen precision for actual rounded brackets
of the principal logarithms of two original fixed words. -/
namespace AdditiveDichotomyRebuild.NativeWordBracketComputation
open NativeLocalMatrixLog FixedMatrixLogPrecision
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem product_perturbation {d : ℕ}
    (A B X Y : Matrix (Fin d) (Fin d) ℂ) (ε : ℝ)
    (hB : ‖B‖ ≤ 1) (hX : ‖X‖ ≤ 1)
    (hAerror : ‖A-X‖ ≤ ε) (hBerror : ‖B-Y‖ ≤ ε) :
    ‖A*B-X*Y‖ ≤ 2*ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hAerror
  have he : A*B-X*Y = (A-X)*B+X*(B-Y) := by noncomm_ring
  rw [he]
  have hleft : ‖(A-X)*B‖ ≤ ε := by
    apply (norm_mul_le _ _).trans
    have h := mul_le_mul hAerror hB (norm_nonneg _) hε
    simpa only [mul_one] using h
  have hright : ‖X*(B-Y)‖ ≤ ε := by
    apply (norm_mul_le _ _).trans
    have h := mul_le_mul hX hBerror (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    simpa only [one_mul] using h
  apply (norm_add_le _ _).trans
  linarith

theorem commutator_perturbation {d : ℕ}
    (A B X Y : Matrix (Fin d) (Fin d) ℂ) (ε : ℝ)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1)
    (hAerror : ‖A-X‖ ≤ ε) (hBerror : ‖B-Y‖ ≤ ε) :
    ‖(A*B-B*A)-(X*Y-Y*X)‖ ≤ 4*ε := by
  have he : (A*B-B*A)-(X*Y-Y*X) = (A*B-X*Y)-(B*A-Y*X) := by abel
  rw [he]
  apply (norm_sub_le _ _).trans
  have h1 := product_perturbation A B X Y ε hB hX hAerror hBerror
  have h2 := product_perturbation B A Y X ε hA hY hBerror hAerror
  linarith

theorem boosted_error_small (L : ℕ) : δ (L+3) ≤ 1/4 := by
  have hp : (4:ℝ) ≤ 2^(L+3) := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2 ≤ L+3 by omega)
    norm_num at h ⊢
    exact h
  unfold δ
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^(L+3))).mpr
  nlinarith

theorem bracket_rounding_le_half (d L M : ℕ)
    (hM : L+coefficientExponent d+2 ≤ M) :
    4*(d:ℝ)^3/(2:ℝ)^M ≤ 1/(2*(2:ℝ)^L) := by
  have hc := coefficient_le_two_pow d
  have hd : 4*(d:ℝ)^3 ≤ 2*(2:ℝ)^coefficientExponent d := by
    unfold C at hc
    nlinarith [sq_nonneg (d:ℝ)]
  have hp : (2:ℝ)^(L+coefficientExponent d+2) ≤ 2^M :=
    pow_le_pow_right₀ (by norm_num) hM
  apply (div_le_div_iff₀ (by positivity : (0:ℝ) < 2^M)
    (by positivity : (0:ℝ) < 2*(2:ℝ)^L)).mpr
  rw [one_mul]
  calc
    _ ≤ (2*(2:ℝ)^coefficientExponent d)*(2*(2:ℝ)^L) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    _ = (2:ℝ)^(L+coefficientExponent d+2) := by
      rw [pow_add,pow_add]
      norm_num
      ring
    _ ≤ _ := hp

theorem bracket_precision_error (d L : ℕ) :
    4*δ (L+3)+4*(d:ℝ)^3/(2:ℝ)^(3*(L+3)+coefficientExponent d+12) ≤ δ L := by
  have hr := bracket_rounding_le_half d L
    (3*(L+3)+coefficientExponent d+12) (by omega)
  have ht : 4*δ (L+3) = 1/(2*(2:ℝ)^L) := by
    unfold δ
    rw [pow_add]
    norm_num
    ring
  rw [ht]
  calc
    _ ≤ 1/(2*(2:ℝ)^L)+1/(2*(2:ℝ)^L) := add_le_add (le_refl _) hr
    _ = δ L := by unfold δ; ring

end
end AdditiveDichotomyRebuild.NativeWordBracketComputation
