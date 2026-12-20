import AdditiveDichotomyRebuild.BinaryNaturalSquareRootArithmetic
import AdditiveDichotomyRebuild.BinaryAlgebraicComplexApproximation

/-! Exact integer-square-root rounding bounds for a complex dyadic with a
shared binary exponent. The exponent is never expanded by the machine. -/
namespace AdditiveDichotomyRebuild.BinaryDyadicModulus

open ComputationalBitModel BinaryAlgebraicComplexApproximation

def approximation (a b e m : ℕ) : ComputationalBitModel.Dyadic :=
  (false, Nat.sqrt ((a ^ 2 + b ^ 2) * 4 ^ m), e + m)

noncomputable def commonComplex (sa sb : Bool) (a b e : ℕ) : ℂ :=
  complexValue ((sa, a, e), (sb, b, e))

theorem commonComplex_norm_sq (sa sb : Bool) (a b e : ℕ) :
    ‖commonComplex sa sb a b e‖ ^ 2 =
      ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) / ((2 : ℝ) ^ e) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [commonComplex, complexValue_re, complexValue_im, Dyadic.value]
  cases sa <;> cases sb <;> simp <;> ring

theorem approximation_nonnegative (a b e m : ℕ) : 0 ≤ (approximation a b e m).value := by
  simp only [approximation, Dyadic.value, Bool.false_eq_true, ite_false, one_mul]
  positivity

theorem approximation_error (sa sb : Bool) (a b e m : ℕ) :
    |(approximation a b e m).value - ‖commonComplex sa sb a b e‖| ≤
      (2 : ℝ) ^ (-(m : ℤ)) := by
  let N := (a ^ 2 + b ^ 2) * 4 ^ m
  let q : ℝ := 2 ^ (e + m)
  let t : ℝ := ‖commonComplex sa sb a b e‖ * q
  have hq : 0 < q := by dsimp [q]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hfour : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm m 2, pow_mul]
    norm_num
  have ht2 : t ^ 2 = (N : ℝ) := by
    dsimp [t, q, N]
    rw [mul_pow, commonComplex_norm_sq, pow_add]
    push_cast
    rw [hfour]
    field_simp
  have hlo : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
  have hhi : (N : ℝ) < ((Nat.sqrt N : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' N
  have hr : 0 ≤ (Nat.sqrt N : ℝ) := Nat.cast_nonneg _
  have hlo' : (Nat.sqrt N : ℝ) ≤ t := by nlinarith
  have hhi' : t < (Nat.sqrt N : ℝ) + 1 := by nlinarith
  have hv : (approximation a b e m).value = (Nat.sqrt N : ℝ) / q := by
    simp only [approximation, Dyadic.value, Bool.false_eq_true, ite_false, one_mul, N, q]
  have hval : (Nat.sqrt N : ℝ) / q ≤ ‖commonComplex sa sb a b e‖ := by
    apply (div_le_iff₀ hq).mpr
    exact hlo'
  rw [hv, abs_of_nonpos (sub_nonpos.mpr hval)]
  have herror : -((Nat.sqrt N : ℝ) / q - ‖commonComplex sa sb a b e‖) < 1 / q := by
    apply (lt_div_iff₀ hq).mpr
    have hdiv : (Nat.sqrt N : ℝ) / q * q = (Nat.sqrt N : ℝ) := div_mul_cancel₀ _ hq.ne'
    dsimp [t] at hhi'
    nlinarith
  have hpow : (2 : ℝ) ^ m ≤ q := by
    dsimp [q]
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_left m e)
  have hbound : 1 / q ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hpow
  exact herror.le.trans hbound

end AdditiveDichotomyRebuild.BinaryDyadicModulus
