import AdditiveDichotomyRebuild.MonomialEstimatorNumerator
import AdditiveDichotomyRebuild.ProductSimulationErrorPrecision

/-! A linear physical precision clock pays for the full finite-coordinate
expectation error. Accuracy and confidence are represented by unary words;
the empirical sample count below is an explicit polynomial in their sizes. -/
namespace AdditiveDichotomyRebuild.MonomialEstimatorPrecision
noncomputable section
set_option maxHeartbeats 1500000

def biasBudget (n K m : ℕ) : ℝ :=
  2*(n:ℝ)*(2:ℝ)^(-(m:ℤ))+
    (2:ℝ)^n*(8*(n:ℝ)+2*(K:ℝ))*(2:ℝ)^(-(m:ℤ))+2/(2:ℝ)^(m+4)

theorem biasBudget_le_coarse (n K L m : ℕ) (hn : n ≤ L) (hK : K ≤ L) :
    biasBudget n K m ≤ 16*(2:ℝ)^L*((L:ℝ)+1)/(2:ℝ)^m := by
  have hn' : (n:ℝ) ≤ L := by exact_mod_cast hn
  have hK' : (K:ℝ) ≤ L := by exact_mod_cast hK
  have hp : (2:ℝ)^n ≤ (2:ℝ)^L := pow_le_pow_right₀ (by norm_num) hn
  have hL : (0:ℝ) ≤ L := by positivity
  have hpow : (1:ℝ) ≤ 2^L := one_le_pow₀ (by norm_num)
  have hcoef : (2:ℝ)^n*(8*(n:ℝ)+2*(K:ℝ)) ≤ (2:ℝ)^L*(10*(L:ℝ)) :=
    mul_le_mul hp (by linarith) (by positivity) (by positivity)
  have htail : 2/(2:ℝ)^(m+4) ≤ 1/(2:ℝ)^m := by
    rw [pow_add]
    norm_num
    have hm : (0:ℝ) < 2^m := by positivity
    field_simp
    nlinarith
  unfold biasBudget
  rw [zpow_neg,zpow_natCast]
  have hm : (0:ℝ) < 2^m := by positivity
  have hlin : 2*(n:ℝ)+1 ≤ 6*(2:ℝ)^L*((L:ℝ)+1) := by
    nlinarith
  calc
    _ ≤ (2*(n:ℝ)+(2:ℝ)^n*(8*(n:ℝ)+2*(K:ℝ))+1)/(2:ℝ)^m := by
      simpa only [← div_eq_mul_inv,add_div,add_comm,add_left_comm,add_assoc] using
        add_le_add_left htail (2*(n:ℝ)/(2:ℝ)^m+(2:ℝ)^n*(8*(n:ℝ)+2*(K:ℝ))/(2:ℝ)^m)
    _ ≤ _ := (div_le_div_iff_of_pos_right hm).mpr (by nlinarith)

/-- A linear precision is sufficient despite the 2^n semantic sum. -/
theorem linear_precision_bias (n K a L m : ℕ) (hn : n ≤ L) (hK : K ≤ L)
    (ha : a ≤ L) (hm : 3*L+8 ≤ m) : biasBudget n K m ≤ 1/(16*((a:ℝ)+1)) := by
  have hp := biasBudget_le_coarse n K L m hn hK
  have hL : (L:ℝ)+1 ≤ (2:ℝ)^L := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self : L < 2^L))
  have ha' : (a:ℝ)+1 ≤ (L:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right ha 1
  have hmult : 16*(2:ℝ)^L*((L:ℝ)+1)*(16*((a:ℝ)+1)) ≤ (2:ℝ)^(3*L+8) := by
    have hh := mul_le_mul hL (ha'.trans hL) (by positivity) (by positivity)
    have he : (2:ℝ)^(3*L+8) = 256*(2:ℝ)^L*((2:ℝ)^L)^2 := by
      rw [pow_add,Nat.mul_comm 3 L,pow_mul]
      norm_num
      ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 256*(2:ℝ)^L)]
  have hm' : (2:ℝ)^(3*L+8) ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hm
  apply hp.trans
  exact (div_le_div_iff₀ (by positivity : (0:ℝ) < 2^m)
    (by positivity : 0 < 16*((a:ℝ)+1))).mpr (by simpa only [one_mul] using hmult.trans hm')

def sampleCount (a s : ℕ) : ℕ := 128*(a+1)^2*(s+3)

theorem sampleCount_pos (a s : ℕ) : 0 < sampleCount a s := by
  unfold sampleCount
  positivity

theorem sampleCount_le_request (a s L : ℕ) (ha : a ≤ L) (hs : s ≤ L) :
    sampleCount a s ≤ sampleCount L L := by
  unfold sampleCount
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) (by omega)

/-- This entirely integral sample budget suffices for the requested
failure probability, with complex tolerance 1/(4(a+1)). -/
theorem sampleCount_failure (a s : ℕ) :
    4*Real.exp (-(sampleCount a s:ℝ)*(1/(4*((a:ℝ)+1)))^2/8) ≤
      1/(2:ℝ)^(s+1) := by
  have ha : (a:ℝ)+1 ≠ 0 := by positivity
  have he : -(sampleCount a s:ℝ)*(1/(4*((a:ℝ)+1)))^2/8 = -((s:ℝ)+3) := by
    simp only [sampleCount,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    field_simp
    <;> ring
  rw [he]
  have hlog : Real.log 2 ≤ (1:ℝ) := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have harg : -((s:ℝ)+3) ≤ -Real.log ((2:ℝ)^(s+3)) := by
    rw [Real.log_pow]
    push_cast
    nlinarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]
  have hexp := Real.exp_le_exp.mpr harg
  have hexact : Real.exp (-Real.log ((2:ℝ)^(s+3))) = 1/(2:ℝ)^(s+3) := by
    rw [Real.exp_neg,Real.exp_log (by positivity : (0:ℝ) < 2^(s+3)),one_div]
  rw [hexact] at hexp
  have hscale := mul_le_mul_of_nonneg_left hexp (by norm_num : (0:ℝ) ≤ 4)
  apply hscale.trans_eq
  rw [show s+3 = (s+1)+2 by omega,pow_add]
  norm_num
  ring

theorem sampleCount_failure_of_le (a s N : ℕ) (hN : sampleCount a s ≤ N) :
    4*Real.exp (-(N:ℝ)*(1/(4*((a:ℝ)+1)))^2/8) ≤ 1/(2:ℝ)^(s+1) := by
  apply le_trans _ (sampleCount_failure a s)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  apply Real.exp_le_exp.mpr
  have hn : (sampleCount a s:ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [sq_nonneg (1/(4*((a:ℝ)+1)))]

/-- Two-coordinate mean rounding and the final modulus rounding together
fit in a fixed share of the original requested additive tolerance. -/
theorem rounding_precision (a L M : ℕ) (ha : a ≤ L) (hM : L+6 ≤ M) :
    3*(2:ℝ)^(-(M:ℤ)) ≤ 1/(16*((a:ℝ)+1)) := by
  have hL : (L:ℝ)+1 ≤ (2:ℝ)^L := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self : L < 2^L))
  have ha' : (a:ℝ)+1 ≤ (L:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right ha 1
  have hpow : (2:ℝ)^(L+6) ≤ (2:ℝ)^M := pow_le_pow_right₀ (by norm_num) hM
  have hnum : 3*(16*((a:ℝ)+1)) ≤ (2:ℝ)^M := by
    rw [pow_add] at hpow
    norm_num at hpow
    nlinarith
  rw [zpow_neg,zpow_natCast,← div_eq_mul_inv]
  exact (div_le_div_iff₀ (by positivity : (0:ℝ) < 2^M)
    (by positivity : 0 < 16*((a:ℝ)+1))).mpr (by simpa only [one_mul] using hnum)

theorem complete_accuracy_budget (n K a L m : ℕ) (hn : n ≤ L) (hK : K ≤ L)
    (ha : a ≤ L) (hm : 3*L+8 ≤ m) :
    1/(4*((a:ℝ)+1))+biasBudget n K m+3*(2:ℝ)^(-((m+4:ℕ):ℤ)) ≤
      1/((a:ℝ)+1) := by
  have hb := linear_precision_bias n K a L m hn hK ha hm
  have hr := rounding_precision a L (m+4) ha (by omega)
  have hε : 0 < 1/((a:ℝ)+1) := by positivity
  have he1 : 1/(4*((a:ℝ)+1)) = (1/4:ℝ)*(1/((a:ℝ)+1)) := by
    simp only [one_div,mul_inv_rev]; ring
  have he2 : 1/(16*((a:ℝ)+1)) = (1/16:ℝ)*(1/((a:ℝ)+1)) := by
    simp only [one_div,mul_inv_rev]; ring
  rw [he1]
  rw [he2] at hb hr
  linarith

end
end AdditiveDichotomyRebuild.MonomialEstimatorPrecision
