import AdditiveDichotomyRebuild.MonomialEstimatorPrecision

/-! Linear precision for the actual Pauli-coordinate mixture computation.
The full 4^n semantic coordinate sum is paid in precision. Sampling and
confidence use the already verified physical monomial-estimator budgets. -/
namespace AdditiveDichotomyRebuild.CliffordEstimatorPrecision
noncomputable section
set_option maxHeartbeats 1500000

def biasBudget (n m : ℕ) : ℝ :=
  8*(n:ℝ)*(2:ℝ)^(-(m:ℤ))+
    (4:ℝ)^n*(8*(n:ℝ))*(2:ℝ)^(-(m:ℤ))+2/(2:ℝ)^(m+4)

theorem biasBudget_le_coarse (n L m : ℕ) (hn : n ≤ L) :
    biasBudget n m ≤ 16*(4:ℝ)^L*((L:ℝ)+1)/(2:ℝ)^m := by
  have hn' : (n:ℝ) ≤ L := by exact_mod_cast hn
  have hp : (4:ℝ)^n ≤ (4:ℝ)^L := pow_le_pow_right₀ (by norm_num) hn
  have hL : (0:ℝ) ≤ L := by positivity
  have hpow : (1:ℝ) ≤ 4^L := one_le_pow₀ (by norm_num)
  have hcoef : (4:ℝ)^n*(8*(n:ℝ)) ≤ (4:ℝ)^L*(8*(L:ℝ)) :=
    mul_le_mul hp (by linarith) (by positivity) (by positivity)
  have htail : 2/(2:ℝ)^(m+4) ≤ 1/(2:ℝ)^m := by
    rw [pow_add]
    norm_num
    have hm : (0:ℝ)<2^m := by positivity
    field_simp
    nlinarith
  unfold biasBudget
  rw [zpow_neg,zpow_natCast]
  have hm : (0:ℝ)<2^m := by positivity
  calc
    _ ≤ (8*(n:ℝ)+(4:ℝ)^n*(8*(n:ℝ))+1)/(2:ℝ)^m := by
      simpa only [← div_eq_mul_inv,add_div,add_comm,add_left_comm,add_assoc] using
        add_le_add_left htail (8*(n:ℝ)/(2:ℝ)^m+(4:ℝ)^n*(8*(n:ℝ))/(2:ℝ)^m)
    _ ≤ _ := (div_le_div_iff_of_pos_right hm).mpr (by
      have hh := mul_le_mul_of_nonneg_right hpow hL
      nlinarith)

/-- A linear physical precision clock covers the Pauli coordinate sum. -/
theorem linear_precision_bias (n a L m : ℕ) (hn : n ≤ L) (ha : a ≤ L)
    (hm : 4*L+10 ≤ m) : biasBudget n m ≤ 1/(16*((a:ℝ)+1)) := by
  have hp := biasBudget_le_coarse n L m hn
  have hL : (L:ℝ)+1 ≤ (2:ℝ)^L := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self : L<2^L))
  have ha' : (a:ℝ)+1 ≤ (L:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right ha 1
  have hfour : (4:ℝ)^L = (2:ℝ)^(2*L) := by
    rw [pow_mul]
    norm_num
  have hfour' : (4:ℝ)^L = ((2:ℝ)^L)^2 := by
    rw [hfour,Nat.mul_comm 2 L,pow_mul]
  have hmult : 16*(4:ℝ)^L*((L:ℝ)+1)*(16*((a:ℝ)+1)) ≤ (2:ℝ)^(4*L+10) := by
    have hh := mul_le_mul hL (ha'.trans hL) (by positivity) (by positivity)
    have he : (2:ℝ)^(4*L+10) = 1024*(4:ℝ)^L*((2:ℝ)^L)^2 := by
      rw [show 4*L+10=(2*L+2*L)+10 by omega,pow_add,pow_add,← hfour,← hfour']
      norm_num
      ring
    rw [he]
    have hscale := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 256*(4:ℝ)^L)
    nlinarith [show (0:ℝ) ≤ (4:ℝ)^L*((2:ℝ)^L)^2 by positivity]
  have hm' : (2:ℝ)^(4*L+10) ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hm
  apply hp.trans
  exact (div_le_div_iff₀ (by positivity : (0:ℝ)<2^m)
    (by positivity : 0<16*((a:ℝ)+1))).mpr (by simpa only [one_mul] using hmult.trans hm')

abbrev sampleCount := MonomialEstimatorPrecision.sampleCount

theorem sampleCount_pos (a s : ℕ) : 0<sampleCount a s :=
  MonomialEstimatorPrecision.sampleCount_pos a s

theorem sampleCount_le_request (a s L : ℕ) (ha : a ≤ L) (hs : s ≤ L) :
    sampleCount a s ≤ sampleCount L L :=
  MonomialEstimatorPrecision.sampleCount_le_request a s L ha hs

theorem sampleCount_failure (a s : ℕ) :
    4*Real.exp (-(sampleCount a s:ℝ)*(1/(4*((a:ℝ)+1)))^2/8) ≤ 1/(2:ℝ)^(s+1) :=
  MonomialEstimatorPrecision.sampleCount_failure a s

theorem sampleCount_failure_of_le (a s N : ℕ) (hN : sampleCount a s ≤ N) :
    4*Real.exp (-(N:ℝ)*(1/(4*((a:ℝ)+1)))^2/8) ≤ 1/(2:ℝ)^(s+1) :=
  MonomialEstimatorPrecision.sampleCount_failure_of_le a s N hN

theorem rounding_precision (a L M : ℕ) (ha : a ≤ L) (hM : L+6 ≤ M) :
    3*(2:ℝ)^(-(M:ℤ)) ≤ 1/(16*((a:ℝ)+1)) :=
  MonomialEstimatorPrecision.rounding_precision a L M ha hM

/-- Mean rounding, observation bias and the final real-value rounding
fit inside the original requested additive tolerance. -/
theorem complete_accuracy_budget (n a L m : ℕ) (hn : n ≤ L) (ha : a ≤ L)
    (hm : 4*L+10 ≤ m) :
    1/(4*((a:ℝ)+1))+biasBudget n m+3*(2:ℝ)^(-((m+4:ℕ):ℤ)) ≤ 1/((a:ℝ)+1) := by
  have hb := linear_precision_bias n a L m hn ha hm
  have hr := rounding_precision a L (m+4) ha (by omega)
  have hε : 0<1/((a:ℝ)+1) := by positivity
  have he1 : 1/(4*((a:ℝ)+1)) = (1/4:ℝ)*(1/((a:ℝ)+1)) := by
    simp only [one_div,mul_inv_rev]; ring
  have he2 : 1/(16*((a:ℝ)+1)) = (1/16:ℝ)*(1/((a:ℝ)+1)) := by
    simp only [one_div,mul_inv_rev]; ring
  rw [he1]
  rw [he2] at hb hr
  linarith

end
end AdditiveDichotomyRebuild.CliffordEstimatorPrecision
