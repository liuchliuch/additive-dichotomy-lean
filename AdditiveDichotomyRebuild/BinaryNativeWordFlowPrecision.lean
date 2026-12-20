import AdditiveDichotomyRebuild.FixedMatrixLogPrecision

namespace AdditiveDichotomyRebuild.BinaryNativeWordFlow
noncomputable section
set_option maxHeartbeats 1800000

def flowCoefficient (d : ℕ) : ℝ := 1+4*(d:ℝ)^2+4*(d:ℝ)^3
def flowGuard (d : ℕ) : ℕ := FixedMatrixLogPrecision.coefficientExponent d+2

theorem flowCoefficient_le (d : ℕ) [NeZero d] :
    flowCoefficient d ≤ (2:ℝ)^flowGuard d := by
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast (NeZero.pos d)
  have hsq : 1 ≤ (d:ℝ)^2 := by nlinarith
  have hp := FixedMatrixLogPrecision.coefficient_le_two_pow d
  have hc : flowCoefficient d ≤ 4*FixedMatrixLogPrecision.C d := by
    unfold flowCoefficient FixedMatrixLogPrecision.C
    nlinarith [show 0 ≤ (d:ℝ)^3 by positivity]
  rw [flowGuard,pow_add]
  norm_num
  nlinarith

theorem guardedError_small (L c : ℕ) :
    (2:ℝ)^c/(2:ℝ)^(4*L+c+16) ≤ 1/4 := by
  have hp : (2:ℝ)^(c+2) ≤ 2^(4*L+c+16) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at hp
  norm_num at hp
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2^(4*L+c+16))).mpr
  nlinarith

theorem guardedError_final (L c : ℕ) :
    3/(2:ℝ)^(L+4)+((L+5:ℕ):ℝ)^2*((2:ℝ)^c/(2:ℝ)^(4*L+c+16)) ≤
      (2:ℝ)^(-(L:ℤ)) := by
  let P : ℝ := 2^L
  let Q : ℝ := 2^c
  have hP : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hPpos : 0<P := by dsimp [P]; positivity
  have hQpos : 0<Q := by dsimp [Q]; positivity
  have hL := FixedMatrixLogPrecision.length_add_five_le L
  have hLsq : ((L+5:ℕ):ℝ)^2 ≤ 64*P^2 := by
    push_cast
    dsimp [P]
    nlinarith
  have hpow : (2:ℝ)^(4*L+c+16) = 65536*P^4*Q := by
    dsimp [P,Q]
    rw [pow_add,pow_add,Nat.mul_comm 4 L,pow_mul]
    norm_num
    ring
  have hweighted : ((L+5:ℕ):ℝ)^2*(Q/(65536*P^4*Q)) ≤ 1/(2*P) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity : (0:ℝ)<65536*P^4*Q) (by positivity : (0:ℝ)<2*P)).mpr
    have hs := mul_le_mul_of_nonneg_right hLsq (show 0 ≤ Q*(2*P) by positivity)
    have hP3 : P^3 ≤ P^4 := pow_le_pow_right₀ hP (by omega)
    have hq : 128*P^3*Q ≤ 65536*P^4*Q := by
      have h := mul_le_mul_of_nonneg_right hP3 (show 0 ≤ 128*Q by positivity)
      nlinarith [show 0 ≤ P^4*Q by positivity]
    calc
      _ ≤ 128*P^3*Q := by nlinarith [hs]
      _ ≤ _ := by simpa only [one_mul] using hq
  rw [hpow]
  change 3/(2:ℝ)^(L+4)+((L+5:ℕ):ℝ)^2*(Q/(65536*P^4*Q)) ≤ _
  apply (add_le_add (le_refl _) hweighted).trans
  rw [zpow_neg,zpow_natCast,pow_add]
  norm_num
  change 3/(P*16)+P⁻¹*(1/2) ≤ P⁻¹
  field_simp [ne_of_gt hPpos]
  <;> linarith

end
end AdditiveDichotomyRebuild.BinaryNativeWordFlow
