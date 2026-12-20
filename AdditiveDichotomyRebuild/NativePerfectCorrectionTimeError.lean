import AdditiveDichotomyRebuild.PerfectCommutatorCorrection
import AdditiveDichotomyRebuild.FixedMatrixLogPrecision

/-! Quantitative stability of the two real factor times in commutator
correction, including coefficients crossing zero. -/
namespace AdditiveDichotomyRebuild.NativePerfectCorrectionTimes
open PerfectCommutatorCorrection FixedMatrixLogPrecision
noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

theorem sqrt_abs_difference_le (a b : ℝ) :
    abs (Real.sqrt (abs a)-Real.sqrt (abs b)) ≤ Real.sqrt (abs (a-b)) := by
  have ha := Real.sq_sqrt (abs_nonneg a)
  have hb := Real.sq_sqrt (abs_nonneg b)
  have hsa := Real.sqrt_nonneg (abs a)
  have hsb := Real.sqrt_nonneg (abs b)
  have hs : (Real.sqrt (abs a)-Real.sqrt (abs b))^2 ≤ abs (abs a-abs b) := by
    rcases le_total (abs a) (abs b) with h | h
    · have hroot := Real.sqrt_le_sqrt h
      rw [abs_of_nonpos (by linarith : abs a-abs b ≤ 0)]
      nlinarith [mul_nonneg hsa (sub_nonneg.mpr hroot)]
    · have hroot := Real.sqrt_le_sqrt h
      rw [abs_of_nonneg (by linarith : 0 ≤ abs a-abs b)]
      nlinarith [mul_nonneg hsb (sub_nonneg.mpr hroot)]
  exact Real.abs_le_sqrt (hs.trans (abs_abs_sub_abs_le_abs_sub a b))

theorem signedRoot_difference_le (a b : ℝ) :
    abs (signedRoot a-signedRoot b) ≤ 2*Real.sqrt (abs (a-b)) := by
  have hroot := sqrt_abs_difference_le a b
  have hnonneg := Real.sqrt_nonneg (abs (a-b))
  have hsa := Real.sqrt_nonneg (abs a)
  have hsb := Real.sqrt_nonneg (abs b)
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · simp only [signedRoot,ha,hb,ite_true]
      linarith
    · simp only [signedRoot,ha,hb,ite_true,ite_false]
      have h1 : abs a ≤ abs (a-b) := by
        rw [abs_of_nonneg ha,abs_of_nonneg (by linarith : 0 ≤ a-b)]
        linarith
      have h2 : abs b ≤ abs (a-b) := by
        rw [abs_of_neg (lt_of_not_ge hb),abs_of_nonneg (by linarith : 0 ≤ a-b)]
        linarith
      have hs1 := Real.sqrt_le_sqrt h1
      have hs2 := Real.sqrt_le_sqrt h2
      rw [sub_neg_eq_add,abs_of_nonneg (by linarith)]
      linarith
  · by_cases hb : 0 ≤ b
    · simp only [signedRoot,ha,hb,ite_true,ite_false]
      have h1 : abs a ≤ abs (a-b) := by
        rw [abs_of_neg (lt_of_not_ge ha),abs_of_nonpos (by linarith : a-b ≤ 0)]
        linarith
      have h2 : abs b ≤ abs (a-b) := by
        rw [abs_of_nonneg hb,abs_of_nonpos (by linarith : a-b ≤ 0)]
        linarith
      have hs1 := Real.sqrt_le_sqrt h1
      have hs2 := Real.sqrt_le_sqrt h2
      rw [abs_of_nonpos (by linarith)]
      linarith
    · simp only [signedRoot,ha,hb,ite_false]
      have he : -Real.sqrt (abs a)- -Real.sqrt (abs b) =
          -(Real.sqrt (abs a)-Real.sqrt (abs b)) := by ring
      rw [he,abs_neg]
      linarith

theorem factor_times_source_error (a c q : ℝ) (ε η : ℝ)
    (ha : abs (a-c) ≤ ε) (hq : abs (q-Real.sqrt (abs a)) ≤ η) :
    abs (q-Real.sqrt (abs c)) ≤ η+Real.sqrt ε := by
  apply (abs_sub_le q (Real.sqrt (abs a)) (Real.sqrt (abs c))).trans
  exact add_le_add hq ((sqrt_abs_difference_le a c).trans (Real.sqrt_le_sqrt ha))

theorem signed_factor_time_source_error (a c q : ℝ) (ε η : ℝ)
    (ha : abs (a-c) ≤ ε) (hq : abs (q-signedRoot a) ≤ η) :
    abs (q-signedRoot c) ≤ η+2*Real.sqrt ε := by
  apply (abs_sub_le q (signedRoot a) (signedRoot c)).trans
  exact add_le_add hq ((signedRoot_difference_le a c).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha) (by norm_num)))

theorem sqrt_delta_double (L : ℕ) : Real.sqrt (δ (2*L+4)) = 1/(4*(2:ℝ)^L) := by
  have he : δ (2*L+4) = (1/(4*(2:ℝ)^L))^2 := by
    unfold δ
    rw [pow_add,Nat.mul_comm 2 L,pow_mul]
    norm_num
    ring
  rw [he,Real.sqrt_sq (by positivity)]

theorem time_error_budget (L : ℕ) : δ (L+2)+2*Real.sqrt (δ (2*L+4)) ≤ δ L := by
  rw [sqrt_delta_double]
  unfold δ
  rw [pow_add]
  norm_num
  have h : 0 ≤ ((2:ℝ)^L)⁻¹ := by positivity
  nlinarith

end
end AdditiveDichotomyRebuild.NativePerfectCorrectionTimes
