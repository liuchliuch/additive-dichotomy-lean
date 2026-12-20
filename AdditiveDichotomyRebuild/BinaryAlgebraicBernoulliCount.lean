import AdditiveDichotomyRebuild.BinaryFiniteCoinSamplingCore

/-! Exact threshold-event counting for ordinary positional fair bits, and
the elementary stability of clipping a signed dyadic value to `[0,1]`. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicBernoulli

open ComputationalBitModel BinaryFiniteCoinSampling
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem threshold_card (N threshold : ℕ) :
    Fintype.card {x : Fin N // x.val < threshold} = min threshold N := by
  classical
  let e : {x : Fin N // x.val < threshold} ≃ Fin (min threshold N) :=
    { toFun := fun x => ⟨x.val.val,lt_min x.property x.val.isLt⟩
      invFun := fun x => ⟨⟨x.val,lt_of_lt_of_le x.isLt (min_le_right _ _)⟩,
        lt_of_lt_of_le x.isLt (min_le_left _ _)⟩
      left_inv := by intro x; apply Subtype.ext; apply Fin.ext; rfl
      right_inv := by intro x; apply Fin.ext; rfl }
  simpa using Fintype.card_congr e

theorem fairProbability_threshold (m threshold : ℕ) :
    fairProbability m (fun seed => BinaryAdditionMachine.valueBits (seedBits seed) < threshold) =
      (min threshold (2^m) : ℕ) / (2:ℝ)^m := by
  classical
  have h := fairProbability_seedValue m (fun x => x.val < threshold)
  have hc : Nat.card {x : Fin (2^m) // x.val < threshold} = min threshold (2^m) := by
    simpa only [Fintype.card_eq_nat_card] using threshold_card (2^m) threshold
  simpa only [seedValue, Fintype.card_eq_nat_card, hc] using h

theorem clipping_error (negative : Bool) (numerator denominator : ℕ) (hden : 0 < denominator)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |((min (if negative then 0 else numerator) denominator : ℕ) : ℝ)/(denominator:ℝ)-p| ≤
      |(if negative then (-1:ℝ) else 1)*(numerator:ℝ)/(denominator:ℝ)-p| := by
  have hd : (0:ℝ) < denominator := by exact_mod_cast hden
  have hn : 0 ≤ (numerator:ℝ)/(denominator:ℝ) := by positivity
  cases negative
  · by_cases h : numerator ≤ denominator
    · simp only [Bool.false_eq_true,ite_false,min_eq_left h,one_mul]
      exact le_rfl
    · have hnd : (denominator:ℝ) ≤ numerator := by exact_mod_cast Nat.le_of_not_ge h
      have hr : 1 ≤ (numerator:ℝ)/(denominator:ℝ) := (le_div_iff₀ hd).mpr (by simpa using hnd)
      simp only [Bool.false_eq_true,ite_false,min_eq_right (Nat.le_of_not_ge h),one_mul]
      rw [div_self (ne_of_gt hd),abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
      linarith
  · simp only [ite_true,Nat.min_eq_left (Nat.zero_le _),Nat.cast_zero,zero_div,zero_sub,abs_neg,
      neg_one_mul,neg_div]
    rw [abs_of_nonneg hp0,abs_of_nonpos (by linarith)]
    linarith

end
end AdditiveDichotomyRebuild.BinaryAlgebraicBernoulli
