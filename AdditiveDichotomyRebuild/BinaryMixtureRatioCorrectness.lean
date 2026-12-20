import AdditiveDichotomyRebuild.BinaryMixtureRatioMachine

/-! Numerical stability of the actual bounded quotient machine. The true
sampling mass weights the error, so no denominator lower bound is needed,
even at exactly zero mass. -/
namespace AdditiveDichotomyRebuild.BinaryMixtureRatio
open ComputationalBitModel
open BinaryComplexFixedPrecision (Numerator pairCodec value)
noncomputable section
set_option maxHeartbeats 1000000

/-- Weighted rounding and input perturbation for the actual output data. -/
theorem approximation_weighted_error (a b ω : Numerator) (m : ℕ)
    (a₀ b₀ ω₀ : ℂ) (ha₀ : ‖a₀‖ ≤ 1) (hb₀ : ‖b₀‖ ≤ 1) (hω₀ : ‖ω₀‖ ≤ 1)
    (ha : ‖value a m‖ ≤ 1) (hb : ‖value b m‖ ≤ 1) (hω : ‖value ω m‖ ≤ 1) :
    mass a₀ b₀ * ‖value (approximation a b ω m) m-ratio a₀ b₀ ω₀‖ ≤
      2/(2:ℝ)^m+2*‖value a m-a₀‖+2*‖value b m-b₀‖+‖value ω m-ω₀‖ := by
  have hr := (approximation_safe a b ω m hω).2
  have hs := weighted_stability ha₀ hb₀ hω₀ ha hb hω
  have ht := BinaryAlgebraicComplexFixedPrecision.norm_sub_triangle (value (approximation a b ω m) m)
    (ratio (value a m) (value b m) (value ω m)) (ratio a₀ b₀ ω₀)
  have hq := mass_nonneg a₀ b₀
  have hq1 := mass_le_one ha₀ hb₀
  have herr := mul_le_mul_of_nonneg_left hr hq
  have htwo : (0:ℝ) ≤ 2/(2:ℝ)^m := by positivity
  have hscaled := mul_le_mul_of_nonneg_right hq1 htwo
  have htri := mul_le_mul_of_nonneg_left ht hq
  nlinarith

/-- Encoded execution of the total polynomial-time program, with bounded
output and the weighted error needed for finite-distribution expectations. -/
theorem output_weighted_correct (clock : Binary) (a b ω : Numerator)
    (a₀ b₀ ω₀ : ℂ) (ha₀ : ‖a₀‖ ≤ 1) (hb₀ : ‖b₀‖ ≤ 1) (hω₀ : ‖ω₀‖ ≤ 1)
    (ha : ‖value a clock.length‖ ≤ 1) (hb : ‖value b clock.length‖ ≤ 1)
    (hω : ‖value ω clock.length‖ ≤ 1) :
    ∃ r : Numerator, output (request clock a b ω) = pairCodec.put r ∧
      ‖value r clock.length‖ ≤ 1 ∧
      mass a₀ b₀ * ‖value r clock.length-ratio a₀ b₀ ω₀‖ ≤
        2/(2:ℝ)^clock.length+2*‖value a clock.length-a₀‖+
          2*‖value b clock.length-b₀‖+‖value ω clock.length-ω₀‖ :=
  ⟨approximation a b ω clock.length,output_request clock a b ω,
    (approximation_safe a b ω clock.length hω).1,
    approximation_weighted_error a b ω clock.length a₀ b₀ ω₀ ha₀ hb₀ hω₀ ha hb hω⟩

open scoped BigOperators

/-- The quotient used by the machine is exactly the paper's totalized
mixture estimator, including every zero-mass coordinate. -/
theorem ratio_eq_estimator {Ω : Type*} [Fintype Ω]
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω) (z : Ω) :
    ratio (a z) (b (π z)) (ω z) = MixtureEstimator.estimator a b ω π z := by
  change ratio (a z) (b (π z)) (ω z) =
    if mass (a z) (b (π z)) = 0 then 0 else ratio (a z) (b (π z)) (ω z)
  by_cases hq : mass (a z) (b (π z)) = 0
  · simp [ratio,hq]
  · simp [hq]

/-- Summing the weighted error gives the actual expectation error without
any minimum nonzero sampling mass assumption. -/
theorem expectation_error_of_weighted {Ω : Type*} [Fintype Ω]
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω) (f : Ω → ℂ) (ε : Ω → ℝ)
    (hε : ∀ z, mass (a z) (b (π z)) *
      ‖f z-ratio (a z) (b (π z)) (ω z)‖ ≤ ε z) :
    ‖MixtureEstimator.finiteExpectation (MixtureEstimator.mixtureMass a b π) f -
      MixtureEstimator.overlap a b ω π‖ ≤ ∑ z, ε z := by
  classical
  rw [← MixtureEstimator.estimator_expectation a b ω π]
  unfold MixtureEstimator.finiteExpectation
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro z _
  rw [← mul_sub,← ratio_eq_estimator]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (MixtureEstimator.mixtureMass_nonneg a b π z)]
  exact hε z

end
end AdditiveDichotomyRebuild.BinaryMixtureRatio
