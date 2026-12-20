import AdditiveDichotomyRebuild.BinaryMixtureRatioStability
import AdditiveDichotomyRebuild.MonomialCircuitEstimator
import AdditiveDichotomyRebuild.DyadicSamplingApproximation

/-! Expectation error of the actual bounded mixture computation. Weighted
stability controls small sampling masses without a denominator lower bound.
The finite seed law contributes only its proved total-variation error. -/
namespace AdditiveDichotomyRebuild.MonomialEstimatorExpectationError
open MixtureEstimator DyadicSamplingApproximation
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {Ω : Type*} [Fintype Ω]

theorem unitVector_coordinate_norm_le_one {a : Ω → ℂ} (ha : IsUnitVector a) (z : Ω) :
    ‖a z‖ ≤ 1 := by
  have h := Finset.single_le_sum (fun x (_ : x ∈ Finset.univ) => sq_nonneg ‖a x‖)
    (Finset.mem_univ z)
  change ‖a z‖^2 ≤ ∑ x, ‖a x‖^2 at h
  rw [ha] at h
  nlinarith [norm_nonneg (a z)]

theorem ratio_eq_estimator (a b ω : Ω → ℂ) (π : Equiv.Perm Ω) (z : Ω) :
    BinaryMixtureRatio.ratio (a z) (b (π z)) (ω z) = estimator a b ω π z := by
  change numerator a b ω π z / (mixtureMass a b π z:ℂ) = _
  unfold estimator
  split_ifs with h
  · simp only [h,Complex.ofReal_zero,div_zero]
  · rfl

theorem complex_expectation_tv (p q : FiniteLaw Ω) (f : Ω → ℂ)
    (hf : ∀ z, ‖f z‖ ≤ 1) :
    ‖finiteExpectation p.mass f - finiteExpectation q.mass f‖ ≤ 2*p.tv q := by
  have he : finiteExpectation p.mass f - finiteExpectation q.mass f =
      ∑ z, ((p.mass z-q.mass z:ℝ):ℂ)*f z := by
    simp only [finiteExpectation,← Finset.sum_sub_distrib,Complex.ofReal_sub,sub_mul]
  rw [he,FiniteLaw.tv_eq_half_l1]
  calc
    ‖∑ z, ((p.mass z-q.mass z:ℝ):ℂ)*f z‖ ≤
        ∑ z, ‖((p.mass z-q.mass z:ℝ):ℂ)*f z‖ := norm_sum_le _ _
    _ ≤ ∑ z, |p.mass z-q.mass z| := by
      apply Finset.sum_le_sum
      intro z _
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf z) (abs_nonneg _)
    _ = 2*((∑ z, |p.mass z-q.mass z|)/2) := by ring

theorem mixture_computation_expectation_error
    (a b ω a' b' ω' f : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (hω : ∀ z, ‖ω z‖ ≤ 1)
    (ha' : ∀ z, ‖a' z‖ ≤ 1) (hb' : ∀ z, ‖b' z‖ ≤ 1) (hω' : ∀ z, ‖ω' z‖ ≤ 1)
    (εa εb εω γ : ℝ)
    (hea : ∀ z, ‖a' z-a z‖ ≤ εa) (heb : ∀ z, ‖b' z-b z‖ ≤ εb)
    (heω : ∀ z, ‖ω' z-ω z‖ ≤ εω)
    (hround : ∀ z, ‖f z-BinaryMixtureRatio.ratio (a' z) (b' (π z)) (ω' z)‖ ≤ γ) :
    ‖finiteExpectation (mixtureMass a b π) f - overlap a b ω π‖ ≤
      (Fintype.card Ω:ℝ)*(2*εa+2*εb+εω)+γ := by
  have hpoint (z : Ω) : mixtureMass a b π z*‖f z-estimator a b ω π z‖ ≤
      mixtureMass a b π z*γ+(2*εa+2*εb+εω) := by
    have hs := BinaryMixtureRatio.weighted_stability
      (unitVector_coordinate_norm_le_one ha z) (unitVector_coordinate_norm_le_one hb (π z))
      (hω z) (ha' z) (hb' (π z)) (hω' z)
    rw [ratio_eq_estimator a b ω π z] at hs
    change mixtureMass a b π z *
      ‖BinaryMixtureRatio.ratio (a' z) (b' (π z)) (ω' z)-estimator a b ω π z‖ ≤ _ at hs
    have ht := norm_sub_le_norm_sub_add_norm_sub (f z)
      (BinaryMixtureRatio.ratio (a' z) (b' (π z)) (ω' z)) (estimator a b ω π z)
    have hmul := mul_le_mul_of_nonneg_left ht (mixtureMass_nonneg a b π z)
    have hr := mul_le_mul_of_nonneg_left (hround z) (mixtureMass_nonneg a b π z)
    nlinarith [hea z,heb (π z),heω z]
  rw [← estimator_expectation a b ω π]
  have he : finiteExpectation (mixtureMass a b π) f -
      finiteExpectation (mixtureMass a b π) (estimator a b ω π) =
      ∑ z, (mixtureMass a b π z:ℂ)*(f z-estimator a b ω π z) := by
    simp only [finiteExpectation,← Finset.sum_sub_distrib,mul_sub]
  rw [he]
  calc
    ‖∑ z, (mixtureMass a b π z:ℂ)*(f z-estimator a b ω π z)‖ ≤
        ∑ z, ‖(mixtureMass a b π z:ℂ)*(f z-estimator a b ω π z)‖ := norm_sum_le _ _
    _ = ∑ z, mixtureMass a b π z*‖f z-estimator a b ω π z‖ := by
      simp only [norm_mul,norm_mixtureMass_cast]
    _ ≤ ∑ z, (mixtureMass a b π z*γ+(2*εa+2*εb+εω)) :=
      Finset.sum_le_sum (fun z _ => hpoint z)
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,mixtureMass_sum a b π ha hb]
      simp only [one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring

/-- This is the bias of the actual bounded observable under the actual
finite sampler law. Small denominators impose no hidden precision premise. -/
theorem sampled_mixture_computation_error
    (a b ω a' b' ω' f : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (hω : ∀ z, ‖ω z‖ ≤ 1)
    (ha' : ∀ z, ‖a' z‖ ≤ 1) (hb' : ∀ z, ‖b' z‖ ≤ 1) (hω' : ∀ z, ‖ω' z‖ ≤ 1)
    (εa εb εω γ ζ : ℝ)
    (hea : ∀ z, ‖a' z-a z‖ ≤ εa) (heb : ∀ z, ‖b' z-b z‖ ≤ εb)
    (heω : ∀ z, ‖ω' z-ω z‖ ≤ εω)
    (hround : ∀ z, ‖f z-BinaryMixtureRatio.ratio (a' z) (b' (π z)) (ω' z)‖ ≤ γ)
    (hf : ∀ z, ‖f z‖ ≤ 1) (q : FiniteLaw Ω)
    (hclose : q.tv (mixtureLaw a b π ha hb) ≤ ζ) :
    ‖finiteExpectation q.mass f-overlap a b ω π‖ ≤
      2*ζ+(Fintype.card Ω:ℝ)*(2*εa+2*εb+εω)+γ := by
  have ht := norm_sub_le_norm_sub_add_norm_sub (finiteExpectation q.mass f)
    (finiteExpectation (mixtureMass a b π) f) (overlap a b ω π)
  have hv := complex_expectation_tv q (mixtureLaw a b π ha hb) f hf
  have he := mixture_computation_expectation_error a b ω a' b' ω' f π ha hb hω ha' hb' hω'
    εa εb εω γ hea heb heω hround
  change ‖finiteExpectation q.mass f-finiteExpectation (mixtureMass a b π) f‖ ≤ _ at hv
  linarith

end
end AdditiveDichotomyRebuild.MonomialEstimatorExpectationError
