import Mathlib

/-!
# The algebraic part of the bounded mixture estimator

For unit vectors `a` and `b` and a permutation `π`, the mass at `z` is
the average of `‖a z‖ ^ 2` and `‖b (π z)‖ ^ 2`. For unit phases the
estimator has norm at most one and its finite weighted expectation
equals the overlap. The error estimates here concern the modulus and
squared modulus of a complex approximation to that overlap.
-/

noncomputable section

open scoped BigOperators

namespace AdditiveDichotomyRebuild.MixtureEstimator

variable {Ω : Type*} [Fintype Ω]

/-- A unit vector in the standard finite-dimensional Hermitian norm. -/
def IsUnitVector (a : Ω → ℂ) : Prop :=
  (∑ z, ‖a z‖ ^ 2) = 1

/-- The actual probability mass produced by the fair-coin mixture. -/
def mixtureMass (a b : Ω → ℂ) (π : Equiv.Perm Ω) (z : Ω) : ℝ :=
  (‖a z‖ ^ 2 + ‖b (π z)‖ ^ 2) / 2

/-- On complex numbers, `star` is complex conjugation. -/
def numerator (a b ω : Ω → ℂ) (π : Equiv.Perm Ω) (z : Ω) : ℂ :=
  star (b (π z)) * ω z * a z

/-- The selected overlap in the manuscript. -/
def overlap (a b ω : Ω → ℂ) (π : Equiv.Perm Ω) : ℂ :=
  ∑ z, numerator a b ω π z

/-- A total estimator: its value at every zero-mass point is zero. -/
def estimator (a b ω : Ω → ℂ) (π : Equiv.Perm Ω) (z : Ω) : ℂ :=
  if mixtureMass a b π z = 0 then 0
  else numerator a b ω π z / (mixtureMass a b π z : ℂ)

/-- Expectation written as a finite weighted sum, without a sampling model. -/
def finiteExpectation (q : Ω → ℝ) (f : Ω → ℂ) : ℂ :=
  ∑ z, (q z : ℂ) * f z

theorem mixtureMass_nonneg (a b : Ω → ℂ) (π : Equiv.Perm Ω) (z : Ω) :
    0 ≤ mixtureMass a b π z := by
  unfold mixtureMass
  positivity

/-- Reindexing is proved for the actual permutation, not assumed. -/
theorem sum_squared_norm_perm (b : Ω → ℂ) (π : Equiv.Perm Ω) :
    (∑ z, ‖b (π z)‖ ^ 2) = ∑ z, ‖b z‖ ^ 2 := by
  classical
  refine Finset.sum_bij (fun z _ => π z) ?_ ?_ ?_ ?_
  · intro z hz
    exact Finset.mem_univ _
  · intro z₁ hz₁ z₂ hz₂ h
    exact π.injective h
  · intro z hz
    exact ⟨π.symm z, Finset.mem_univ _, π.apply_symm_apply z⟩
  · intro z hz
    rfl

theorem mixtureMass_sum (a b : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) :
    (∑ z, mixtureMass a b π z) = 1 := by
  classical
  change (∑ z, (‖a z‖ ^ 2 + ‖b (π z)‖ ^ 2) / 2) = 1
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_squared_norm_perm b π]
  change ((∑ z, ‖a z‖ ^ 2) + ∑ z, ‖b z‖ ^ 2) / 2 = 1
  rw [show (∑ z, ‖a z‖ ^ 2) = 1 from ha,
    show (∑ z, ‖b z‖ ^ 2) = 1 from hb]
  norm_num

/-- Zero mass forces both coordinates to vanish. -/
theorem coordinates_eq_zero_of_mixtureMass_eq_zero
    (a b : Ω → ℂ) (π : Equiv.Perm Ω) (z : Ω)
    (hq : mixtureMass a b π z = 0) :
    a z = 0 ∧ b (π z) = 0 := by
  have hsum : ‖a z‖ ^ 2 + ‖b (π z)‖ ^ 2 = 0 := by
    unfold mixtureMass at hq
    linarith
  constructor
  · apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖a z‖, sq_nonneg ‖b (π z)‖, norm_nonneg (a z)]
  · apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖a z‖, sq_nonneg ‖b (π z)‖, norm_nonneg (b (π z))]

theorem mixtureMass_eq_zero_iff (a b : Ω → ℂ) (π : Equiv.Perm Ω) (z : Ω) :
    mixtureMass a b π z = 0 ↔ a z = 0 ∧ b (π z) = 0 := by
  constructor
  · exact coordinates_eq_zero_of_mixtureMass_eq_zero a b π z
  · rintro ⟨ha, hb⟩
    simp [mixtureMass, ha, hb]

theorem numerator_eq_zero_of_mixtureMass_eq_zero
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω) (z : Ω)
    (hq : mixtureMass a b π z = 0) :
    numerator a b ω π z = 0 := by
  have ha := (coordinates_eq_zero_of_mixtureMass_eq_zero a b π z hq).1
  simp [numerator, ha]

/-- The unit-phase premise is used to calculate, not assume, the norm. -/
theorem norm_numerator (a b ω : Ω → ℂ) (π : Equiv.Perm Ω) (z : Ω)
    (hω : ‖ω z‖ = 1) :
    ‖numerator a b ω π z‖ = ‖b (π z)‖ * ‖a z‖ := by
  simp only [numerator, norm_mul, norm_star, hω, mul_one]

/-- The pointwise arithmetic-geometric mean inequality for this numerator. -/
theorem norm_numerator_le_mixtureMass
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω) (z : Ω)
    (hω : ‖ω z‖ = 1) :
    ‖numerator a b ω π z‖ ≤ mixtureMass a b π z := by
  rw [norm_numerator a b ω π z hω]
  unfold mixtureMass
  nlinarith [sq_nonneg (‖a z‖ - ‖b (π z)‖)]

theorem norm_mixtureMass_cast (a b : Ω → ℂ) (π : Equiv.Perm Ω) (z : Ω) :
    ‖(mixtureMass a b π z : ℂ)‖ = mixtureMass a b π z := by
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mixtureMass_nonneg a b π z)]

/-- Cancellation is valid even off the support, by the zero-numerator lemma. -/
theorem mixtureMass_mul_estimator
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω) (z : Ω) :
    (mixtureMass a b π z : ℂ) * estimator a b ω π z = numerator a b ω π z := by
  by_cases hq : mixtureMass a b π z = 0
  · rw [estimator, if_pos hq, mul_zero]
    exact (numerator_eq_zero_of_mixtureMass_eq_zero a b ω π z hq).symm
  · have hqc : (mixtureMass a b π z : ℂ) ≠ 0 := by
      exact_mod_cast hq
    rw [estimator, if_neg hq]
    calc
      (mixtureMass a b π z : ℂ) *
          (numerator a b ω π z / (mixtureMass a b π z : ℂ)) =
          numerator a b ω π z *
            ((mixtureMass a b π z : ℂ) / (mixtureMass a b π z : ℂ)) := by
              ring
      _ = numerator a b ω π z := by rw [div_self hqc, mul_one]

/-- Exact finite-sum unbiasedness; normalization is supplied separately. -/
theorem estimator_expectation (a b ω : Ω → ℂ) (π : Equiv.Perm Ω) :
    finiteExpectation (mixtureMass a b π) (estimator a b ω π) =
      overlap a b ω π := by
  classical
  unfold finiteExpectation overlap
  apply Finset.sum_congr rfl
  intro z hz
  exact mixtureMass_mul_estimator a b ω π z

/-- The bound is derived from the coordinates and the unit phase. -/
theorem norm_estimator_le_one
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω) (z : Ω)
    (hω : ‖ω z‖ = 1) :
    ‖estimator a b ω π z‖ ≤ 1 := by
  by_cases hq : mixtureMass a b π z = 0
  · simp [estimator, hq]
  · have hqpos : 0 < mixtureMass a b π z :=
      lt_of_le_of_ne (mixtureMass_nonneg a b π z) (Ne.symm hq)
    rw [estimator, if_neg hq, norm_div, norm_mixtureMass_cast]
    exact (div_le_one hqpos).2 (norm_numerator_le_mixtureMass a b ω π z hω)

/-- The complete finite-distribution algebraic conclusion of `lem:mixture`. -/
theorem bounded_mixture_estimator
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b)
    (hω : ∀ z, ‖ω z‖ = 1) :
    (∀ z, 0 ≤ mixtureMass a b π z) ∧
      (∑ z, mixtureMass a b π z) = 1 ∧
      finiteExpectation (mixtureMass a b π) (estimator a b ω π) =
        overlap a b ω π ∧
      (∀ z, ‖estimator a b ω π z‖ ≤ 1) := by
  exact ⟨mixtureMass_nonneg a b π, mixtureMass_sum a b π ha hb,
    estimator_expectation a b ω π,
    fun z => norm_estimator_le_one a b ω π z (hω z)⟩

/-- The true overlap also lies in the closed complex unit disk. -/
theorem norm_overlap_le_one
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b)
    (hω : ∀ z, ‖ω z‖ = 1) :
    ‖overlap a b ω π‖ ≤ 1 := by
  classical
  calc
    ‖overlap a b ω π‖ = ‖∑ z, numerator a b ω π z‖ := rfl
    _ ≤ ∑ z, ‖numerator a b ω π z‖ := norm_sum_le _ _
    _ ≤ ∑ z, mixtureMass a b π z := by
      apply Finset.sum_le_sum
      intro z hz
      exact norm_numerator_le_mixtureMass a b ω π z (hω z)
    _ = 1 := mixtureMass_sum a b π ha hb

/-- Deterministic modulus error; this is not a concentration statement. -/
theorem modulus_error_le (x y : ℂ) :
    |‖x‖ - ‖y‖| ≤ ‖x - y‖ :=
  abs_norm_sub_norm_le x y

/-- The exact factorization behind squared-modulus error conversion. -/
theorem squared_modulus_error_le (x y : ℂ) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := by
  calc
    |‖x‖ ^ 2 - ‖y‖ ^ 2| = |(‖x‖ - ‖y‖) * (‖x‖ + ‖y‖)| := by
      congr 1
      ring
    _ = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
      rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
    _ ≤ ‖x - y‖ * (‖x‖ + ‖y‖) :=
      mul_le_mul_of_nonneg_right (modulus_error_le x y)
        (add_nonneg (norm_nonneg x) (norm_nonneg y))

/-- If a complex estimate is within `η` of the overlap, its squared modulus
is within `η * (2 + η)` of the squared modulus of the overlap. No stochastic
or algorithmic guarantee that such an estimate is produced is assumed here. -/
theorem overlap_squared_modulus_error
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b)
    (hω : ∀ z, ‖ω z‖ = 1)
    (estimate : ℂ) (η : ℝ)
    (herr : ‖estimate - overlap a b ω π‖ ≤ η) :
    |‖estimate‖ ^ 2 - ‖overlap a b ω π‖ ^ 2| ≤ η * (2 + η) := by
  have hη : 0 ≤ η := le_trans (norm_nonneg _) herr
  have hS := norm_overlap_le_one a b ω π ha hb hω
  have hestimate : ‖estimate‖ ≤ η + 1 := by
    calc
      ‖estimate‖ = ‖(estimate - overlap a b ω π) + overlap a b ω π‖ := by
        congr 1
        ring
      _ ≤ ‖estimate - overlap a b ω π‖ + ‖overlap a b ω π‖ := norm_add_le _ _
      _ ≤ η + 1 := add_le_add herr hS
  have hsum : ‖estimate‖ + ‖overlap a b ω π‖ ≤ 2 + η := by linarith
  exact le_trans (squared_modulus_error_le estimate (overlap a b ω π))
    (mul_le_mul herr hsum
      (add_nonneg (norm_nonneg estimate) (norm_nonneg (overlap a b ω π))) hη)

end AdditiveDichotomyRebuild.MixtureEstimator
