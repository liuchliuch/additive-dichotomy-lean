import AdditiveDichotomyRebuild.MixtureConcentration

/-!
# Fair-coin sampling and errors of the empirical estimator

A fair coin selects one of two squared-coordinate distributions.
The second branch sends the sampled index through the inverse permutation.
The resulting `PMF.bind` equals the mixture law in `MixtureConcentration`,
so its independent samples satisfy the same tail bounds.

Every empirical mean lies in the closed unit disk. On the event that
its complex error is at most `η`, its squared-modulus error is at most
`2 * η`. The estimates refer to exact distributions and exclude the
cost of finite-bit sampling and coordinate evaluation.
-/

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory
open AdditiveDichotomyRebuild.MixtureEstimator
open AdditiveDichotomyRebuild.MixtureConcentration

namespace AdditiveDichotomyRebuild.MixtureSamplerBridge

variable {Ω : Type*} [Fintype Ω]

/-- The squared-coordinate mass as an actual nonnegative real. -/
def squaredCoordinateNNMass (a : Ω → ℂ) (z : Ω) : ℝ≥0 :=
  NNReal.mk (‖a z‖ ^ 2) (sq_nonneg _)

/-- The unit-vector equality normalizes the coordinate law exactly. -/
def squaredCoordinatePMF (a : Ω → ℂ) (ha : IsUnitVector a) : PMF Ω := by
  classical
  refine PMF.ofFintype (fun z => (squaredCoordinateNNMass a z : ℝ≥0∞)) ?_
  have hsum : (∑ z, squaredCoordinateNNMass a z) = 1 := by
    apply NNReal.coe_injective
    simpa [squaredCoordinateNNMass, IsUnitVector] using ha
  exact_mod_cast hsum

@[simp] theorem squaredCoordinatePMF_apply
    (a : Ω → ℂ) (ha : IsUnitVector a) (z : Ω) :
    squaredCoordinatePMF a ha z = (squaredCoordinateNNMass a z : ℝ≥0∞) := by
  simp [squaredCoordinatePMF]

@[simp] theorem squaredCoordinatePMF_toReal
    (a : Ω → ℂ) (ha : IsUnitVector a) (z : Ω) :
    (squaredCoordinatePMF a ha z).toReal = ‖a z‖ ^ 2 := by
  simp [squaredCoordinateNNMass]

/-- Both outcomes have mass one half. `false` names the first branch. -/
def fairCoinPMF : PMF Bool := by
  refine PMF.ofFintype (fun _ => ((1 / 2 : ℝ≥0) : ℝ≥0∞)) ?_
  have hsum : (∑ _c : Bool, (1 / 2 : ℝ≥0)) = 1 := by
    norm_num [Fintype.sum_bool]
  exact_mod_cast hsum

@[simp] theorem fairCoinPMF_apply (c : Bool) :
    fairCoinPMF c = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  simp [fairCoinPMF]

@[simp] theorem fairCoinPMF_toReal (c : Bool) :
    (fairCoinPMF c).toReal = (1 / 2 : ℝ) := by
  simp

/-- Pushforward along the inverse permutation really sends mass at `π z`
to `z`. This is a calculation from `PMF.map`, not a stipulated formula. -/
theorem inversePermutationPMF_apply
    (p : PMF Ω) (π : Equiv.Perm Ω) (z : Ω) :
    PMF.map (fun w => π.symm w) p z = p (π z) := by
  classical
  have hiff (w : Ω) : z = π.symm w ↔ w = π z := by
    constructor
    · intro h
      simpa only [Equiv.apply_symm_apply] using (congrArg π h).symm
    · intro h
      simp [h]
  rw [PMF.map_apply, tsum_fintype]
  simp only [hiff]
  simp

/-- First branch: draw directly from `a`. Second branch: draw `w` from
`b`, then return `π.symm w`. -/
def samplerBranchPMF (a b : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) : Bool → PMF Ω
  | false => squaredCoordinatePMF a ha
  | true => PMF.map (fun w => π.symm w) (squaredCoordinatePMF b hb)

/-- The source's fair-coin conditional-sampling construction. -/
def mixtureSamplerPMF (a b : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) : PMF Ω :=
  fairCoinPMF.bind (samplerBranchPMF a b π ha hb)

/-- Expanding the actual bind and inverse pushforward gives the two masses. -/
theorem mixtureSamplerPMF_apply (a b : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (z : Ω) :
    mixtureSamplerPMF a b π ha hb z =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (squaredCoordinateNNMass a z : ℝ≥0∞) +
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) *
          (squaredCoordinateNNMass b (π z) : ℝ≥0∞) := by
  classical
  simp only [mixtureSamplerPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    samplerBranchPMF, fairCoinPMF_apply, inversePermutationPMF_apply,
    squaredCoordinatePMF_apply, add_comm]

/-- The fair-coin sampler has probability mass function `mixturePMF`. -/
theorem mixtureSamplerPMF_eq (a b : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) :
    mixtureSamplerPMF a b π ha hb = mixturePMF a b π ha hb := by
  apply PMF.ext
  intro z
  rw [mixtureSamplerPMF_apply, mixturePMF_apply]
  have hmass :
      (1 / 2 : ℝ≥0) * squaredCoordinateNNMass a z +
        (1 / 2 : ℝ≥0) * squaredCoordinateNNMass b (π z) =
      mixtureNNMass a b π z := by
    apply NNReal.coe_injective
    change (1 / 2 : ℝ) * ‖a z‖ ^ 2 + (1 / 2 : ℝ) * ‖b (π z)‖ ^ 2 =
      mixtureMass a b π z
    unfold mixtureMass
    ring
  exact_mod_cast hmass

@[simp] theorem mixtureSamplerPMF_toReal
    (a b : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (z : Ω) :
    (mixtureSamplerPMF a b π ha hb z).toReal = mixtureMass a b π z := by
  rw [mixtureSamplerPMF_eq, mixturePMF_toReal]

section Probability

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Equality of the full selected iid laws, not only their one-sample masses. -/
theorem sampler_iidLaw_eq (a b : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (N : ℕ) :
    iidLaw (mixtureSamplerPMF a b π ha hb) N =
      iidLaw (mixturePMF a b π ha hb) N := by
  rw [mixtureSamplerPMF_eq]

/-- The fair-coin sampler's actual empirical mean remains unbiased. -/
theorem integral_sampler_empirical_estimator
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (N : ℕ) (hN : 0 < N) :
    (∫ xs, empiricalMean (estimator a b ω π) N xs
      ∂iidLaw (mixtureSamplerPMF a b π ha hb) N) = overlap a b ω π := by
  rw [sampler_iidLaw_eq]
  exact integral_empirical_estimator a b ω π ha hb N hN

/-- A positive-length arithmetic mean of unit-disk values lies in the disk
for every sample tuple, including tuples outside the probability support. -/
theorem norm_empiricalMean_le_one (f : Ω → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1)
    (N : ℕ) (hN : 0 < N) (xs : Fin N → Ω) :
    ‖empiricalMean f N xs‖ ≤ 1 := by
  classical
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have hinv : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  unfold empiricalMean
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv]
  calc
    (N : ℝ)⁻¹ * ‖∑ i : Fin N, f (xs i)‖ ≤
        (N : ℝ)⁻¹ * ∑ i : Fin N, ‖f (xs i)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hinv
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hinv
      exact Finset.sum_le_sum (fun i _ => hf (xs i))
    _ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hNr

/-- The bound required for the sharp probability-error conversion. -/
theorem norm_empirical_estimator_le_one
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω) (hω : ∀ z, ‖ω z‖ = 1)
    (N : ℕ) (hN : 0 < N) (xs : Fin N → Ω) :
    ‖empiricalMean (estimator a b ω π) N xs‖ ≤ 1 := by
  exact norm_empiricalMean_le_one (estimator a b ω π)
    (fun z => norm_estimator_le_one a b ω π z (hω z)) N hN xs

/-- The squared-modulus estimate is pointwise a number in `[0,1]`. -/
theorem empirical_probability_mem_Icc
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω) (hω : ∀ z, ‖ω z‖ = 1)
    (N : ℕ) (hN : 0 < N) (xs : Fin N → Ω) :
    ‖empiricalMean (estimator a b ω π) N xs‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hb := norm_empirical_estimator_le_one a b ω π hω N hN xs
  constructor
  · exact sq_nonneg _
  · nlinarith [norm_nonneg (empiricalMean (estimator a b ω π) N xs)]

/-- Modulus error uses the same tolerance as complex error. -/
theorem empirical_estimator_modulus_error
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω)
    (N : ℕ) (xs : Fin N → Ω) (η : ℝ)
    (herr : ‖empiricalMean (estimator a b ω π) N xs - overlap a b ω π‖ ≤ η) :
    |‖empiricalMean (estimator a b ω π) N xs‖ - ‖overlap a b ω π‖| ≤ η := by
  exact (modulus_error_le _ _).trans herr

/-- Both the mean and target lie in the unit disk, so squared-modulus error
is at most `2η`, rather than the generic `η * (2 + η)` estimate. -/
theorem empirical_estimator_probability_error
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (hω : ∀ z, ‖ω z‖ = 1)
    (N : ℕ) (hN : 0 < N) (xs : Fin N → Ω) (η : ℝ)
    (herr : ‖empiricalMean (estimator a b ω π) N xs - overlap a b ω π‖ ≤ η) :
    |‖empiricalMean (estimator a b ω π) N xs‖ ^ 2 -
      ‖overlap a b ω π‖ ^ 2| ≤ 2 * η := by
  have hη : 0 ≤ η := (norm_nonneg _).trans herr
  have hmean := norm_empirical_estimator_le_one a b ω π hω N hN xs
  have htarget := norm_overlap_le_one a b ω π ha hb hω
  have hsum : ‖empiricalMean (estimator a b ω π) N xs‖ +
      ‖overlap a b ω π‖ ≤ 2 := by linarith
  calc
    |‖empiricalMean (estimator a b ω π) N xs‖ ^ 2 -
        ‖overlap a b ω π‖ ^ 2| ≤
        ‖empiricalMean (estimator a b ω π) N xs - overlap a b ω π‖ *
          (‖empiricalMean (estimator a b ω π) N xs‖ + ‖overlap a b ω π‖) :=
      squared_modulus_error_le _ _
    _ ≤ η * 2 := mul_le_mul herr hsum
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) hη
    _ = 2 * η := by ring

/-- Either derived error can fail only when the original complex error fails.
Thus a simultaneous guarantee costs no second union-bound factor. -/
theorem modulus_probability_bad_subset
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (hω : ∀ z, ‖ω z‖ = 1)
    (N : ℕ) (hN : 0 < N) (η : ℝ) :
    {xs : Fin N → Ω |
        η < |‖empiricalMean (estimator a b ω π) N xs‖ - ‖overlap a b ω π‖| ∨
        2 * η < |‖empiricalMean (estimator a b ω π) N xs‖ ^ 2 -
          ‖overlap a b ω π‖ ^ 2|} ⊆
      {xs | η < ‖empiricalMean (estimator a b ω π) N xs - overlap a b ω π‖} := by
  intro xs hx
  by_contra hn
  have herr : ‖empiricalMean (estimator a b ω π) N xs - overlap a b ω π‖ ≤ η :=
    le_of_not_gt hn
  rcases hx with hmod | hprob
  · exact (not_lt_of_ge (empirical_estimator_modulus_error a b ω π N xs η herr)) hmod
  · exact (not_lt_of_ge
      (empirical_estimator_probability_error a b ω π ha hb hω N hN xs η herr)) hprob

/-- Complex concentration under the iid law of the actual branch sampler. -/
theorem sampler_complex_tail (a b ω : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (hω : ∀ z, ‖ω z‖ = 1)
    (N : ℕ) (hN : 0 < N) (η : ℝ) (hη : 0 ≤ η) :
    (iidLaw (mixtureSamplerPMF a b π ha hb) N).real
        {xs | η < ‖empiricalMean (estimator a b ω π) N xs - overlap a b ω π‖} ≤
      4 * Real.exp (-(N : ℝ) * η ^ 2 / 8) := by
  rw [sampler_iidLaw_eq]
  exact mixture_estimator_tail a b ω π ha hb hω N hN η hη

/-- Simultaneous modulus tolerance `η` and squared-modulus tolerance `2η`
with the same exponential tail and the same chosen sample law. -/
theorem sampler_modulus_probability_tail
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (hω : ∀ z, ‖ω z‖ = 1)
    (N : ℕ) (hN : 0 < N) (η : ℝ) (hη : 0 ≤ η) :
    (iidLaw (mixtureSamplerPMF a b π ha hb) N).real
        {xs | η < |‖empiricalMean (estimator a b ω π) N xs‖ - ‖overlap a b ω π‖| ∨
          2 * η < |‖empiricalMean (estimator a b ω π) N xs‖ ^ 2 -
            ‖overlap a b ω π‖ ^ 2|} ≤
      4 * Real.exp (-(N : ℝ) * η ^ 2 / 8) := by
  exact (measureReal_mono (μ := iidLaw (mixtureSamplerPMF a b π ha hb) N)
    (modulus_probability_bad_subset a b ω π ha hb hω N hN η)).trans
      (sampler_complex_tail a b ω π ha hb hω N hN η hη)

theorem sampler_modulus_tail
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (hω : ∀ z, ‖ω z‖ = 1)
    (N : ℕ) (hN : 0 < N) (η : ℝ) (hη : 0 ≤ η) :
    (iidLaw (mixtureSamplerPMF a b π ha hb) N).real
        {xs | η < |‖empiricalMean (estimator a b ω π) N xs‖ - ‖overlap a b ω π‖|} ≤
      4 * Real.exp (-(N : ℝ) * η ^ 2 / 8) := by
  have hsub :
      {xs : Fin N → Ω |
        η < |‖empiricalMean (estimator a b ω π) N xs‖ - ‖overlap a b ω π‖|} ⊆
      {xs | η < ‖empiricalMean (estimator a b ω π) N xs - overlap a b ω π‖} := by
    intro xs hx
    exact lt_of_lt_of_le hx (modulus_error_le _ _)
  exact (measureReal_mono (μ := iidLaw (mixtureSamplerPMF a b π ha hb) N) hsub).trans
    (sampler_complex_tail a b ω π ha hb hω N hN η hη)

theorem sampler_probability_tail
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (hω : ∀ z, ‖ω z‖ = 1)
    (N : ℕ) (hN : 0 < N) (η : ℝ) (hη : 0 ≤ η) :
    (iidLaw (mixtureSamplerPMF a b π ha hb) N).real
        {xs | 2 * η < |‖empiricalMean (estimator a b ω π) N xs‖ ^ 2 -
          ‖overlap a b ω π‖ ^ 2|} ≤
      4 * Real.exp (-(N : ℝ) * η ^ 2 / 8) := by
  have hsub :
      {xs : Fin N → Ω |
        2 * η < |‖empiricalMean (estimator a b ω π) N xs‖ ^ 2 -
          ‖overlap a b ω π‖ ^ 2|} ⊆
      {xs | η < ‖empiricalMean (estimator a b ω π) N xs - overlap a b ω π‖} := by
    intro xs hx
    by_contra hn
    exact (not_lt_of_ge (empirical_estimator_probability_error a b ω π ha hb hω
      N hN xs η (le_of_not_gt hn))) hx
  exact (measureReal_mono (μ := iidLaw (mixtureSamplerPMF a b π ha hb) N) hsub).trans
    (sampler_complex_tail a b ω π ha hb hω N hN η hη)

/-- A concrete sample count gives simultaneous errors at most `η` and `2η`
except on a set of probability at most `δ`, under this sampler's iid law. -/
theorem sampler_modulus_probability_sufficient_samples
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (hω : ∀ z, ‖ω z‖ = 1)
    (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    (iidLaw (mixtureSamplerPMF a b π ha hb) (sufficientSamples η δ)).real
        {xs | η < |‖empiricalMean (estimator a b ω π) (sufficientSamples η δ) xs‖ -
              ‖overlap a b ω π‖| ∨
          2 * η < |‖empiricalMean (estimator a b ω π) (sufficientSamples η δ) xs‖ ^ 2 -
            ‖overlap a b ω π‖ ^ 2|} ≤ δ := by
  calc
    _ ≤ (iidLaw (mixtureSamplerPMF a b π ha hb) (sufficientSamples η δ)).real
        {xs | η < ‖empiricalMean (estimator a b ω π) (sufficientSamples η δ) xs -
          overlap a b ω π‖} :=
      measureReal_mono
        (μ := iidLaw (mixtureSamplerPMF a b π ha hb) (sufficientSamples η δ))
        (modulus_probability_bad_subset a b ω π ha hb hω
          (sufficientSamples η δ) (sufficientSamples_pos η δ) η)
    _ ≤ δ := by
      rw [sampler_iidLaw_eq]
      exact mixture_estimator_sufficient_samples a b ω π ha hb hω η δ hη hδ

end Probability

end AdditiveDichotomyRebuild.MixtureSamplerBridge
