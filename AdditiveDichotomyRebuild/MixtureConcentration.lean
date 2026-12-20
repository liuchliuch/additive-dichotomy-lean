import AdditiveDichotomyRebuild.MixtureEstimator

/-!
# Concentration of the bounded mixture estimator

The normalized finite masses define `mixturePMF`. The finite product
measure `iidLaw p N` has independent coordinates with common marginal
`p.toMeasure`. Applying Hoeffding's lemma to the real and imaginary
parts and taking a union bound gives a tail estimate for the complex
empirical mean and a sufficient sample count.

These bounds concern the exact probability law. They do not account
for the cost of sampling or evaluating coordinates at finite precision.
-/

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory
open AdditiveDichotomyRebuild.MixtureEstimator

namespace AdditiveDichotomyRebuild.MixtureConcentration

variable {Ω : Type*} [Fintype Ω]

/-- The previously derived real mass, regarded as a nonnegative real. -/
def mixtureNNMass (a b : Ω → ℂ) (π : Equiv.Perm Ω) (z : Ω) : ℝ≥0 :=
  NNReal.mk (mixtureMass a b π z) (mixtureMass_nonneg a b π z)

/-- An actual mathlib probability mass function, without renormalization. -/
def mixturePMF (a b : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) : PMF Ω := by
  classical
  refine PMF.ofFintype (fun z => (mixtureNNMass a b π z : ℝ≥0∞)) ?_
  have hsum : (∑ z, mixtureNNMass a b π z) = 1 := by
    apply NNReal.coe_injective
    simpa [mixtureNNMass] using mixtureMass_sum a b π ha hb
  exact_mod_cast hsum

@[simp] theorem mixturePMF_apply (a b : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (z : Ω) :
    mixturePMF a b π ha hb z = (mixtureNNMass a b π z : ℝ≥0∞) := by
  simp [mixturePMF]

@[simp] theorem mixturePMF_toReal (a b : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (z : Ω) :
    (mixturePMF a b π ha hb z).toReal = mixtureMass a b π z := by
  simp [mixtureNNMass]

section Probability

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The probability expectation really is the finite expectation already used. -/
theorem integral_mixturePMF (a b : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (f : Ω → ℂ) :
    (∫ z, f z ∂(mixturePMF a b π ha hb).toMeasure) =
      finiteExpectation (mixtureMass a b π) f := by
  rw [PMF.integral_eq_sum]
  simp [finiteExpectation, Complex.real_smul, mixtureNNMass]

/-- Unbiasedness as a Bochner integral under an actual probability measure. -/
theorem integral_estimator (a b ω : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) :
    (∫ z, estimator a b ω π z ∂(mixturePMF a b π ha hb).toMeasure) =
      overlap a b ω π := by
  rw [integral_mixturePMF, estimator_expectation]

/-- The entire sample space and its joint law, for exactly `N` samples. -/
def iidLaw (p : PMF Ω) (N : ℕ) : Measure (Fin N → Ω) :=
  Measure.pi (fun _ : Fin N => p.toMeasure)

instance iidLaw_isProbabilityMeasure (p : PMF Ω) (N : ℕ) :
    IsProbabilityMeasure (iidLaw p N) := by
  unfold iidLaw
  infer_instance

/-- Independence is obtained from the constructed product, not a hypothesis. -/
theorem iid_coordinates (p : PMF Ω) (N : ℕ) :
    iIndepFun (fun i : Fin N => fun xs : Fin N → Ω => xs i) (iidLaw p N) := by
  exact iIndepFun_pi (fun _ => measurable_id.aemeasurable)

/-- Each coordinate has exactly the desired marginal distribution. -/
theorem iid_marginal (p : PMF Ω) (N : ℕ) (i : Fin N) :
    Measure.map (fun xs : Fin N → Ω => xs i) (iidLaw p N) = p.toMeasure := by
  exact (measurePreserving_eval (fun _ : Fin N => p.toMeasure) i).map_eq

/-- Any coordinate-wise observable is independent across the samples. -/
theorem iid_observables {E : Type*} [MeasurableSpace E]
    (p : PMF Ω) (N : ℕ) (f : Ω → E) :
    iIndepFun (fun i : Fin N => fun xs : Fin N → Ω => f (xs i))
      (iidLaw p N) := by
  exact iIndepFun_pi (fun _ => (measurable_of_countable f).aemeasurable)

/-- Integrating a coordinate observable uses its proved marginal. -/
theorem integral_iid_coordinate (p : PMF Ω) (N : ℕ) (f : Ω → ℂ) (i : Fin N) :
    (∫ xs, f (xs i) ∂iidLaw p N) = ∫ z, f z ∂p.toMeasure := by
  have hmap := integral_map (μ := iidLaw p N)
    (show AEMeasurable (fun xs : Fin N → Ω => xs i) (iidLaw p N) from
      (measurable_pi_apply i).aemeasurable)
    ((measurable_of_countable f).aestronglyMeasurable
      (μ := Measure.map (fun xs : Fin N → Ω => xs i) (iidLaw p N)))
  rw [iid_marginal p N i] at hmap
  exact hmap.symm

/-- The ordinary arithmetic mean. `N = 0` is totalized to zero; every
concentration and unbiasedness theorem below explicitly requires `0 < N`. -/
def empiricalMean (f : Ω → ℂ) (N : ℕ) (xs : Fin N → Ω) : ℂ :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, f (xs i)

theorem integral_empiricalMean (p : PMF Ω) (f : Ω → ℂ)
    (N : ℕ) (hN : 0 < N) :
    (∫ xs, empiricalMean f N xs ∂iidLaw p N) = ∫ z, f z ∂p.toMeasure := by
  classical
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  unfold empiricalMean
  rw [integral_smul, integral_finsetSum]
  · simp only [integral_iid_coordinate, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ N, smul_smul, inv_mul_cancel₀ hNr, one_smul]
  · intro i hi
    exact Integrable.of_finite

/-- The empirical mixture estimate is unbiased under its actual iid law. -/
theorem integral_empirical_estimator (a b ω : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (N : ℕ) (hN : 0 < N) :
    (∫ xs, empiricalMean (estimator a b ω π) N xs
      ∂iidLaw (mixturePMF a b π ha hb) N) = overlap a b ω π := by
  rw [integral_empiricalMean _ _ _ hN, integral_estimator]

/-- A centered empirical mean for one real coordinate. -/
def realCenteredMean (p : PMF Ω) (f : Ω → ℝ) (N : ℕ)
    (xs : Fin N → Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (f (xs i) - ∫ z, f z ∂p.toMeasure)

/-- Hoeffding's lemma for an actual bounded observable of the base sample. -/
theorem centered_subgaussian (p : PMF Ω) (f : Ω → ℝ)
    (hf : ∀ z, |f z| ≤ 1) :
    HasSubgaussianMGF (fun z => f z - ∫ w, f w ∂p.toMeasure) 1 p.toMeasure := by
  have hbound : ∀ᵐ z ∂p.toMeasure, f z ∈ Set.Icc (-1 : ℝ) 1 :=
    Filter.Eventually.of_forall (fun z => abs_le.mp (hf z))
  have h := hasSubgaussianMGF_of_mem_Icc
    (measurable_of_countable f).aemeasurable hbound
  norm_num at h ⊢
  exact h

/-- Pull back the centered base observable along a product coordinate. -/
theorem centered_coordinate_subgaussian (p : PMF Ω) (f : Ω → ℝ)
    (hf : ∀ z, |f z| ≤ 1) (N : ℕ) (i : Fin N) :
    HasSubgaussianMGF
      (fun xs : Fin N → Ω => f (xs i) - ∫ z, f z ∂p.toMeasure)
      1 (iidLaw p N) := by
  have hmap : HasSubgaussianMGF
      (fun z => f z - ∫ w, f w ∂p.toMeasure) 1
      (Measure.map (fun xs : Fin N → Ω => xs i) (iidLaw p N)) := by
    rw [iid_marginal p N i]
    exact centered_subgaussian p f hf
  exact HasSubgaussianMGF.of_map
    (show AEMeasurable (fun xs : Fin N → Ω => xs i) (iidLaw p N) from
      (measurable_pi_apply i).aemeasurable) hmap

/-- The centered empirical mean is sub-Gaussian with parameter `1/N`.
Neither independence nor the mgf inequality is accepted as an input. -/
theorem realCenteredMean_subgaussian (p : PMF Ω) (f : Ω → ℝ)
    (hf : ∀ z, |f z| ≤ 1) (N : ℕ) (hN : 0 < N) :
    HasSubgaussianMGF (realCenteredMean p f N) (N : ℝ≥0)⁻¹ (iidLaw p N) := by
  classical
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have hind := iid_observables p N (fun z => f z - ∫ w, f w ∂p.toMeasure)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ)
    (c := fun _ : Fin N => (1 : ℝ≥0)) hind
    (fun i _ => centered_coordinate_subgaussian p f hf N i)
  have hscaled := hsum.const_mul (N : ℝ)⁻¹
  have hparam :
      (NNReal.mk (((N : ℝ)⁻¹) ^ 2) (sq_nonneg _)) *
        (∑ _i : Fin N, (1 : ℝ≥0)) = (N : ℝ≥0)⁻¹ := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_inv,
      NNReal.coe_natCast, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hNr]
  unfold NNReal.mk at hparam
  rw [hparam] at hscaled
  exact hscaled

/-- A two-sided real-coordinate bound, including the lower tail via negation. -/
theorem realCenteredMean_abs_tail (p : PMF Ω) (f : Ω → ℝ)
    (hf : ∀ z, |f z| ≤ 1) (N : ℕ) (hN : 0 < N)
    (t : ℝ) (ht : 0 ≤ t) :
    (iidLaw p N).real {xs | t ≤ |realCenteredMean p f N xs|} ≤
      2 * Real.exp (-(N : ℝ) * t ^ 2 / 2) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have hg := realCenteredMean_subgaussian p f hf N hN
  have hp := hg.measure_ge_le ht
  have hm := hg.neg.measure_ge_le ht
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at hp hm
  have he : -t ^ 2 / (2 * (N : ℝ)⁻¹) =
      -(N : ℝ) * t ^ 2 / 2 := by
    field_simp [hNr]
  rw [he] at hp hm
  have hsub : {xs | t ≤ |realCenteredMean p f N xs|} ⊆
      {xs | t ≤ realCenteredMean p f N xs} ∪
        {xs | t ≤ -realCenteredMean p f N xs} := by
    intro xs hx
    by_cases hs : 0 ≤ realCenteredMean p f N xs
    · exact Or.inl (by simpa only [Set.mem_ofPred_eq, abs_of_nonneg hs] using hx)
    · exact Or.inr (by simpa only [Set.mem_ofPred_eq, abs_of_neg (lt_of_not_ge hs)] using hx)
  calc
    (iidLaw p N).real {xs | t ≤ |realCenteredMean p f N xs|} ≤
        (iidLaw p N).real
          ({xs | t ≤ realCenteredMean p f N xs} ∪
            {xs | t ≤ -realCenteredMean p f N xs}) := measureReal_mono hsub
    _ ≤ (iidLaw p N).real {xs | t ≤ realCenteredMean p f N xs} +
        (iidLaw p N).real {xs | t ≤ -realCenteredMean p f N xs} :=
      measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(N : ℝ) * t ^ 2 / 2) := by
      change (iidLaw p N).real {xs | t ≤ -realCenteredMean p f N xs} ≤
        Real.exp (-(N : ℝ) * t ^ 2 / 2) at hm
      linarith

/-- On the finite base space, the integral commutes with the real coordinate. -/
theorem integral_re (p : PMF Ω) (f : Ω → ℂ) :
    (∫ z, (f z).re ∂p.toMeasure) = (∫ z, f z ∂p.toMeasure).re := by
  simp [PMF.integral_eq_sum, Complex.real_smul, Complex.mul_re]

/-- On the finite base space, the integral commutes with the imaginary coordinate. -/
theorem integral_im (p : PMF Ω) (f : Ω → ℂ) :
    (∫ z, (f z).im ∂p.toMeasure) = (∫ z, f z ∂p.toMeasure).im := by
  simp [PMF.integral_eq_sum, Complex.real_smul, Complex.mul_im]

theorem empiricalMean_sub_integral_re (p : PMF Ω) (f : Ω → ℂ)
    (N : ℕ) (hN : 0 < N) (xs : Fin N → Ω) :
    (empiricalMean f N xs - ∫ z, f z ∂p.toMeasure).re =
      realCenteredMean p (fun z => (f z).re) N xs := by
  classical
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have hsum : (∑ i : Fin N, f (xs i)).re = ∑ i : Fin N, (f (xs i)).re :=
    map_sum Complex.reAddGroupHom _ _
  simp only [empiricalMean, realCenteredMean, Complex.sub_re, Complex.smul_re,
    smul_eq_mul, hsum, integral_re, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNr]

theorem empiricalMean_sub_integral_im (p : PMF Ω) (f : Ω → ℂ)
    (N : ℕ) (hN : 0 < N) (xs : Fin N → Ω) :
    (empiricalMean f N xs - ∫ z, f z ∂p.toMeasure).im =
      realCenteredMean p (fun z => (f z).im) N xs := by
  classical
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have hsum : (∑ i : Fin N, f (xs i)).im = ∑ i : Fin N, (f (xs i)).im :=
    map_sum Complex.imAddGroupHom _ _
  simp only [empiricalMean, realCenteredMean, Complex.sub_im, Complex.smul_im,
    smul_eq_mul, hsum, integral_im, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNr]

/-- Complex iid Hoeffding bound, with a deliberately simple split at `η/2`.
The resulting constant is `8`; no asymptotic notation hides the constants. -/
theorem empiricalMean_complex_tail (p : PMF Ω) (f : Ω → ℂ)
    (hf : ∀ z, ‖f z‖ ≤ 1) (N : ℕ) (hN : 0 < N)
    (η : ℝ) (hη : 0 ≤ η) :
    (iidLaw p N).real
        {xs | η < ‖empiricalMean f N xs - ∫ z, f z ∂p.toMeasure‖} ≤
      4 * Real.exp (-(N : ℝ) * η ^ 2 / 8) := by
  have hre := realCenteredMean_abs_tail p (fun z => (f z).re)
    (fun z => (Complex.abs_re_le_norm (f z)).trans (hf z)) N hN
    (η / 2) (by positivity)
  have him := realCenteredMean_abs_tail p (fun z => (f z).im)
    (fun z => (Complex.abs_im_le_norm (f z)).trans (hf z)) N hN
    (η / 2) (by positivity)
  have hexp : -(N : ℝ) * (η / 2) ^ 2 / 2 = -(N : ℝ) * η ^ 2 / 8 := by ring
  rw [hexp] at hre him
  have hsub :
      {xs | η < ‖empiricalMean f N xs - ∫ z, f z ∂p.toMeasure‖} ⊆
      {xs | η / 2 ≤ |realCenteredMean p (fun z => (f z).re) N xs|} ∪
      {xs | η / 2 ≤ |realCenteredMean p (fun z => (f z).im) N xs|} := by
    intro xs hx
    change η < ‖empiricalMean f N xs - ∫ z, f z ∂p.toMeasure‖ at hx
    have hn := Complex.norm_le_abs_re_add_abs_im
      (empiricalMean f N xs - ∫ z, f z ∂p.toMeasure)
    rw [empiricalMean_sub_integral_re p f N hN xs,
      empiricalMean_sub_integral_im p f N hN xs] at hn
    by_cases hr : η / 2 ≤ |realCenteredMean p (fun z => (f z).re) N xs|
    · exact Or.inl hr
    · exact Or.inr (by dsimp; linarith)
  calc
    (iidLaw p N).real
        {xs | η < ‖empiricalMean f N xs - ∫ z, f z ∂p.toMeasure‖} ≤
        (iidLaw p N).real
          ({xs | η / 2 ≤ |realCenteredMean p (fun z => (f z).re) N xs|} ∪
            {xs | η / 2 ≤ |realCenteredMean p (fun z => (f z).im) N xs|}) :=
      measureReal_mono hsub
    _ ≤ (iidLaw p N).real
          {xs | η / 2 ≤ |realCenteredMean p (fun z => (f z).re) N xs|} +
        (iidLaw p N).real
          {xs | η / 2 ≤ |realCenteredMean p (fun z => (f z).im) N xs|} :=
      measureReal_union_le _ _
    _ ≤ 4 * Real.exp (-(N : ℝ) * η ^ 2 / 8) := by linarith

/-- The concentration conclusion for the manuscript's concrete estimator. -/
theorem mixture_estimator_tail (a b ω : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (hω : ∀ z, ‖ω z‖ = 1)
    (N : ℕ) (hN : 0 < N) (η : ℝ) (hη : 0 ≤ η) :
    (iidLaw (mixturePMF a b π ha hb) N).real
        {xs | η < ‖empiricalMean (estimator a b ω π) N xs - overlap a b ω π‖} ≤
      4 * Real.exp (-(N : ℝ) * η ^ 2 / 8) := by
  have h := empiricalMean_complex_tail (mixturePMF a b π ha hb)
    (estimator a b ω π)
    (fun z => norm_estimator_le_one a b ω π z (hω z)) N hN η hη
  simpa only [integral_estimator] using h

/-- A concrete sufficient inequality on the number of samples. -/
theorem mixture_estimator_failure_le (a b ω : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (hω : ∀ z, ‖ω z‖ = 1)
    (N : ℕ) (hN : 0 < N) (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ)
    (hbudget : 8 * Real.log (4 / δ) / η ^ 2 ≤ (N : ℝ)) :
    (iidLaw (mixturePMF a b π ha hb) N).real
        {xs | η < ‖empiricalMean (estimator a b ω π) N xs - overlap a b ω π‖} ≤
      δ := by
  have hηsq : 0 < η ^ 2 := sq_pos_of_pos hη
  have hmul : 8 * Real.log (4 / δ) ≤ (N : ℝ) * η ^ 2 :=
    (div_le_iff₀ hηsq).mp hbudget
  have hexpArg : -(N : ℝ) * η ^ 2 / 8 ≤ -Real.log (4 / δ) := by linarith
  have hfour : 0 < 4 / δ := by positivity
  have hexp : Real.exp (-Real.log (4 / δ)) = δ / 4 := by
    rw [Real.exp_neg, Real.exp_log hfour]
    field_simp [ne_of_gt hδ]
  calc
    (iidLaw (mixturePMF a b π ha hb) N).real
        {xs | η < ‖empiricalMean (estimator a b ω π) N xs - overlap a b ω π‖} ≤
        4 * Real.exp (-(N : ℝ) * η ^ 2 / 8) :=
      mixture_estimator_tail a b ω π ha hb hω N hN η hη.le
    _ ≤ 4 * Real.exp (-Real.log (4 / δ)) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexpArg) (by norm_num)
    _ = δ := by rw [hexp]; ring

/-- An integer budget, at least one, which satisfies the explicit inequality. -/
def sufficientSamples (η δ : ℝ) : ℕ :=
  max 1 ⌈8 * Real.log (4 / δ) / η ^ 2⌉₊

theorem sufficientSamples_pos (η δ : ℝ) : 0 < sufficientSamples η δ := by
  exact lt_of_lt_of_le (by decide : 0 < (1 : ℕ)) (le_max_left _ _)

theorem sufficientSamples_budget (η δ : ℝ) :
    8 * Real.log (4 / δ) / η ^ 2 ≤ (sufficientSamples η δ : ℝ) := by
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_max_right 1 _))

/-- The integer budget has the expected quantitative size. For the usual
failure-probability range `0 < δ ≤ 1`, rounding costs at most one sample. -/
theorem sufficientSamples_le (η δ : ℝ) (hη : 0 < η)
    (hδ : 0 < δ) (hδone : δ ≤ 1) :
    (sufficientSamples η δ : ℝ) ≤ 1 + 8 * Real.log (4 / δ) / η ^ 2 := by
  have hratio : 1 < 4 / δ := (lt_div_iff₀ hδ).2 (by linarith)
  have hlog : 0 < Real.log (4 / δ) := Real.log_pos hratio
  have hA : 0 < 8 * Real.log (4 / δ) / η ^ 2 := by positivity
  have hceil := Nat.ceil_lt_add_one hA.le
  unfold sufficientSamples
  rw [Nat.cast_max, Nat.cast_one]
  apply max_le
  · linarith
  · linarith

/-- A uniform numerical witness for the claimed `O(η⁻² log(1/δ))`
sample size in the conventional range `0 < η ≤ 1`, `0 < δ ≤ 1/2`.
No complexity class or computational running time is asserted. -/
theorem sufficientSamples_order_bound (η δ : ℝ)
    (hη : 0 < η) (hηone : η ≤ 1) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    (sufficientSamples η δ : ℝ) ≤ 26 * Real.log (1 / δ) / η ^ 2 := by
  have hηsq : 0 < η ^ 2 := sq_pos_of_pos hη
  have hηsqone : η ^ 2 ≤ 1 := by nlinarith
  have hinv : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).2 (by linarith)
  have hlogmono : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log (by norm_num) hinv
  have hlogtwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogsplit : Real.log (4 / δ) = 2 * Real.log 2 + Real.log (1 / δ) := by
    have heq : 4 / δ = (2 : ℝ) ^ 2 * (1 / δ) := by ring
    rw [heq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  have hlogbound : Real.log (4 / δ) ≤ 3 * Real.log (1 / δ) := by
    linarith
  have hbudget := sufficientSamples_le η δ hη hδ (by linarith)
  apply hbudget.trans
  apply (le_div_iff₀ hηsq).2
  have hcancel : (1 + 8 * Real.log (4 / δ) / η ^ 2) * η ^ 2 =
      η ^ 2 + 8 * Real.log (4 / δ) := by
    field_simp [ne_of_gt hηsq]
  rw [hcancel]
  linarith

/-- The requested failure guarantee with a concrete, fully chosen sample count. -/
theorem mixture_estimator_sufficient_samples
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (hω : ∀ z, ‖ω z‖ = 1)
    (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    (iidLaw (mixturePMF a b π ha hb) (sufficientSamples η δ)).real
        {xs | η < ‖empiricalMean (estimator a b ω π) (sufficientSamples η δ) xs -
          overlap a b ω π‖} ≤ δ := by
  exact mixture_estimator_failure_le a b ω π ha hb hω
    (sufficientSamples η δ) (sufficientSamples_pos η δ) η δ hη hδ
    (sufficientSamples_budget η δ)

end Probability

end AdditiveDichotomyRebuild.MixtureConcentration
