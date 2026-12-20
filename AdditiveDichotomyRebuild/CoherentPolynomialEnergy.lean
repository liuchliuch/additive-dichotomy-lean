import AdditiveDichotomyRebuild.CoherentFullResolution
import AdditiveDichotomyRebuild.PolynomialEnergyCommutator
import AdditiveDichotomyRebuild.HomogeneousWordPresentation
import AdditiveDichotomyRebuild.CoherentEnergyDenominator

/-!
# Coherent energy of a homogeneous polynomial

Expanding a homogeneous polynomial over its finite support expresses
the integral of its squared modulus against the coherent measure as
the squared norm of the corresponding creation operator applied to the
tensor, divided by a rising factorial. The finite-sector adjoint gives
the equivalent expectation formula. Neither identity requires the
tensor to lie in an annihilator kernel.
-/
namespace AdditiveDichotomyRebuild.CoherentPolynomialEnergy
open CoherentExcitationDecay CoherentSphereResolution CoherentFullResolution
open PolynomialExcitationRecurrence PolynomialAnnihilationBridge PolynomialEnergyCommutator
open CoherentEnergyDenominator CoherentDimensionBounds MeasureTheory
open scoped BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Change of measure for the actual coherent density, with no normalization assumption. -/
theorem integral_coherentMeasure (n : ℕ) (x : TensorHilbert n α)
    (g : ComplexSphere α → ℝ) :
    (∫ z, g z ∂coherentMeasure n x) =
      (symmetricDimension (α := α) n : ℝ) *
        ∫ z, g z * ‖inner ℂ (coherentTensor n z.val) x‖ ^ 2 ∂sigma α := by
  rw [coherentMeasure, integral_withDensity_eq_integral_toReal_smul
    (continuous_coherentDensity n x).measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (coherentDensity_nonneg n x _), smul_eq_mul]
  unfold coherentDensity
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  ring

/-- The square-root bosonic word normalization has the exact falling-factorial square. -/
theorem wordNormalization_norm_sq (n r : ℕ) :
    ‖wordNormalization n r‖ ^ 2 = ((n + r).descFactorial r : ℝ) := by
  simp [wordNormalization, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Pointwise coherent creation identity after taking actual squared norms. -/
theorem creation_coherent_norm_sq {κ : Type*} [Fintype κ]
    (n r : ℕ) (c : κ → ℂ) (v : κ → Fin r → α)
    (x : symmetricSector (α := α) n) (z : EuclideanSpace ℂ α) :
    ‖inner ℂ (coherentTensor (n + r) z)
      (polynomialSectorCreation n r (∑ k, c k • wordPolynomial r (v k)) x).val‖ ^ 2 =
    ((n + r).descFactorial r : ℝ) *
      (‖MvPolynomial.eval z (∑ k, c k • wordPolynomial r (v k))‖ ^ 2 *
        ‖inner ℂ (coherentTensor n z) x.val‖ ^ 2) := by
  have h := congrArg (fun q : ℂ => ‖q‖ ^ 2)
    (polynomialCreation_coherent_overlap n r c v x z)
  change ‖inner ℂ
    (polynomialSectorCreation n r (∑ k, c k • wordPolynomial r (v k)) x).val
    (coherentTensor (n + r) z)‖ ^ 2 =
      ‖(wordNormalization n r * MvPolynomial.eval z (∑ k, c k • wordPolynomial r (v k))) *
        inner ℂ x.val (coherentTensor n z)‖ ^ 2 at h
  rw [norm_inner_symm] at h
  rw [norm_mul, mul_pow, norm_mul, mul_pow, wordNormalization_norm_sq,
    norm_inner_symm x.val (coherentTensor n z)] at h
  simpa only [mul_assoc] using h

/-- The source rising denominator is positive in every degree, including r=0. -/
theorem energyDenominator_pos (n r : ℕ) :
    (0 : ℝ) < ((n + Fintype.card α).ascFactorial r : ℝ) := by
  have hp := Fintype.card_pos (α := α)
  convert rising_denominator_pos (Fintype.card α - 1) n r using 1 <;> congr 2 <;> omega

/-- Exact dimension/factorial cancellation with the actual source dimension. -/
theorem energyDimension_identity (n r : ℕ) :
    (symmetricDimension (α := α) (n + r) : ℝ) * ((n + r).descFactorial r : ℝ) =
      (symmetricDimension (α := α) n : ℝ) * ((n + Fintype.card α).ascFactorial r : ℝ) := by
  have hp := Fintype.card_pos (α := α)
  have he : n + (Fintype.card α - 1) + 1 = n + Fintype.card α := by omega
  simpa only [coherentDimension, ← symmetricDimension_eq, he] using
    dimension_mul_descFactorial_real (Fintype.card α - 1) n r

/-- Exact energy for any fixed-degree word presentation of an actual polynomial. -/
theorem integral_word_polynomial_energy {κ : Type*} [Fintype κ]
    (n r : ℕ) (c : κ → ℂ) (v : κ → Fin r → α)
    (x : symmetricSector (α := α) n) :
    (∫ z : ComplexSphere α,
      ‖MvPolynomial.eval z.val (∑ k, c k • wordPolynomial r (v k))‖ ^ 2
        ∂coherentMeasure n x.val) =
      ‖polynomialSectorCreation n r (∑ k, c k • wordPolynomial r (v k)) x‖ ^ 2 /
        ((n + Fintype.card α).ascFactorial r : ℝ) := by
  let y := polynomialSectorCreation n r (∑ k, c k • wordPolynomial r (v k)) x
  have h := coherent_resolution (n + r) y.val y.property
  simp_rw [show y.val =
      (polynomialSectorCreation n r (∑ k, c k • wordPolynomial r (v k)) x).val from rfl,
    creation_coherent_norm_sq] at h
  rw [integral_const_mul, ← mul_assoc, energyDimension_identity] at h
  rw [integral_coherentMeasure]
  apply (eq_div_iff (ne_of_gt (energyDenominator_pos (α := α) n r))).mpr
  calc
    _ = ((symmetricDimension (α := α) n : ℝ) * ((n + Fintype.card α).ascFactorial r : ℝ)) *
        (∫ z : ComplexSphere α,
          ‖MvPolynomial.eval z.val (∑ k, c k • wordPolynomial r (v k))‖ ^ 2 *
          ‖inner ℂ (coherentTensor n z.val) x.val‖ ^ 2 ∂sigma α) := by ring
    _ = _ := h

/-- Every homogeneous polynomial has the required literal finite-support word presentation. -/
theorem homogeneous_word_presentation (r : ℕ) (f : MvPolynomial α ℂ) (hf : f.IsHomogeneous r) :
    ∃ v : f.support → Fin r → α,
      (∑ d : f.support, f.coeff d.val • wordPolynomial r (v d)) = f := by
  let v : f.support → Fin r → α := fun d =>
    HomogeneousWordPresentation.chosenWord r d.val (hf.degree_eq_sum_deg_support d.property).symm
  refine ⟨v, ?_⟩
  calc
    _ = ∑ d : f.support, MvPolynomial.monomial d.val (f.coeff d.val) := by
      apply Finset.sum_congr rfl
      intro d _
      exact HomogeneousWordPresentation.chosenWord_polynomial r d.val
        (hf.degree_eq_sum_deg_support d.property).symm _
    _ = ∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d) :=
      Finset.sum_attach f.support (fun d => MvPolynomial.monomial d (f.coeff d))
    _ = f := f.support_sum_monomial_coeff

/-- Source analytic:energy: exact integral/norm identity for every actual homogeneous polynomial.
No annihilation premise is needed for this equality. -/
theorem integral_polynomial_energy (n r : ℕ) (f : MvPolynomial α ℂ)
    (hf : f.IsHomogeneous r) (x : symmetricSector (α := α) n) :
    (∫ z : ComplexSphere α, ‖MvPolynomial.eval z.val f‖ ^ 2 ∂coherentMeasure n x.val) =
      ‖polynomialSectorCreation n r f x‖ ^ 2 / ((n + Fintype.card α).ascFactorial r : ℝ) := by
  obtain ⟨v, hv⟩ := homogeneous_word_presentation r f hf
  simpa only [hv] using integral_word_polynomial_energy n r (fun d : f.support => f.coeff d.val) v x

/-- The same source energy identity with the actual annihilator/adjoint expectation numerator. -/
theorem integral_polynomial_energy_expectation (n r : ℕ) (f : MvPolynomial α ℂ)
    (hf : f.IsHomogeneous r) (x : symmetricSector (α := α) n) :
    ((∫ z : ComplexSphere α, ‖MvPolynomial.eval z.val f‖ ^ 2 ∂coherentMeasure n x.val : ℝ) : ℂ) =
      inner ℂ x (polynomialSectorOperator n r f (polynomialSectorCreation n r f x)) /
        ((n + Fintype.card α).ascFactorial r : ℂ) := by
  rw [integral_polynomial_energy n r f hf x, polynomial_energy_eq_norm_sq]
  push_cast
  rfl

end
end AdditiveDichotomyRebuild.CoherentPolynomialEnergy
