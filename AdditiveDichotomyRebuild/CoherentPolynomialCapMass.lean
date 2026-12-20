import AdditiveDichotomyRebuild.OriginalPolynomialExcitationDecay
import AdditiveDichotomyRebuild.CoherentDimensionBounds

/-!
# Original polynomial constraints force vanishing coherent cap integrals

This composes the verified original-polynomial local decay theorem with the
literal binomial dimension factor and integration. The one-particle measure
is an actual probability measure, and the cap is a measurable preimage of
the true transverse mass. This is not the sphere resolution/energy theorem.
-/

namespace AdditiveDichotomyRebuild.CoherentPolynomialCapMass

open MeasureTheory Filter
open scoped Topology
open PolynomialAnnihilationBridge HomogeneousChartReconstruction
open CoherentExcitationDecay CoherentDimensionBounds

noncomputable section

variable {β ν Ω : Type*} [Fintype β] [DecidableEq β] [Fintype ν] [DecidableEq ν]
variable [MeasurableSpace Ω]

/-- The cutoff is fixed by the polynomial family before the probability
space, coherent parametrization, and all input widths are quantified.
Input hypotheses are eventual, so width zero causes no vacuous premise. -/
theorem original_constraints_vanishing_cap_mass
    (d : ν → ℕ) (F : ν → MvPolynomial (Option β) ℂ)
    (hF : ∀ k, (F k).IsHomogeneous (d k))
    (hzero : ∀ k, MvPolynomial.eval vacuumPoint (F k) = 0)
    (hinj : Function.Injective (PolynomialJacobianNormalForm.jacobianAtZero
      (fun k => chartRestriction (F k)))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Z : Ω → EuclideanSpace ℂ (Option β)),
        (∀ z, ‖Z z‖ = 1) → Measurable (fun z => transverseMass none (Z z)) →
        ∀ x : (N : ℕ) → symmetricSector (α := Option β) N,
        (∀ᶠ N in atTop, ‖(x N).val‖ = 1 ∧
          (∀ k, polynomialOperator (F k) (sectorEmbedding N (x N)) = 0) ∧
          inner ℂ (EuclideanSpace.single (fun _ : Fin N => none) 1) (x N).val = 0) →
        Tendsto (fun N => (coherentDimension (Fintype.card β) N : ℝ) *
          ∫ z in {z | transverseMass none (Z z) ≤ δ / 8},
            ‖inner ℂ (coherentTensor N (Z z)) (x N).val‖ ^ 2 ∂μ)
          atTop (𝓝 0) := by
  obtain ⟨δ, c, hδ, hδ1, hc, N₀, hdecay⟩ :=
    OriginalPolynomialExcitationDecay.homogeneous_constraints_fixed_cap_decay
      d F hF hzero hinj
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro μ hμ Z hZ hm x hx
  have hS : MeasurableSet {z | transverseMass none (Z z) ≤ δ / 8} :=
    measurableSet_le hm measurable_const
  apply dimension_weighted_cap_integral_tendsto_zero (fun _ => μ)
    _ hS _ (Fintype.card β) c hc (fun _ _ => sq_nonneg _)
  filter_upwards [eventually_ge_atTop N₀, hx] with N hN hinput
  intro z hz
  exact hdecay N hN (x N) (Z z) hinput.1 (hZ z) hinput.2.1 hinput.2.2 hz

end
end AdditiveDichotomyRebuild.CoherentPolynomialCapMass
