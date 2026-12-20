import AdditiveDichotomyRebuild.CoherentLocalizationOriginal
import Mathlib.Topology.NhdsSet

/-! Original coherent localization for every neighborhood, not only open sets.
No measurable-set assumption is needed for the enclosing neighborhood: finite
outer measure monotonicity and the probability upper bound suffice. -/
namespace AdditiveDichotomyRebuild.CoherentLocalizationNeighborhood
open MeasureTheory Filter Metric Set
open scoped Topology
open CoherentExcitationDecay PolynomialAnnihilationBridge
open ArbitraryVacuumExcitationDecay CoherentSphereResolution CoherentFiniteZeroCaps
noncomputable section

/-- Open-neighborhood concentration implies concentration on every actual
set neighborhood, including nonmeasurable supersets, by outer measure monotonicity. -/
theorem probability_concentrates_on_neighborhood
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ℕ → Measure X) [∀ k, IsProbabilityMeasure (μ k)]
    (Y N : Set X) (hN : N ∈ 𝓝ˢ Y)
    (hopen : ∀ U : Set X, IsOpen U → Y ⊆ U →
      Tendsto (fun k => (μ k).real U) atTop (𝓝 1)) :
    Tendsto (fun k => (μ k).real N) atTop (𝓝 1) := by
  obtain ⟨U, hU, hYU, hUN⟩ := mem_nhdsSet_iff_exists.mp hN
  exact (hopen U hU hYU).squeeze tendsto_const_nhds
    (fun k => measureReal_mono hUN) (fun k => measureReal_le_one)

variable {α ν ι : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype ν] [DecidableEq ν] [Fintype ι]

/-- The source conclusion for every fixed neighborhood of the residual set.
All analytic inputs are derived from the original homogeneous constraints. -/
theorem coherent_localization_every_neighborhood
    (a₀ : α) (d : ν → ℕ) (F : ν → MvPolynomial α ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (d j))
    (z₀ : ι → EuclideanSpace ℂ α) (hz₀ : ∀ i, ‖z₀ i‖ = 1)
    (hzero : ∀ i j, MvPolynomial.eval (z₀ i).ofLp (F j) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective F (z₀ i))
    (Y : Set (ComplexSphere α))
    (hcover : ∀ z : ComplexSphere α,
      (∀ j, MvPolynomial.eval z.val.ofLp (F j) = 0) →
        z ∈ Y ∨ ∃ i, z ∈ phaseRay (z₀ i))
    (w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (x : ∀ k, symmetricSector (α := α) (w k))
    (hunit : ∀ k, ‖(x k).val‖ = 1)
    (hker : ∀ k j, polynomialOperator (F j) (sectorEmbedding (w k) (x k)) = 0)
    (horth : ∀ᶠ k in atTop, ∀ i, inner ℂ (coherentTensor (w k) (z₀ i)) (x k).val = 0)
    (N : Set (ComplexSphere α)) (hN : N ∈ 𝓝ˢ Y) :
    Tendsto (fun k => (coherentMeasure (w k) (x k).val).real N) atTop (𝓝 1) := by
  let μ : ℕ → Measure (ComplexSphere α) := fun k => coherentMeasure (w k) (x k).val
  let (k : ℕ) : IsProbabilityMeasure (μ k) :=
    CoherentFullResolution.coherentMeasure_isProbability (w k) (x k).val
      (x k).property (hunit k)
  apply probability_concentrates_on_neighborhood μ Y N hN
  intro U hU hYU
  exact CoherentLocalizationOriginal.coherent_localization
    a₀ d F hF z₀ hz₀ hzero hjac Y hcover w hw x hunit hker horth U hU hYU

end
end AdditiveDichotomyRebuild.CoherentLocalizationNeighborhood
