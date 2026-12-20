import AdditiveDichotomyRebuild.CoherentFiniteZeroCaps
import AdditiveDichotomyRebuild.HomogeneousPolynomialEnergyBounds
import AdditiveDichotomyRebuild.CoherentFullResolution

/-!
# Coherent localization from original polynomial constraints

The proof uses actual sphere measures, actual polynomial annihilation,
actual projective derivatives, and actual symmetric Euclidean tensors.
Probability normalization, energy decay, fixed cap decay and finite-cap
assembly are derived, not supplied as premises. Cofinal physical widths
are permitted, so the bulk application needs no tensors at omitted widths.
-/
namespace AdditiveDichotomyRebuild.CoherentLocalizationOriginal

open MeasureTheory Filter Metric Set
open scoped Topology
open CoherentExcitationDecay PolynomialAnnihilationBridge
open ArbitraryVacuumExcitationDecay CoherentSphereResolution
open CoherentFiniteZeroCaps CoherentLocalizationAssembly HomogeneousPolynomialEnergyBounds
noncomputable section

variable {α ν ι : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype ν] [DecidableEq ν] [Fintype ι]

/-- Suppose the common zeros of a finite homogeneous family lie in `Y`
or on finitely many rays with injective projective Jacobian. As the
widths tend to infinity, symmetric unit tensors in the common kernel,
eventually orthogonal to the coherent tensors on those rays, have
coherent mass tending to one in every open neighborhood of `Y`.
The set `Y` need not be closed. -/
theorem coherent_localization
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
    (N : Set (ComplexSphere α)) (hN : IsOpen N) (hYN : Y ⊆ N) :
    Tendsto (fun k => (coherentMeasure (w k) (x k).val).real N) atTop (𝓝 1) := by
  let μ : ℕ → Measure (ComplexSphere α) := fun k => coherentMeasure (w k) (x k).val
  letI (k : ℕ) : IsProbabilityMeasure (μ k) :=
    CoherentFullResolution.coherentMeasure_isProbability (w k) (x k).val
      (x k).property (hunit k)
  obtain ⟨V, hV, hcontains, hmass⟩ :=
    finite_regular_zero_neighborhood a₀ d F hF z₀ hz₀ hzero hjac
  have hVmass : Tendsto (fun k => (μ k).real V) atTop (𝓝 0) := by
    apply hmass w hw x
    filter_upwards [horth] with k hk
    exact ⟨hunit k, hker k, hk⟩
  have hzcont : Continuous (fun z : ComplexSphere α => z.val.ofLp) :=
    continuous_pi (fun i => continuous_coordinate i)
  have hint (j : ν) (k : ℕ) : Integrable
      (fun z : ComplexSphere α => ‖MvPolynomial.eval z.val.ofLp (F j)‖ ^ 2) (μ k) :=
    (((MvPolynomial.continuous_eval (F j)).comp hzcont).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have henergy_j (j : ν) : Tendsto
      (fun k => ∫ z : ComplexSphere α,
        ‖MvPolynomial.eval z.val.ofLp (F j)‖ ^ 2 ∂μ k) atTop (𝓝 0) :=
    homogeneous_unit_kernel_energy_tendsto_zero (d j) (F j) (hF j) w hw x
      hunit (fun k => hker k j)
  have henergy : Tendsto (fun k => ∫ z : ComplexSphere α,
      finiteEnergy (fun j z => MvPolynomial.eval z.val.ofLp (F j)) z ∂μ k)
      atTop (𝓝 0) := by
    have hs : Tendsto (fun k => ∑ j, ∫ z : ComplexSphere α,
        ‖MvPolynomial.eval z.val.ofLp (F j)‖ ^ 2 ∂μ k) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun j _ => henergy_j j)
    have he (k : ℕ) : (∫ z : ComplexSphere α,
        finiteEnergy (fun j z => MvPolynomial.eval z.val.ofLp (F j)) z ∂μ k) =
        ∑ j, ∫ z : ComplexSphere α,
          ‖MvPolynomial.eval z.val.ofLp (F j)‖ ^ 2 ∂μ k :=
      integral_finsetSum _ (fun j _ => hint j k)
    simpa only [he] using hs
  apply polynomial_energy_concentration μ F _ hzcont hV hN _ henergy hVmass
  intro z hz
  rcases hcover z hz with hy | ⟨i, hi⟩
  · exact Or.inr (hYN hy)
  · exact Or.inl (hcontains i hi)

/-- No cofinal sequence of exact constrained unit tensors orthogonal to all
regular zero rays exists when there is no residual projective zero locus. -/
theorem no_sequence_when_all_zeros_regular
    (a₀ : α) (d : ν → ℕ) (F : ν → MvPolynomial α ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (d j))
    (z₀ : ι → EuclideanSpace ℂ α) (hz₀ : ∀ i, ‖z₀ i‖ = 1)
    (hzero : ∀ i j, MvPolynomial.eval (z₀ i).ofLp (F j) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective F (z₀ i))
    (hcover : ∀ z : ComplexSphere α,
      (∀ j, MvPolynomial.eval z.val.ofLp (F j) = 0) → ∃ i, z ∈ phaseRay (z₀ i))
    (w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (x : ∀ k, symmetricSector (α := α) (w k))
    (hunit : ∀ k, ‖(x k).val‖ = 1)
    (hker : ∀ k j, polynomialOperator (F j) (sectorEmbedding (w k) (x k)) = 0)
    (horth : ∀ᶠ k in atTop, ∀ i, inner ℂ (coherentTensor (w k) (z₀ i)) (x k).val = 0) : False := by
  have ht := coherent_localization a₀ d F hF z₀ hz₀ hzero hjac ∅
    (fun z hz => Or.inr (hcover z hz)) w hw x hunit hker horth ∅ isOpen_empty Subset.rfl
  have hz : Tendsto (fun k => (coherentMeasure (w k) (x k).val).real (∅ : Set (ComplexSphere α)))
      atTop (𝓝 0) := by simp
  have he : (0 : ℝ) = 1 := tendsto_nhds_unique hz ht
  norm_num at he

end
end AdditiveDichotomyRebuild.CoherentLocalizationOriginal
