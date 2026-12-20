import AdditiveDichotomyRebuild.CoherentLocalizationAssembly

/-!
# Finite ray-cap assembly for coherent localization

The isolated locus is allowed to be a finite family of complete phase rays,
not incorrectly a finite set of sphere representatives. Actual cap mass
limits and actual energy/probability hypotheses are retained visibly. Their
construction is supplied by the separate polynomial/sphere modules.
-/

namespace AdditiveDichotomyRebuild.FiniteCoherentCapLocalization

open MeasureTheory Filter Set
open scoped Topology
open CoherentLocalizationAssembly

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι]

theorem finite_cap_union_mass_tendsto_zero
    (μ : ℕ → Measure α) [∀ n, IsFiniteMeasure (μ n)]
    (V : ι → Set α)
    (hV : ∀ i, Tendsto (fun n => (μ n).real (V i)) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real (⋃ i, V i)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => ∑ i, (μ n).real (V i)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun i _ => hV i)
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => measureReal_iUnion_fintype_le V) hsum

variable [TopologicalSpace α] [CompactSpace α] [BorelSpace α]

/-- Compact energy localization with an actual finite family of caps around
sets F_i. Each F_i may be the entire phase orbit of one projective zero. -/
theorem concentration_from_finite_ray_caps
    (μ : ℕ → Measure α) [∀ n, IsProbabilityMeasure (μ n)]
    {E : α → ℝ} (hE : Continuous E) (hE0 : ∀ x, 0 ≤ E x)
    (F V : ι → Set α) {Y N : Set α}
    (hVopen : ∀ i, IsOpen (V i)) (hcover : ∀ i, F i ⊆ V i)
    (hNopen : IsOpen N) (hYN : Y ⊆ N)
    (hzero : ∀ x, E x = 0 → x ∈ Y ∨ ∃ i, x ∈ F i)
    (henergy : Tendsto (fun n => ∫ x, E x ∂μ n) atTop (𝓝 0))
    (hcaps : ∀ i, Tendsto (fun n => (μ n).real (V i)) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real N) atTop (𝓝 1) := by
  apply probability_concentrates_in_neighborhood μ hE hE0
    (isOpen_iUnion hVopen) hNopen _ henergy
    (finite_cap_union_mass_tendsto_zero μ V hcaps)
  intro x hx
  rcases hzero x hx with hY | ⟨i, hi⟩
  · exact Or.inr (hYN hY)
  · exact Or.inl (mem_iUnion.mpr ⟨i, hcover i hi⟩)

/-- When no residual zero locus remains, concentration in the empty set
contradicts probability normalization. -/
theorem no_sequence_from_finite_ray_caps
    (μ : ℕ → Measure α) [∀ n, IsProbabilityMeasure (μ n)]
    {E : α → ℝ} (hE : Continuous E) (hE0 : ∀ x, 0 ≤ E x)
    (F V : ι → Set α) (hVopen : ∀ i, IsOpen (V i))
    (hcover : ∀ i, F i ⊆ V i)
    (hzero : ∀ x, E x = 0 → ∃ i, x ∈ F i)
    (henergy : Tendsto (fun n => ∫ x, E x ∂μ n) atTop (𝓝 0))
    (hcaps : ∀ i, Tendsto (fun n => (μ n).real (V i)) atTop (𝓝 0)) : False := by
  have h := concentration_from_finite_ray_caps μ hE hE0 F V
    (Y := ∅) (N := ∅) hVopen hcover isOpen_empty (Subset.rfl)
    (fun x hx => Or.inr (hzero x hx)) henergy hcaps
  have hz : Tendsto (fun n => (μ n).real (∅ : Set α)) atTop (𝓝 0) := by simp
  have he : (0 : ℝ) = 1 := tendsto_nhds_unique hz h
  norm_num at he

end AdditiveDichotomyRebuild.FiniteCoherentCapLocalization
