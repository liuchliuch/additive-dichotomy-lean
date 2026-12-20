import Mathlib

/-!
# Compact energy localization away from isolated zeros

The compactness and Markov inequality argument in `analytic:localization`
uses probability measures and a continuous nonnegative energy. It assumes
that the energy integrals tend to zero and that the mass of an open
neighborhood of the isolated zero locus tends to zero. The construction
of the coherent measures and the polynomial estimates furnishing these
hypotheses are separate.
-/

namespace AdditiveDichotomyRebuild.CoherentLocalizationAssembly

open MeasureTheory Filter Set
open scoped Topology

section CompactEnergy

variable {α : Type*} [TopologicalSpace α] [CompactSpace α]

/-- The lower bound away from all allowed zero neighborhoods is derived
from actual compactness and continuity, not an energy-gap premise. -/
theorem energy_gap_off_open_cover {E : α → ℝ} (hE : Continuous E)
    (hE0 : ∀ x, 0 ≤ E x) {V N : Set α} (hV : IsOpen V) (hN : IsOpen N)
    (hz : ∀ x, E x = 0 → x ∈ V ∪ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ (V ∪ N)ᶜ, c ≤ E x := by
  by_cases hne : ((V ∪ N)ᶜ).Nonempty
  · have hcompact : IsCompact (V ∪ N)ᶜ := (hV.union hN).isClosed_compl.isCompact
    obtain ⟨x, hx, hmin⟩ := hcompact.exists_isMinOn hne hE.continuousOn
    have hp : 0 < E x := by
      apply lt_of_le_of_ne (hE0 x)
      intro he
      exact hx (hz x he.symm)
    exact ⟨E x, hp, fun y hy => hmin hy⟩
  · exact ⟨1, by norm_num, fun x hx => False.elim (hne ⟨x, hx⟩)⟩

end CompactEnergy

section Probability

variable {α : Type*} [MeasurableSpace α]

theorem complement_mass_le_energy (μ : Measure α) [IsFiniteMeasure μ]
    {E : α → ℝ} (hE0 : ∀ x, 0 ≤ E x) (hEi : Integrable E μ)
    {V N : Set α} {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x ∈ (V ∪ N)ᶜ, c ≤ E x) :
    μ.real Nᶜ ≤ μ.real V + (∫ x, E x ∂μ) / c := by
  have hsub : Nᶜ ⊆ V ∪ {x | c ≤ E x} := by
    intro x hx
    by_cases hv : x ∈ V
    · exact Or.inl hv
    · exact Or.inr (hgap x (by simpa only [mem_compl_iff, mem_union, not_or] using And.intro hv hx))
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hE0) hEi c
  have hlevel : μ.real {x | c ≤ E x} ≤ (∫ x, E x ∂μ) / c :=
    (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hmark)
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hlevel))

variable [TopologicalSpace α] [CompactSpace α] [BorelSpace α]

/-- The final concentration step on any compact measurable ambient space.
V may be a phase-invariant union of neighborhoods of finitely many rays;
it need not be a finite set of representatives on the unit sphere. -/
theorem probability_concentrates_in_neighborhood
    (μ : ℕ → Measure α) [∀ n, IsProbabilityMeasure (μ n)]
    {E : α → ℝ} (hE : Continuous E) (hE0 : ∀ x, 0 ≤ E x)
    {V N : Set α} (hV : IsOpen V) (hN : IsOpen N)
    (hz : ∀ x, E x = 0 → x ∈ V ∪ N)
    (henergy : Tendsto (fun n => ∫ x, E x ∂μ n) atTop (𝓝 0))
    (hvanish : Tendsto (fun n => (μ n).real V) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real N) atTop (𝓝 1) := by
  obtain ⟨c, hc, hgap⟩ := energy_gap_off_open_cover hE hE0 hV hN hz
  have hint (n : ℕ) : Integrable E (μ n) :=
    hE.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace E)
  have hcomp : Tendsto (fun n => (μ n).real Nᶜ) atTop (𝓝 0) :=
    squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => complement_mass_le_energy (μ n) hE0 (hint n) hc hgap)
      (by simpa only [zero_div, zero_add] using hvanish.add (henergy.div_const c))
  have hNreal (n : ℕ) : (μ n).real N = 1 - (μ n).real Nᶜ := by
    simpa only [compl_compl] using
      probReal_compl_eq_one_sub (μ := μ n) hN.measurableSet.compl
  convert (tendsto_const_nhds.sub hcomp) using 1
  · funext n
    exact hNreal n
  · simp

theorem no_sequence_when_zero_locus_has_vanishing_neighborhood
    (μ : ℕ → Measure α) [∀ n, IsProbabilityMeasure (μ n)]
    {E : α → ℝ} (hE : Continuous E) (hE0 : ∀ x, 0 ≤ E x)
    {V : Set α} (hV : IsOpen V) (hz : ∀ x, E x = 0 → x ∈ V)
    (henergy : Tendsto (fun n => ∫ x, E x ∂μ n) atTop (𝓝 0))
    (hvanish : Tendsto (fun n => (μ n).real V) atTop (𝓝 0)) : False := by
  have ht := probability_concentrates_in_neighborhood μ hE hE0 hV isOpen_empty
    (by simpa only [union_empty] using hz) henergy hvanish
  have hzlim : Tendsto (fun n => (μ n).real (∅ : Set α)) atTop (𝓝 0) := by simp
  have he : (0 : ℝ) = 1 := tendsto_nhds_unique hzlim ht
  norm_num at he

end Probability

section PolynomialEnergy

variable {α ι σ : Type*} [Fintype ι]

noncomputable def finiteEnergy (f : ι → α → ℂ) (x : α) : ℝ := ∑ i, ‖f i x‖ ^ 2

theorem finiteEnergy_nonneg (f : ι → α → ℂ) (x : α) : 0 ≤ finiteEnergy f x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem finiteEnergy_eq_zero_iff (f : ι → α → ℂ) (x : α) :
    finiteEnergy f x = 0 ↔ ∀ i, f i x = 0 := by
  unfold finiteEnergy
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (‖f i x‖))]
  constructor
  · intro h i
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ _)))
  · intro h i hi
    simp [h i]

variable [TopologicalSpace α]

theorem finiteEnergy_continuous (f : ι → α → ℂ) (hf : ∀ i, Continuous (f i)) :
    Continuous (finiteEnergy f) :=
  continuous_finsetSum _ (fun i _ => (hf i).norm.pow 2)

variable [CompactSpace α] [MeasurableSpace α] [BorelSpace α]

/-- Concrete finite polynomial energy on any continuous coordinate image,
including a normalized finite-dimensional sphere. Its continuity,
nonnegativity, and exact common-zero set are derived, not supplied. -/
theorem polynomial_energy_concentration
    (μ : ℕ → Measure α) [∀ n, IsProbabilityMeasure (μ n)]
    (p : ι → MvPolynomial σ ℂ) (z : α → σ → ℂ) (hzcont : Continuous z)
    {V N : Set α} (hV : IsOpen V) (hN : IsOpen N)
    (hzero : ∀ x, (∀ i, MvPolynomial.eval (z x) (p i) = 0) → x ∈ V ∪ N)
    (henergy : Tendsto
      (fun n => ∫ x, finiteEnergy (fun i y => MvPolynomial.eval (z y) (p i)) x ∂μ n)
      atTop (𝓝 0))
    (hvanish : Tendsto (fun n => (μ n).real V) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real N) atTop (𝓝 1) := by
  apply probability_concentrates_in_neighborhood μ
    (finiteEnergy_continuous _ (fun i => (MvPolynomial.continuous_eval (p i)).comp hzcont))
    (finiteEnergy_nonneg _) hV hN ?_ henergy hvanish
  intro x hx
  exact hzero x ((finiteEnergy_eq_zero_iff _ x).mp hx)

end PolynomialEnergy
end AdditiveDichotomyRebuild.CoherentLocalizationAssembly
