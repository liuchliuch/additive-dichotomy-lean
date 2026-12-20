import AdditiveDichotomyRebuild.TensorCoordinateRelabeling
import AdditiveDichotomyRebuild.CoherentSphereResolution
import AdditiveDichotomyRebuild.CoherentDimensionBounds
import AdditiveDichotomyRebuild.FiniteCoherentCapLocalization

/-!
# Actual coherent cap mass at arbitrary projective regular zeros

All original polynomial kernels and tangent derivatives are literal. The
cap is an intrinsic open neighborhood of the entire unit phase ray, and
its actual sphere coherent measure tends to zero, including along arbitrary
cofinal width sequences without inventing valid tensors at omitted widths. Global energy decay and
higher-degree probability normalization are separate from this local result.
-/
namespace AdditiveDichotomyRebuild.CoherentFiniteZeroCaps

open MeasureTheory Filter Metric Set
open scoped Topology
open CoherentExcitationDecay PolynomialAnnihilationBridge
open ArbitraryVacuumExcitationDecay TensorCoordinateRelabeling
open CoherentSphereResolution CoherentDimensionBounds
open FiniteCoherentCapLocalization
noncomputable section

variable {α ν ι : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype ν] [DecidableEq ν]

def intrinsicCap (z₀ : EuclideanSpace ℂ α) (δ : ℝ) : Set (ComplexSphere α) :=
  {z | 1 - ‖inner ℂ z₀ z.val‖ ^ 2 < δ / 8}

def phaseRay (z₀ : EuclideanSpace ℂ α) : Set (ComplexSphere α) :=
  {z | ∃ c : ℂ, ‖c‖ = 1 ∧ z.val = c • z₀}

theorem intrinsicCap_open (z₀ : EuclideanSpace ℂ α) (δ : ℝ) :
    IsOpen (intrinsicCap z₀ δ) :=
  isOpen_lt (continuous_const.sub ((continuous_const.inner continuous_subtype_val).norm.pow 2))
    continuous_const

theorem phaseRay_subset_cap (z₀ : EuclideanSpace ℂ α) (hz₀ : ‖z₀‖ = 1)
    (δ : ℝ) (hδ : 0 < δ) : phaseRay z₀ ⊆ intrinsicCap z₀ δ := by
  rintro z ⟨c, hc, hz⟩
  change 1 - ‖inner ℂ z₀ z.val‖ ^ 2 < δ / 8
  rw [hz, inner_smul_right, inner_self_eq_norm_sq_to_K, hz₀]
  simpa [hc] using (div_pos hδ (by norm_num : (0 : ℝ) < 8))

/-- Original finite polynomial constraints produce a fixed open intrinsic
cap with vanishing actual coherent mass, at every regular projective zero. -/
theorem regular_zero_actual_cap_mass
    (a₀ : α) (d : ν → ℕ) (F : ν → MvPolynomial α ℂ)
    (hF : ∀ k, (F k).IsHomogeneous (d k))
    (z₀ : EuclideanSpace ℂ α) (hz₀ : ‖z₀‖ = 1)
    (hzero : ∀ k, MvPolynomial.eval z₀.ofLp (F k) = 0)
    (hjac : ProjectiveJacobianInjective F z₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      IsOpen (intrinsicCap z₀ δ) ∧ phaseRay z₀ ⊆ intrinsicCap z₀ δ ∧
      ∀ (w : ℕ → ℕ), Tendsto w atTop atTop →
      ∀ x : (k : ℕ) → symmetricSector (α := α) (w k),
        (∀ᶠ N in atTop, ‖(x N).val‖ = 1 ∧
          (∀ k, polynomialOperator (F k) (sectorEmbedding (w N) (x N)) = 0) ∧
          inner ℂ (coherentTensor (w N) z₀) (x N).val = 0) →
        Tendsto (fun N => (coherentMeasure (w N) (x N).val).real (intrinsicCap z₀ δ))
          atTop (𝓝 0) := by
  obtain ⟨δ, c, hδ, hδ1, hc, N₀, hdecay⟩ :=
    finite_alphabet_fixed_cap_decay a₀ d F hF z₀ hz₀ hzero hjac
  refine ⟨δ, hδ, hδ1, intrinsicCap_open z₀ δ, phaseRay_subset_cap z₀ hz₀ δ hδ, ?_⟩
  intro w hw x hx
  have hS := (intrinsicCap_open z₀ δ).measurableSet
  have ht := (coherentDimension_mul_exp_tendsto_zero (Fintype.card α - 1) c hc).comp hw
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => measureReal_nonneg)) _ ht
  filter_upwards [hw.eventually (eventually_ge_atTop N₀), hx] with k hk hinput
  rw [coherentMeasure_real_apply _ _ _ hS, symmetricDimension_eq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply cap_integral_le (sigma α) (intrinsicCap z₀ δ) hS
    (Real.exp_pos _).le (fun _ => sq_nonneg _)
  intro z hz
  exact hdecay (w k) hk (x k) z.val hinput.1
    (mem_sphere_zero_iff_norm.mp z.property) hinput.2.1 hinput.2.2
    (show 1 - ‖inner ℂ z₀ z.val‖ ^ 2 ≤ δ / 8 from le_of_lt hz)

/-- A finite family of regular projective zeros yields one actual open
neighborhood of all their complete phase rays with vanishing coherent mass.
No cap-mass hypothesis is supplied by the caller. -/
theorem finite_regular_zero_neighborhood [Fintype ι]
    (a₀ : α) (d : ν → ℕ) (F : ν → MvPolynomial α ℂ)
    (hF : ∀ k, (F k).IsHomogeneous (d k))
    (z₀ : ι → EuclideanSpace ℂ α) (hz₀ : ∀ i, ‖z₀ i‖ = 1)
    (hzero : ∀ i k, MvPolynomial.eval (z₀ i).ofLp (F k) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective F (z₀ i)) :
    ∃ V : Set (ComplexSphere α), IsOpen V ∧ (∀ i, phaseRay (z₀ i) ⊆ V) ∧
      ∀ (w : ℕ → ℕ), Tendsto w atTop atTop →
      ∀ x : (k : ℕ) → symmetricSector (α := α) (w k),
        (∀ᶠ N in atTop, ‖(x N).val‖ = 1 ∧
          (∀ k, polynomialOperator (F k) (sectorEmbedding (w N) (x N)) = 0) ∧
          ∀ i, inner ℂ (coherentTensor (w N) (z₀ i)) (x N).val = 0) →
        Tendsto (fun N => (coherentMeasure (w N) (x N).val).real V) atTop (𝓝 0) := by
  choose δ hδ hδ1 hopen hcontains hmass using
    (fun i => regular_zero_actual_cap_mass a₀ d F hF (z₀ i) (hz₀ i) (hzero i) (hjac i))
  refine ⟨⋃ i, intrinsicCap (z₀ i) (δ i), isOpen_iUnion hopen, ?_, ?_⟩
  · intro i z hz
    exact mem_iUnion.mpr ⟨i, hcontains i hz⟩
  · intro w hw x hx
    apply finite_cap_union_mass_tendsto_zero
    intro i
    apply hmass i w hw x
    filter_upwards [hx] with N hN
    exact ⟨hN.1, hN.2.1, hN.2.2 i⟩

end
end AdditiveDichotomyRebuild.CoherentFiniteZeroCaps
