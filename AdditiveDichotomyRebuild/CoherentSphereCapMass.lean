import AdditiveDichotomyRebuild.CoherentPolynomialCapMass
import AdditiveDichotomyRebuild.CoherentSphereResolution

/-!
# Actual coherent sphere cap mass from original polynomial constraints

This combines genuine Haar-cone sphere measure with the original-polynomial
local estimate. No coherent probability-normalization premise is needed to
prove cap mass vanishes. Higher-degree resolution and energy remain separate.
-/

namespace AdditiveDichotomyRebuild.CoherentSphereCapMass

open MeasureTheory Filter Metric
open scoped Topology
open PolynomialAnnihilationBridge HomogeneousChartReconstruction
open CoherentExcitationDecay CoherentDimensionBounds CoherentSphereResolution

noncomputable section
variable {β ν : Type*} [Fintype β] [DecidableEq β] [Fintype ν] [DecidableEq ν]

lemma continuous_transverseMass :
    Continuous (fun z : ComplexSphere (Option β) => transverseMass none z.val) := by
  unfold transverseMass
  exact continuous_finsetSum _ (fun i _ => (continuous_coordinate i).norm.pow 2)

lemma symmetricDimension_option (n : ℕ) :
    symmetricDimension (α := Option β) n = coherentDimension (Fintype.card β) n := by
  rw [symmetricDimension_eq]
  simp [coherentDimension]

/-- A fixed open sphere cap around the entire vacuum ray has actual coherent
mass tending to zero. The cap is obtained from the original polynomials,
not from a width-dependent parameter or an assumed recurrence. -/
theorem original_constraints_actual_open_cap_mass
    (d : ν → ℕ) (F : ν → MvPolynomial (Option β) ℂ)
    (hF : ∀ k, (F k).IsHomogeneous (d k))
    (hzero : ∀ k, MvPolynomial.eval vacuumPoint (F k) = 0)
    (hinj : Function.Injective (PolynomialJacobianNormalForm.jacobianAtZero
      (fun k => chartRestriction (F k)))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      IsOpen {z : ComplexSphere (Option β) | transverseMass none z.val < δ / 8} ∧
      (∀ z : ComplexSphere (Option β), transverseMass none z.val = 0 →
        transverseMass none z.val < δ / 8) ∧
      ∀ x : (N : ℕ) → symmetricSector (α := Option β) N,
        (∀ᶠ N in atTop, ‖(x N).val‖ = 1 ∧
          (∀ k, polynomialOperator (F k) (sectorEmbedding N (x N)) = 0) ∧
          inner ℂ (EuclideanSpace.single (fun _ : Fin N => none) 1) (x N).val = 0) →
        Tendsto (fun N => (coherentMeasure N (x N).val).real
          {z : ComplexSphere (Option β) | transverseMass none z.val < δ / 8})
          atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hδ1, hmass⟩ :=
    CoherentPolynomialCapMass.original_constraints_vanishing_cap_mass
      (Ω := ComplexSphere (Option β)) d F hF hzero hinj
  refine ⟨δ, hδ, hδ1, isOpen_lt continuous_transverseMass continuous_const, ?_, ?_⟩
  · intro z hz
    rw [hz]
    positivity
  · intro x hx
    have hS : MeasurableSet {z : ComplexSphere (Option β) |
        transverseMass none z.val ≤ δ / 8} :=
      measurableSet_le continuous_transverseMass.measurable measurable_const
    have ht := hmass (sigma (Option β)) (fun z => z.val)
      (fun z => mem_sphere_zero_iff_norm.mp z.property)
      continuous_transverseMass.measurable x hx
    have hclosed : Tendsto (fun N => (coherentMeasure N (x N).val).real
        {z : ComplexSphere (Option β) | transverseMass none z.val ≤ δ / 8})
        atTop (𝓝 0) := by
      simpa only [coherentMeasure_real_apply _ _ _ hS, symmetricDimension_option] using ht
    apply squeeze_zero (fun _ => measureReal_nonneg) _ hclosed
    intro N
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz
    change transverseMass none z.val ≤ δ / 8
    exact (show transverseMass none z.val < δ / 8 from hz).le

end
end AdditiveDichotomyRebuild.CoherentSphereCapMass
