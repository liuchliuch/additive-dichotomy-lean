import AdditiveDichotomyRebuild.ClosedMatrixFlowLieCoordinates
import AdditiveDichotomyRebuild.NativeCompactFlowTangent

/-! The elementary isolation step in the closed subgroup theorem.  A linear
subspace disjoint from the actual flow Lie algebra has no nonzero sufficiently
small vector whose exponential lies in the closed unitary matrix group. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixSubgroupLog

noncomputable section
open Filter ClosedMatrixFlowLie NativeCompactFlowTangent
open scoped Topology Matrix Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _

/-- Unitarity of the entire actual flow forces its generator to be skew-Hermitian.
This follows by differentiating `exp(tX)† exp(tX)=1` at zero. -/
theorem skew_of_unitary_flow (X : Matrix ι ι ℂ)
    (hunitary : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ unitary (Matrix ι ι ℂ)) :
    Xᴴ = -X := by
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  have hp := hd.star.mul hd
  simp only [Pi.mul_def] at hp
  have hf : (fun t : ℝ => star (NormedSpace.exp (t • X)) *
      NormedSpace.exp (t • X)) = (fun _ => (1 : Matrix ι ι ℂ)) := by
    funext t
    exact Unitary.star_mul_self_of_mem (hunitary t)
  rw [hf] at hp
  have he := hp.unique (hasDerivAt_const (0 : ℝ) (1 : Matrix ι ι ℂ))
  simp only [zero_smul, NormedSpace.exp_zero, star_one, mul_one, one_mul] at he
  exact eq_neg_of_add_eq_zero_left he

/-- For an actual unitary exponential, the negative exponential is its adjoint. -/
theorem exp_neg_eq_star (X : Matrix ι ι ℂ)
    (hunitary : NormedSpace.exp X ∈ unitary (Matrix ι ι ℂ)) :
    NormedSpace.exp (-X) = (NormedSpace.exp X)ᴴ := by
  have he : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right]
    simp
  have hu : (NormedSpace.exp X)ᴴ * NormedSpace.exp X = 1 :=
    Unitary.star_mul_self_of_mem hunitary
  calc
    NormedSpace.exp (-X) =
        ((NormedSpace.exp X)ᴴ * NormedSpace.exp X) * NormedSpace.exp (-X) := by
          rw [hu, one_mul]
    _ = (NormedSpace.exp X)ᴴ := by rw [mul_assoc, he, mul_one]

/-- Actual normalized limits of small group logarithms belong to the flow Lie
algebra; skew-Hermitianity and all real-time membership are conclusions. -/
theorem tangent_mem_flow (H : Submonoid (Matrix ι ι ℂ))
    (hclosed : IsClosed (H : Set (Matrix ι ι ℂ)))
    (hunitary : (H : Set (Matrix ι ι ℂ)) ⊆ unitary (Matrix ι ι ℂ))
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (Z : ℕ → Matrix ι ι ℂ) (hne : ∀ j, Z j ≠ 0)
    (hzero : Tendsto Z atTop (𝓝 0))
    (hmem : ∀ j, NormedSpace.exp (Z j) ∈ H)
    (X : Matrix ι ι ℂ)
    (hdir : Tendsto (fun j => ‖Z j‖⁻¹ • Z j) atTop (𝓝 X)) :
    X ∈ matrixFlowLieSubalgebra H hclosed := by
  have hminus j : NormedSpace.exp (-Z j) ∈ H := by
    rw [exp_neg_eq_star (Z j) (hunitary (hmem j))]
    exact hstar _ (hmem j)
  have hf := closed_submonoid_tangent_flow H hclosed Z hne hzero hmem hminus X hdir
  exact (mem_matrixFlowLieSubalgebra H hclosed X).mpr
    ⟨skew_of_unitary_flow X (fun t => hunitary (hf t)), hf⟩

/-- The genuine complement-isolation theorem, without a supplied tangent,
flow, or exponential-isolation oracle. Only group structure and disjointness
from the already constructed flow Lie algebra are assumed. -/
theorem complement_exp_isolated (H : Submonoid (Matrix ι ι ℂ))
    (hclosed : IsClosed (H : Set (Matrix ι ι ℂ)))
    (hunitary : (H : Set (Matrix ι ι ℂ)) ⊆ unitary (Matrix ι ι ℂ))
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (N : Submodule ℝ (Matrix ι ι ℂ))
    (hdisjoint : Disjoint (matrixFlowLieSubalgebra H hclosed).toSubmodule N) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Y ∈ N, ‖Y‖ < ε → NormedSpace.exp Y ∈ H → Y = 0 := by
  by_contra h
  push Not at h
  have hex (j : ℕ) : ∃ Y : Matrix ι ι ℂ, Y ∈ N ∧ ‖Y‖ < 1 / ((j : ℝ) + 1) ∧
      NormedSpace.exp Y ∈ H ∧ Y ≠ 0 := h _ (by positivity)
  choose Z hN hnorm hmem hne using hex
  have hzero : Tendsto Z atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => (hnorm j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hsphere j : ‖Z j‖⁻¹ • Z j ∈ Metric.sphere (0 : Matrix ι ι ℂ) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using norm_smul_inv_norm (𝕜 := ℝ) (hne j)
  obtain ⟨X, hX, φ, hφ, hdir⟩ := (isCompact_sphere (0 : Matrix ι ι ℂ) 1).tendsto_subseq hsphere
  have hXN : X ∈ N := N.closed_of_finiteDimensional.mem_of_tendsto hdir
    (Eventually.of_forall (fun j => N.smul_mem _ (hN (φ j))))
  have hXL : X ∈ matrixFlowLieSubalgebra H hclosed :=
    tangent_mem_flow H hclosed hunitary hstar (Z ∘ φ) (fun j => hne (φ j))
      (hzero.comp hφ.tendsto_atTop) (fun j => hmem (φ j)) X hdir
  have hXzero : X = 0 := Submodule.disjoint_def.mp hdisjoint X hXL hXN
  simp only [hXzero, Metric.mem_sphere, dist_self, zero_ne_one] at hX

end
end AdditiveDichotomyRebuild.ClosedMatrixSubgroupLog
