import AdditiveDichotomyRebuild.BulkSchmidtNeighborhood
import AdditiveDichotomyRebuild.BulkUnaryOverlap
import AdditiveDichotomyRebuild.CoherentSphereResolution

/-!
# Fixed sphere neighborhoods for the bulk exclusion argument

The open set below is the actual finite union of determinant sublevel sets,
pulled back to the same complex unit sphere used by coherent localization.
It contains the literal matrix-rank-at-most-one union and implies the actual
small-Schmidt condition on one of the actual qubit legs. An explicit positive
threshold depends only on the fixed bulk exponent, never on width or tensor.
-/

namespace AdditiveDichotomyRebuild.RankOneSchmidtNeighborhood

open scoped BigOperators Matrix Topology
open BulkTensorGeometry BulkQubitSchmidt BulkPhysicalOverlap BulkReplicaCommutant
open BulkUnaryOverlap BulkSchmidtNeighborhood CoherentSphereResolution

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {α c ι : Type*} [Fintype α] [DecidableEq α] [Fintype c] [DecidableEq c]

/-- The actual union of the rank-one flattening varieties on the unit sphere.
Rank at most one includes the algebraic cone vertex, which is absent on the sphere. -/
def rankOneLegLocus (e : ι → α ≃ Fin 2 × c) : Set (ComplexSphere α) :=
  {a | ∃ leg, Matrix.rank (legMatrix (e leg) a.val) ≤ 1}

/-- The actual low-Schmidt condition, not an assumed open set. -/
def lowSchmidtLegLocus (e : ι → α ≃ Fin 2 × c) (η : ℝ) : Set (ComplexSphere α) :=
  {a | ∃ leg, smallSchmidtSquare (legMatrix (e leg) a.val) ≤ η}

/-- A fixed union of explicit determinant sublevel sets on the coherent sphere. -/
def sphereNeighborhood (e : ι → α ≃ Fin 2 × c) (η : ℝ) : Set (ComplexSphere α) :=
  ⋃ leg, Subtype.val ⁻¹' legNeighborhood (e leg) η

theorem sphereNeighborhood_isOpen (e : ι → α ≃ Fin 2 × c) (η : ℝ) :
    IsOpen (sphereNeighborhood e η) :=
  isOpen_iUnion (fun leg => (legNeighborhood_isOpen (e leg) η).preimage continuous_subtype_val)

theorem sphereNeighborhood_measurableSet (e : ι → α ≃ Fin 2 × c) (η : ℝ) :
    MeasurableSet (sphereNeighborhood e η) :=
  (sphereNeighborhood_isOpen e η).measurableSet

theorem rankOneLegLocus_subset (e : ι → α ≃ Fin 2 × c) (η : ℝ) (hη : 0 < η) :
    rankOneLegLocus e ⊆ sphereNeighborhood e η := by
  rintro a ⟨leg, hrank⟩
  exact Set.mem_iUnion.mpr ⟨leg, rankOne_mem_legNeighborhood (e leg) η hη a.val hrank⟩

theorem sphereNeighborhood_subset_lowSchmidt (e : ι → α ≃ Fin 2 × c) (η : ℝ) :
    sphereNeighborhood e η ⊆ lowSchmidtLegLocus e η := by
  intro a ha
  obtain ⟨leg, hleg⟩ := Set.mem_iUnion.mp ha
  exact ⟨leg, mem_legNeighborhood_small (e leg) η a.val
    (mem_sphere_zero_iff_norm.mp a.property) hleg⟩

/-- The low-Schmidt locus really contains a neighborhood of every point of
the actual rank-one union. -/
theorem lowSchmidtLegLocus_mem_nhds (e : ι → α ≃ Fin 2 × c)
    (η : ℝ) (hη : 0 < η) (a : ComplexSphere α) (ha : a ∈ rankOneLegLocus e) :
    lowSchmidtLegLocus e η ∈ 𝓝 a :=
  Filter.mem_of_superset
    ((sphereNeighborhood_isOpen e η).mem_nhds (rankOneLegLocus_subset e η hη ha))
    (sphereNeighborhood_subset_lowSchmidt e η)

/-- This explicit threshold is chosen before any width or bulk tensor. -/
def bulkSchmidtThreshold (κ : ℝ) : ℝ := ((Real.exp (κ / 4) - 1) / 2) ^ 2

theorem bulkSchmidtThreshold_pos (κ : ℝ) (hκ : 0 < κ) :
    0 < bulkSchmidtThreshold κ := by
  have h : 1 < Real.exp (κ / 4) := Real.one_lt_exp_iff.mpr (by linarith)
  unfold bulkSchmidtThreshold
  positivity

theorem bulkSchmidtThreshold_factor (κ : ℝ) (hκ : 0 ≤ κ) :
    1 + 2 * Real.sqrt (bulkSchmidtThreshold κ) = Real.exp (κ / 4) := by
  have h : 1 ≤ Real.exp (κ / 4) := Real.one_le_exp_iff.mpr (by linarith)
  rw [bulkSchmidtThreshold, Real.sqrt_sq (by linarith : 0 ≤ (Real.exp (κ / 4) - 1) / 2)]
  ring

theorem bulkSchmidtThreshold_log_lt (κ : ℝ) (hκ : 0 < κ) :
    Real.log (1 + 2 * Real.sqrt (bulkSchmidtThreshold κ)) < κ / 2 := by
  rw [bulkSchmidtThreshold_factor κ hκ.le, Real.log_exp]
  linarith

/-- The topological and threshold step of `analytic:bulk`, with quantifier
order making independence from all future widths and tensors explicit. -/
theorem exists_fixed_rankOne_neighborhood (e : ι → α ≃ Fin 2 × c)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ η : ℝ, 0 < η ∧ Real.log (1 + 2 * Real.sqrt η) < κ / 2 ∧
      ∃ N : Set (ComplexSphere α), IsOpen N ∧
        rankOneLegLocus e ⊆ N ∧ N ⊆ lowSchmidtLegLocus e η := by
  refine ⟨bulkSchmidtThreshold κ, bulkSchmidtThreshold_pos κ hκ,
    bulkSchmidtThreshold_log_lt κ hκ, sphereNeighborhood e (bulkSchmidtThreshold κ),
    sphereNeighborhood_isOpen e _, ?_, sphereNeighborhood_subset_lowSchmidt e _⟩
  exact rankOneLegLocus_subset e _ (bulkSchmidtThreshold_pos κ hκ)

/-! ## All four literal legs for two replicas and both literal unary legs -/

abbrev twoReplicaSphereNeighborhood (η : ℝ) : Set (ComplexSphere (Four (Fin 2))) :=
  sphereNeighborhood (fun leg : ReplicaLeg => fourLegEquiv leg) η

abbrev unarySphereNeighborhood (η : ℝ) : Set (ComplexSphere (Fin 2 × Fin 2)) :=
  sphereNeighborhood (fun leg : UnaryLeg => unaryLegEquiv leg) η

theorem twoReplicaSphereNeighborhood_isOpen (η : ℝ) :
    IsOpen (twoReplicaSphereNeighborhood η) := sphereNeighborhood_isOpen _ η

theorem unarySphereNeighborhood_isOpen (η : ℝ) :
    IsOpen (unarySphereNeighborhood η) := sphereNeighborhood_isOpen _ η

theorem rankOne_mem_twoReplicaSphereNeighborhood (η : ℝ) (hη : 0 < η)
    (a : ComplexSphere (Four (Fin 2)))
    (hrank : ∃ leg : ReplicaLeg, Matrix.rank (legMatrix (fourLegEquiv leg) a.val) ≤ 1) :
    a ∈ twoReplicaSphereNeighborhood η := rankOneLegLocus_subset _ η hη hrank

theorem rankOne_mem_unarySphereNeighborhood (η : ℝ) (hη : 0 < η)
    (a : ComplexSphere (Fin 2 × Fin 2))
    (hrank : ∃ leg : UnaryLeg, Matrix.rank (legMatrix (unaryLegEquiv leg) a.val) ≤ 1) :
    a ∈ unarySphereNeighborhood η := rankOneLegLocus_subset _ η hη hrank

theorem mem_twoReplicaSphereNeighborhood_small (η : ℝ)
    (a : ComplexSphere (Four (Fin 2))) (ha : a ∈ twoReplicaSphereNeighborhood η) :
    ∃ leg : ReplicaLeg, smallSchmidtSquare (legMatrix (fourLegEquiv leg) a.val) ≤ η :=
  sphereNeighborhood_subset_lowSchmidt _ η ha

theorem mem_unarySphereNeighborhood_small (η : ℝ)
    (a : ComplexSphere (Fin 2 × Fin 2)) (ha : a ∈ unarySphereNeighborhood η) :
    ∃ leg : UnaryLeg, smallSchmidtSquare (legMatrix (unaryLegEquiv leg) a.val) ≤ η :=
  sphereNeighborhood_subset_lowSchmidt _ η ha

end
end AdditiveDichotomyRebuild.RankOneSchmidtNeighborhood
