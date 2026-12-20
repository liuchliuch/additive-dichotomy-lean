import AdditiveDichotomyRebuild.ClosedMatrixSubgroupLog
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Algebra.Group.Subgroup

/-! The identity component of an actual closed unitary matrix subgroup
is open. All components are open and there are finitely many components.
The local connected neighborhoods are constructed from the proved matrix
logarithm chart and actual real exponential flows. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixIdentityComponent

open ClosedMatrixFlowLie ClosedMatrixSubgroupLog Set
open scoped Matrix Matrix.Norms.L2Operator Topology
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
local instance : NormedAlgebra ℚ Mat := .restrictScalars ℚ ℂ _

/-- The actual real exponential curve lies in the subgroup and connects
the identity to its time-one value. -/
theorem exp_mem_identityComponent (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) {X : Mat}
    (hX : X ∈ matrixFlowLieSubalgebra H hclosed) :
    (⟨NormedSpace.exp X, by
      simpa using ((mem_matrixFlowLieSubalgebra H hclosed X).mp hX).2 1⟩ : H) ∈
      connectedComponent (1 : H) := by
  have hf := ((mem_matrixFlowLieSubalgebra H hclosed X).mp hX).2
  let f : ℝ → H := fun t => ⟨NormedSpace.exp (t • X), hf t⟩
  have hc : Continuous f :=
    (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).subtype_mk _
  have h0 : f 0 = 1 := by ext; simp [f]
  have h1 : f 1 = ⟨NormedSpace.exp X, by simpa using hf 1⟩ := by ext; simp [f]
  exact (isPreconnected_range hc).subset_connectedComponent ⟨0, h0⟩ ⟨1, h1⟩

/-- A single positive local radius supplies connected neighborhoods at
every point, by multiplying the actual exponential curve on the left. -/
theorem exists_component_neighborhood (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat))
    (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : H,
      ‖(u : Mat)ᴴ * (v : Mat) - 1‖ < δ → v ∈ connectedComponent u := by
  obtain ⟨δ,hδ,hchart⟩ := exists_small_flow_coordinates H hclosed hunitary hstar 1 zero_lt_one
  refine ⟨δ,hδ,?_⟩
  intro u v hnear
  have huv : (u : Mat)ᴴ * (v : Mat) ∈ H := H.mul_mem (hstar _ u.property) v.property
  obtain ⟨X,hX,_,he⟩ := hchart _ huv hnear
  have hf := ((mem_matrixFlowLieSubalgebra H hclosed X).mp hX).2
  let f : ℝ → H := fun t => ⟨(u : Mat) * NormedSpace.exp (t • X), H.mul_mem u.property (hf t)⟩
  have hc : Continuous f :=
    (continuous_const.mul (NormedSpace.exp_continuous.comp
      (continuous_id.smul continuous_const))).subtype_mk _
  have h0 : f 0 = u := by ext; simp [f]
  have h1 : f 1 = v := by
    apply Subtype.ext
    simp only [f, one_smul, he]
    have hu : (u : Mat) * (u : Mat)ᴴ = 1 := Unitary.mul_star_self_of_mem (hunitary u.property)
    rw [← mul_assoc, hu, one_mul]
  exact (isPreconnected_range hc).subset_connectedComponent ⟨0,h0⟩ ⟨1,h1⟩

/-- Each actual component is relatively open in the closed matrix group. -/
theorem isOpen_connectedComponent (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat))
    (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) (u : H) :
    IsOpen (connectedComponent u) := by
  obtain ⟨δ,hδ,hneigh⟩ := exists_component_neighborhood H hclosed hunitary hstar
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  have hopen : IsOpen {w : H | ‖(v : Mat)ᴴ * (w : Mat) - 1‖ < δ} :=
    isOpen_lt ((continuous_const.mul continuous_subtype_val).sub continuous_const).norm continuous_const
  have hvn : v ∈ {w : H | ‖(v : Mat)ᴴ * (w : Mat) - 1‖ < δ} := by
    have hvv : (v : Mat)ᴴ * (v : Mat) = 1 := Unitary.star_mul_self_of_mem (hunitary v.property)
    simpa only [mem_ofPred_eq, hvv, sub_self,
      norm_zero] using hδ
  apply Filter.mem_of_superset (hopen.mem_nhds hvn)
  intro w hw
  rw [connectedComponent_eq hv]
  exact hneigh v w hw

theorem isOpen_identityComponent (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat))
    (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) :
    IsOpen (connectedComponent (1 : H)) :=
  isOpen_connectedComponent H hclosed hunitary hstar 1

theorem isCompact_matrixGroup (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat))
    (hunitary : (H : Set Mat) ⊆ unitary Mat) : IsCompact (H : Set Mat) := by
  apply (isCompact_closedBall (0 : Mat) ‖(1 : Mat)‖).of_isClosed_subset hclosed
  intro U hU
  have hn : ‖U‖ = ‖(1 : Mat)‖ := by
    simpa only [mul_one] using CStarRing.norm_mem_unitary_mul (1 : Mat) (hunitary hU)
  simpa only [Metric.mem_closedBall, dist_zero_right, hn] using le_refl ‖(1 : Mat)‖

/-- Compactness plus the proved openness gives finitely many components;
neither a component bound nor a local-connectivity premise is supplied. -/
theorem finite_connectedComponents (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat))
    (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) : Finite (ConnectedComponents H) := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp (isCompact_matrixGroup H hclosed hunitary)
  let : DiscreteTopology (ConnectedComponents H) :=
    ConnectedComponents.discreteTopology_iff.mpr (isOpen_connectedComponent H hclosed hunitary hstar)
  exact finite_of_compact_of_discrete

/-- Intersecting any dense family with the identity component remains dense
in that component. Openness is proved above from the actual matrix chart. -/
theorem closure_dense_inter_identityComponent (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat))
    (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) (D : Set H) (hD : Dense D) :
    closure (D ∩ connectedComponent (1 : H)) = connectedComponent (1 : H) := by
  apply subset_antisymm
  · exact closure_minimal inter_subset_right isClosed_connectedComponent
  · intro u hu
    apply mem_closure_iff.mpr
    intro V hV huV
    obtain ⟨v,hv⟩ := hD.inter_open_nonempty (V ∩ connectedComponent (1 : H))
      (hV.inter (isOpen_identityComponent H hclosed hunitary hstar)) ⟨u,huV,hu⟩
    exact ⟨v,hv.1.1,hv.2,hv.1.2⟩

end
end AdditiveDichotomyRebuild.ClosedMatrixIdentityComponent
