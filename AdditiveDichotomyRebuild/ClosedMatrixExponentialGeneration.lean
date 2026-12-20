import AdditiveDichotomyRebuild.ClosedMatrixIdentityComponent
import Mathlib.Algebra.Lie.Abelian

namespace AdditiveDichotomyRebuild.ClosedMatrixExponentialGeneration
open ClosedMatrixFlowLie ClosedMatrixSubgroupLog ClosedMatrixIdentityComponent
open scoped Topology Matrix Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
local instance : NormedAlgebra ℚ Mat := .restrictScalars ℚ ℂ _

/-- Local membership in any monoid containing all actual flow exponentials
is constant on a neighborhood in H. Both directions use actual opposite-time
flows, so no closedness or inverse hypothesis on K is needed. -/
theorem exists_local_membership_radius (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) (K : Submonoid Mat)
    (hexp : ∀ X ∈ matrixFlowLieSubalgebra H hclosed, NormedSpace.exp X ∈ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : H, ‖(u : Mat)ᴴ * (v : Mat) - 1‖ < δ →
      ((v : Mat) ∈ K ↔ (u : Mat) ∈ K) := by
  obtain ⟨δ,hδ,hchart⟩ := exists_small_flow_coordinates H hclosed hunitary hstar 1 zero_lt_one
  refine ⟨δ,hδ,?_⟩
  intro u v hnear
  have huv : (u : Mat)ᴴ * (v : Mat) ∈ H := H.mul_mem (hstar _ u.property) v.property
  obtain ⟨X,hX,_,he⟩ := hchart _ huv hnear
  have hpos := hexp X hX
  have hneg := hexp (-X) ((matrixFlowLieSubalgebra H hclosed).neg_mem hX)
  have heq : (v : Mat) = (u : Mat) * NormedSpace.exp X := by
    rw [he, ← mul_assoc]
    have huu : (u : Mat) * (u : Mat)ᴴ = 1 := Unitary.mul_star_self_of_mem (hunitary u.property)
    rw [huu, one_mul]
  have hcancel : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right]
    simp only [add_neg_cancel, NormedSpace.exp_zero]
  constructor
  · intro hv
    have hu : (v : Mat) * NormedSpace.exp (-X) = (u : Mat) := by rw [heq, mul_assoc, hcancel, mul_one]
    rw [← hu]
    exact K.mul_mem hv hneg
  · intro hu
    rw [heq]
    exact K.mul_mem hu hpos

theorem flow_containing_monoid_isClopen (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) (K : Submonoid Mat)
    (hexp : ∀ X ∈ matrixFlowLieSubalgebra H hclosed, NormedSpace.exp X ∈ K) :
    IsClopen {u : H | (u : Mat) ∈ K} := by
  obtain ⟨δ,hδ,hlocal⟩ := exists_local_membership_radius H hclosed hunitary hstar K hexp
  have hopen (u : H) : IsOpen {v : H | ‖(u : Mat)ᴴ * (v : Mat) - 1‖ < δ} :=
    isOpen_lt ((continuous_const.mul continuous_subtype_val).sub continuous_const).norm continuous_const
  have hself (u : H) : u ∈ {v : H | ‖(u : Mat)ᴴ * (v : Mat) - 1‖ < δ} := by
    have huu : (u : Mat)ᴴ * (u : Mat) = 1 := Unitary.star_mul_self_of_mem (hunitary u.property)
    simpa only [Set.mem_ofPred_eq, huu, sub_self, norm_zero] using hδ
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    apply Filter.mem_of_superset ((hopen u).mem_nhds (hself u))
    intro v hv
    exact fun hvK => hu ((hlocal u v hv).mp hvK)
  · apply isOpen_iff_mem_nhds.mpr
    intro u hu
    apply Filter.mem_of_superset ((hopen u).mem_nhds (hself u))
    intro v hv
    exact (hlocal u v hv).mpr hu

/-- A monoid containing every actual exponential of the flow Lie algebra
contains the entire identity component. This is exact generation, not a
closure assumption. -/
theorem identityComponent_subset_of_exp_mem (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) (K : Submonoid Mat)
    (hexp : ∀ X ∈ matrixFlowLieSubalgebra H hclosed, NormedSpace.exp X ∈ K)
    (u : H) (hu : u ∈ connectedComponent (1 : H)) : (u : Mat) ∈ K :=
  (flow_containing_monoid_isClopen H hclosed hunitary hstar K hexp).connectedComponent_subset
    (show (1 : Mat) ∈ K from K.one_mem) hu

def flowExponentials (H : Submonoid Mat) (hclosed : IsClosed (H : Set Mat)) : Set Mat :=
  NormedSpace.exp '' (matrixFlowLieSubalgebra H hclosed : Set Mat)

/-- Algebraic finite-product generation; no topological closure appears. -/
def exponentialClosure (H : Submonoid Mat) (hclosed : IsClosed (H : Set Mat)) : Submonoid Mat :=
  Submonoid.closure (flowExponentials H hclosed)

theorem mem_exponentialClosure_iff (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) (U : Mat) :
    U ∈ exponentialClosure H hclosed ↔
      ∃ u : H, u ∈ connectedComponent (1 : H) ∧ (u : Mat) = U := by
  constructor
  · intro hU
    induction hU using Submonoid.closure_induction with
    | mem X hX =>
      obtain ⟨Y,hY,rfl⟩ := hX
      exact ⟨⟨NormedSpace.exp Y, by
        simpa only [one_smul] using ((mem_matrixFlowLieSubalgebra H hclosed Y).mp hY).2 1⟩,
        exp_mem_identityComponent H hclosed hY, rfl⟩
    | one => exact ⟨1, mem_connectedComponent, rfl⟩
    | mul X Y _ _ hX hY =>
      obtain ⟨x,hx,rfl⟩ := hX
      obtain ⟨y,hy,rfl⟩ := hY
      exact ⟨x*y, mul_mem_connectedComponent_one hx hy, rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact identityComponent_subset_of_exp_mem H hclosed hunitary hstar (exponentialClosure H hclosed)
      (fun X hX => Submonoid.subset_closure ⟨X,hX,rfl⟩) u hu

/-- Actual matrix multiplication centralizer, used to transport infinitesimal
commutation to the whole identity component. -/
def commutingMonoid (Z : Mat) : Submonoid Mat where
  carrier := {U | Commute U Z}
  one_mem' := Commute.one_left Z
  mul_mem' := fun hU hV => hU.mul_left hV

theorem identityComponent_commutes_of_flow_commutes (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) (Z : Mat)
    (hZ : ∀ X ∈ matrixFlowLieSubalgebra H hclosed, Commute X Z)
    (u : H) (hu : u ∈ connectedComponent (1 : H)) : Commute (u : Mat) Z :=
  identityComponent_subset_of_exp_mem H hclosed hunitary hstar (commutingMonoid Z)
    (fun X hX => (hZ X hX).exp_left) u hu

/-- Every actual central Lie element commutes with every actual matrix in
the identity component. -/
theorem identityComponent_commutes_center (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (Z : LieAlgebra.center ℝ (matrixFlowLieSubalgebra H hclosed))
    (u : H) (hu : u ∈ connectedComponent (1 : H)) :
    (u : Mat) * Z.val.val = Z.val.val * (u : Mat) := by
  apply identityComponent_commutes_of_flow_commutes H hclosed hunitary hstar Z.val.val _ u hu
  intro X hX
  have hz := Z.property (⟨X,hX⟩ : matrixFlowLieSubalgebra H hclosed)
  have hm := congrArg (fun Y : matrixFlowLieSubalgebra H hclosed => Y.val) hz
  exact sub_eq_zero.mp hm

end
end AdditiveDichotomyRebuild.ClosedMatrixExponentialGeneration
