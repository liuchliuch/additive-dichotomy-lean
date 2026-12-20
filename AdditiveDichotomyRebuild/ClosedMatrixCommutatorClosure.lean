import AdditiveDichotomyRebuild.ClosedMatrixIdentityComponentNative
import AdditiveDichotomyRebuild.SignedWordCommutatorStability
import AdditiveDichotomyRebuild.SkewHermitianLieDecomposition

/-! The actual closed commutator subgroup of the identity component,
represented throughout by literal complex matrices. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixCommutatorClosure

open ClosedMatrixIdentityComponent ClosedMatrixFlowLie NativeLocalMatrixLog Set
open scoped Matrix Matrix.Norms.L2Operator Topology
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- The identity component inside the original physical matrix algebra. -/
def identityMatrices (H : Submonoid Mat) : Submonoid Mat where
  carrier := {U | ∃ u : H, u ∈ connectedComponent (1 : H) ∧ (u : Mat) = U}
  one_mem' := ⟨1,mem_connectedComponent,rfl⟩
  mul_mem' := by
    rintro U V ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨u*v,mul_mem_connectedComponent_one hu hv,rfl⟩

@[simp] theorem mem_identityMatrices (H : Submonoid Mat) (U : Mat) :
    U ∈ identityMatrices H ↔ ∃ u : H, u ∈ connectedComponent (1 : H) ∧ (u : Mat) = U := Iff.rfl

theorem identityMatrices_le (H : Submonoid Mat) : identityMatrices H ≤ H := by
  rintro U ⟨u,_,rfl⟩
  exact u.property

theorem identityMatrices_closed (H : Submonoid Mat) (hclosed : IsClosed (H : Set Mat)) :
    IsClosed (identityMatrices H : Set Mat) :=
  hclosed.isClosedMap_subtype_val _ isClosed_connectedComponent

theorem identityMatrices_star (H : Submonoid Mat) (hstar : ∀ U ∈ H, Uᴴ ∈ H) :
    ∀ U ∈ identityMatrices H, Uᴴ ∈ identityMatrices H := by
  rintro U ⟨u,hu,rfl⟩
  let f : H → H := fun v => ⟨(v : Mat)ᴴ,hstar _ v.property⟩
  have hf : Continuous f := (continuous_star.comp continuous_subtype_val).subtype_mk _
  have h1 : f 1 = 1 := by
    apply Subtype.ext
    exact Matrix.conjTranspose_one
  refine ⟨f u,?_,rfl⟩
  simpa only [h1] using hf.mapsTo_connectedComponent (1 : H) hu

theorem exp_mem_identityMatrices (H : Submonoid Mat) (hclosed : IsClosed (H : Set Mat))
    {X : Mat} (hX : X ∈ matrixFlowLieSubalgebra H hclosed) :
    NormedSpace.exp X ∈ identityMatrices H := by
  exact ⟨_, exp_mem_identityComponent H hclosed hX, rfl⟩

/-- Actual multiplicative commutators of actual identity-component matrices. -/
def commutatorGenerators (H : Submonoid Mat) : Set Mat :=
  {W | ∃ U ∈ identityMatrices H, ∃ V ∈ identityMatrices H, U * V * Uᴴ * Vᴴ = W}

/-- Taking the algebraic commutator subgroup first, then its matrix closure. -/
def commutatorClosure (H : Submonoid Mat) : Submonoid Mat :=
  (Submonoid.closure (commutatorGenerators H)).topologicalClosure

theorem commutatorClosure_closed (H : Submonoid Mat) :
    IsClosed (commutatorClosure H : Set Mat) := Submonoid.isClosed_topologicalClosure _

theorem commutator_mem (H : Submonoid Mat) {U V : Mat}
    (hU : U ∈ identityMatrices H) (hV : V ∈ identityMatrices H) :
    U * V * Uᴴ * Vᴴ ∈ commutatorClosure H :=
  (Submonoid.closure (commutatorGenerators H)).le_topologicalClosure
    (Submonoid.subset_closure ⟨U,hU,V,hV,rfl⟩)

theorem commutatorClosure_le_identityMatrices (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hstar : ∀ U ∈ H, Uᴴ ∈ H) :
    commutatorClosure H ≤ identityMatrices H := by
  apply closure_minimal _ (identityMatrices_closed H hclosed)
  apply Submonoid.closure_le.mpr
  rintro W ⟨U,hU,V,hV,rfl⟩
  exact (identityMatrices H).mul_mem ((identityMatrices H).mul_mem
    ((identityMatrices H).mul_mem hU hV) (identityMatrices_star H hstar U hU))
      (identityMatrices_star H hstar V hV)

theorem commutatorClosure_le (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hstar : ∀ U ∈ H, Uᴴ ∈ H) :
    commutatorClosure H ≤ H :=
  (commutatorClosure_le_identityMatrices H hclosed hstar).trans (identityMatrices_le H)

theorem commutatorClosure_unitary (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) : (commutatorClosure H : Set Mat) ⊆ unitary Mat :=
  fun _ hU => hunitary (commutatorClosure_le H hclosed hstar hU)

/-- Adjoint reverses a commutator by swapping its two factors; hence no
extra inverse closure assumption is hidden in the definition of J. -/
theorem commutatorClosure_star (H : Submonoid Mat) :
    ∀ U ∈ commutatorClosure H, Uᴴ ∈ commutatorClosure H := by
  have hsub : (commutatorClosure H : Set Mat) ⊆
      (fun U : Mat => Uᴴ) ⁻¹' (commutatorClosure H : Set Mat) := by
    apply closure_minimal
    · intro U hU
      change Uᴴ ∈ commutatorClosure H
      induction hU using Submonoid.closure_induction with
      | mem U hU =>
          obtain ⟨V,hV,W,hW,rfl⟩ := hU
          simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            mul_assoc] using commutator_mem H hW hV
      | one => simpa only [Matrix.conjTranspose_one] using (commutatorClosure H).one_mem
      | mul U V _ _ hU hV =>
          rw [Matrix.conjTranspose_mul]
          exact (commutatorClosure H).mul_mem hV hU
    · exact (commutatorClosure_closed H).preimage continuous_star
  exact fun _ hU => hsub hU

end
end AdditiveDichotomyRebuild.ClosedMatrixCommutatorClosure
