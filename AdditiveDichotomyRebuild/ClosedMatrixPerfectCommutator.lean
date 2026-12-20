import AdditiveDichotomyRebuild.ClosedMatrixDerivedTrace
import AdditiveDichotomyRebuild.DerivedMatrixTraceless

/-! The actual compact commutator closure has perfect flow Lie algebra,
canonically identified with the actual original derived ideal. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixPerfectCommutator

open ClosedMatrixFlowLie ClosedMatrixCommutatorClosure ClosedMatrixDerivedTrace
  PositiveInvariantLieDecomposition
open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- The canonical map changes no matrix coordinates. -/
def derivedToCommutatorFlow (H : Submonoid Mat) (hclosed : IsClosed (H : Set Mat)) :
    derived (matrixFlowLieSubalgebra H hclosed) →ₗ⁅ℝ⁆
      matrixFlowLieSubalgebra (commutatorClosure H) (commutatorClosure_closed H) where
  toFun X := ⟨X.val.val, derived_mem_flowLie_commutatorClosure H hclosed X.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := by intros; rfl

theorem derivedToCommutatorFlow_injective (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) :
    Function.Injective (derivedToCommutatorFlow H hclosed) := by
  intro X Y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun Z : matrixFlowLieSubalgebra (commutatorClosure H)
    (commutatorClosure_closed H) => (Z : Mat)) h

theorem derivedToCommutatorFlow_surjective (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, U.conjTranspose ∈ H) :
    Function.Surjective (derivedToCommutatorFlow H hclosed) := by
  intro X
  have hm : X.val ∈ derivedMatrices (matrixFlowLieSubalgebra H hclosed) := by
    rw [← flowLie_commutatorClosure_eq_derivedMatrices H hclosed hunitary hstar]
    exact X.property
  obtain ⟨Y,hY,he⟩ := hm
  refine ⟨⟨Y,hY⟩,?_⟩
  apply Subtype.ext
  exact he

def derivedCommutatorLieEquiv (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, U.conjTranspose ∈ H) :
    derived (matrixFlowLieSubalgebra H hclosed) ≃ₗ⁅ℝ⁆
      matrixFlowLieSubalgebra (commutatorClosure H) (commutatorClosure_closed H) :=
  LieEquiv.ofBijective (derivedToCommutatorFlow H hclosed)
    ⟨derivedToCommutatorFlow_injective H hclosed,
      derivedToCommutatorFlow_surjective H hclosed hunitary hstar⟩

/-- Perfectness belongs to the actual closed matrix subgroup, rather than
being supplied as an additional compact-group classification premise. -/
theorem commutator_flow_perfect (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, U.conjTranspose ∈ H) :
    derived (matrixFlowLieSubalgebra (commutatorClosure H) (commutatorClosure_closed H)) = ⊤ := by
  let L := matrixFlowLieSubalgebra H hclosed
  let f := derivedToCommutatorFlow H hclosed
  have hsurj := derivedToCommutatorFlow_surjective H hclosed hunitary hstar
  have hskew : ∀ X ∈ L, X.conjTranspose = -X := by
    intro X hX
    exact ((mem_matrixFlowLieSubalgebra H hclosed X).mp hX).1
  have hp : LieAlgebra.derivedSeries ℝ (derived L) 1 = ⊤ :=
    SkewHermitianLieDecomposition.derived_perfect L hskew
  have he := LieIdeal.derivedSeries_map_eq (f := f) 1 hsurj
  rw [hp] at he
  change (⊤ : LieIdeal ℝ (derived L)).map f = derived _ at he
  rw [← f.idealRange_eq_map] at he
  exact he.symm.trans (f.idealRange_eq_top_of_surjective hsurj)

theorem commutator_flow_ne_bot (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat))
    (hne : derived (matrixFlowLieSubalgebra H hclosed) ≠ ⊥) :
    matrixFlowLieSubalgebra (commutatorClosure H) (commutatorClosure_closed H) ≠ ⊥ := by
  obtain ⟨X,hX⟩ := DerivedMatrixTraceless.exists_nonzero_derived _ hne
  have hm : X.val.val ∈ matrixFlowLieSubalgebra (commutatorClosure H)
      (commutatorClosure_closed H) := derived_mem_flowLie_commutatorClosure H hclosed X.property
  intro hz
  rw [hz, LieSubalgebra.mem_bot] at hm
  exact hX hm

end
end AdditiveDichotomyRebuild.ClosedMatrixPerfectCommutator
