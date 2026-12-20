import AdditiveDichotomyRebuild.NativeIsotypicUnitaryEvaluationCoordinates
import AdditiveDichotomyRebuild.NativeIrreducibleCoordinateTransport

namespace AdditiveDichotomyRebuild.NativeIsotypicUnitaryEvaluation
noncomputable section
open Representation Matrix NormalizedMultiplicityEvaluation
open NativeIrreducibleCoordinateTransport
open scoped BigOperators ComplexConjugate TensorProduct Kronecker MonoidAlgebra
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {P n V : Type*} [Group P] [Fintype n] [DecidableEq n]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (σ : P →* Matrix.unitaryGroup n ℂ) (τ : Representation ℂ P V)
  (hu : ∀ g x y, inner ℂ (τ g x) (τ g y) = inner ℂ x y)

def simpleUnitaryMatrices : P →* Matrix.unitaryGroup (Fin (Module.finrank ℂ V)) ℂ :=
  coordinateRepresentation τ hu (stdOrthonormalBasis ℂ V)

def simpleUnitaryEquiv : Representation.Equiv
    (MultiplicityBellForms.representation (simpleUnitaryMatrices τ hu)) τ :=
  coordinateEquiv τ hu (stdOrthonormalBasis ℂ V)

/-- An arbitrary actual irreducible Hilbert carrier is put into unitary
coordinates internally, before normalizing its genuine Hom multiplicity. -/
theorem exists_unitary_tensor_evaluation_of_unitary_type [IsIrreducible τ]
    [IsSemisimpleModule ℂ[P] (MultiplicityBellForms.representation σ).asModule]
    (hc : ∀ S : Subrepresentation (MultiplicityBellForms.representation σ),
      IsIrreducible S.toRepresentation → Nonempty (Representation.Equiv τ S.toRepresentation)) :
    ∃ W : Matrix n (Fin (Module.finrank ℂ V) ×
        MultiplicityIndex σ (simpleUnitaryMatrices τ hu)) ℂ,
      W.conjTranspose * W = 1 ∧ W * W.conjTranspose = 1 ∧
      (∀ i p, W i p = homMatrix
        (normalizedIntertwiner σ (simpleUnitaryMatrices τ hu) p.2) i p.1) ∧
      ∀ a : P, (σ a).val = W * ((simpleUnitaryMatrices τ hu a).val ⊗ₖ
        (1 : Matrix (MultiplicityIndex σ (simpleUnitaryMatrices τ hu))
          (MultiplicityIndex σ (simpleUnitaryMatrices τ hu)) ℂ)) * W.conjTranspose := by
  have : Nontrivial τ.asModule := IsSimpleModule.nontrivial ℂ[P] τ.asModule
  have : Nontrivial V := τ.asModuleEquiv.symm.toEquiv.nontrivial
  let : Nonempty (Fin (Module.finrank ℂ V)) := ⟨⟨0, Module.finrank_pos⟩⟩
  let : IsIrreducible (MultiplicityBellForms.representation (simpleUnitaryMatrices τ hu)) :=
    coordinateRepresentation_irreducible τ hu (stdOrthonormalBasis ℂ V)
  apply exists_unitary_tensor_evaluation σ (simpleUnitaryMatrices τ hu)
  intro S hS
  obtain ⟨e⟩ := hc S hS
  exact ⟨(simpleUnitaryEquiv τ hu).trans e⟩

end
end AdditiveDichotomyRebuild.NativeIsotypicUnitaryEvaluation
