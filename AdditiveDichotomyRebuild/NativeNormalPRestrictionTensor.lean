import AdditiveDichotomyRebuild.FiniteMultiplicityEvaluation
import AdditiveDichotomyRebuild.NativeFiniteIrreducibleTypes

/-! A single actual simple type gives a tensor evaluation equivalence.
The multiplicity carrier is the literal intertwining-map space, and the
equivalence is evaluation v tensor f -> f v. -/
namespace AdditiveDichotomyRebuild.NativeNormalPRestrictionTensor
open Representation FiniteMultiplicityEvaluation
open scoped TensorProduct MonoidAlgebra
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {P V H : Type*} [Group P]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]

/-- Specializing the proved complete-family evaluation theorem to one
simple type makes the actual tensor evaluation map bijective. -/
theorem tensorEvaluation_bijective
    (τ : Representation ℂ P V) [IsIrreducible τ]
    (σ : Representation ℂ P H) [IsSemisimpleModule ℂ[P] σ.asModule]
    (hc : ∀ S : Subrepresentation σ, IsIrreducible S.toRepresentation →
      Nonempty (Representation.Equiv τ S.toRepresentation)) :
    Function.Bijective (tensorEvaluation σ τ) := by
  classical
  let e := evaluationEquiv (fun _ : Unit => τ) σ
    (fun _ _ _ => Subsingleton.elim _ _)
    (fun S hS => ⟨(),hc S hS⟩)
  let l := DirectSum.lid ℂ (V ⊗[ℂ] IntertwiningMap τ σ) Unit
  have he : e.toLinearMap.comp l.symm.toLinearMap = tensorEvaluation σ τ := by
    apply TensorProduct.ext
    ext v f
    change e (l.symm (v ⊗ₜ[ℂ] f)) = f v
    rw [DirectSum.lid_symm_apply]
    exact evaluationEquiv_lof_tmul (fun _ : Unit => τ) σ _ _ () v f
  rw [← he]
  exact e.bijective.comp l.symm.bijective

/-- The canonical one-type decomposition as actual P representations. -/
def tensorEvaluationEquiv
    (τ : Representation ℂ P V) [IsIrreducible τ]
    (σ : Representation ℂ P H) [IsSemisimpleModule ℂ[P] σ.asModule]
    (hc : ∀ S : Subrepresentation σ, IsIrreducible S.toRepresentation →
      Nonempty (Representation.Equiv τ S.toRepresentation)) :
    Representation.Equiv
      (τ.tprod (Representation.trivial ℂ P (IntertwiningMap τ σ))) σ where
  toLinearEquiv := LinearEquiv.ofBijective (tensorEvaluation σ τ)
    (tensorEvaluation_bijective τ σ hc)
  isIntertwining' g := by
    apply TensorProduct.ext
    ext v f
    change f (τ g v) = σ g (f v)
    exact congrArg (fun A : V →ₗ[ℂ] H => A v) (f.isIntertwining' g)

@[simp] theorem tensorEvaluationEquiv_tmul
    (τ : Representation ℂ P V) [IsIrreducible τ]
    (σ : Representation ℂ P H) [IsSemisimpleModule ℂ[P] σ.asModule]
    (hc : ∀ S : Subrepresentation σ, IsIrreducible S.toRepresentation →
      Nonempty (Representation.Equiv τ S.toRepresentation)) (v : V)
    (f : IntertwiningMap τ σ) :
    tensorEvaluationEquiv τ σ hc (v ⊗ₜ[ℂ] f) = f v := rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ H] in
/-- A faithful original action makes the unique simple tensor factor
faithful; this is derived from the actual evaluation equivalence. -/
theorem faithful_type_of_tensor_equiv
    (τ : Representation ℂ P V) (σ : Representation ℂ P H)
    (hf : Function.Injective σ)
    (e : Representation.Equiv
      (τ.tprod (Representation.trivial ℂ P (IntertwiningMap τ σ))) σ) :
    Function.Injective τ := by
  apply (injective_iff_map_eq_one τ).mpr
  intro g hg
  apply hf
  rw [map_one]
  have hs : (τ.tprod (Representation.trivial ℂ P (IntertwiningMap τ σ))) g = 1 := by
    apply TensorProduct.ext
    ext v f
    change τ g v ⊗ₜ[ℂ] f = v ⊗ₜ[ℂ] f
    rw [hg]
    rfl
  apply LinearMap.ext
  intro x
  have he := congrArg (fun A => A (e.symm x)) (e.isIntertwining' g)
  rw [hs] at he
  change e (e.symm x) = σ g (e (e.symm x)) at he
  simpa only [Representation.Equiv.apply_symm_apply, Module.End.one_apply] using he.symm

/-- The tensor-factor dimensions multiply to the original dimension. -/
theorem tensorEvaluation_finrank
    (τ : Representation ℂ P V) [IsIrreducible τ]
    (σ : Representation ℂ P H) [IsSemisimpleModule ℂ[P] σ.asModule]
    (hc : ∀ S : Subrepresentation σ, IsIrreducible S.toRepresentation →
      Nonempty (Representation.Equiv τ S.toRepresentation)) :
    Module.finrank ℂ V * Module.finrank ℂ (IntertwiningMap τ σ) = Module.finrank ℂ H := by
  simpa only [Module.finrank_tensorProduct] using
    (tensorEvaluationEquiv τ σ hc).toLinearEquiv.finrank_eq

end
end AdditiveDichotomyRebuild.NativeNormalPRestrictionTensor
