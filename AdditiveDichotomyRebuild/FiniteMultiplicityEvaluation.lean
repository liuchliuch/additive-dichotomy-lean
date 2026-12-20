import AdditiveDichotomyRebuild.NativeBulkMultiplicityRigidity
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.Isotypic

/-!
# Evaluation decomposition for complete finite families of simple types

The tensor evaluation map is proved bijective from semisimplicity and Schur's
lemma. Completeness and pairwise inequivalence describe a family of simple
representatives; the actual native finite-lift instance supplies that family.
-/
namespace AdditiveDichotomyRebuild.FiniteMultiplicityEvaluation

open Representation CompleteMultiplicityTypes UnaryBootstrapSpectralGap
open scoped MonoidAlgebra TensorProduct BigOperators DirectSum Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {L : Type*} [Group L]

/-- Componentwise action on a finite product of actual representations. -/
def piRepresentation {J : Type*} {W : J → Type*}
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    (σ : ∀ j, Representation ℂ L (W j)) : Representation ℂ L (∀ j, W j) where
  toFun g := LinearMap.pi (fun j => (σ j g).comp (LinearMap.proj j))
  map_one' := by ext x j; simp
  map_mul' g h := by ext x j; simp [Module.End.mul_apply]

/-- Hom into the actual componentwise product is the product of actual Hom spaces. -/
def homPiEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    {J : Type*} {W : J → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    (τ : Representation ℂ L V) (σ : ∀ j, Representation ℂ L (W j)) :
    IntertwiningMap τ (piRepresentation σ) ≃ₗ[ℂ] ∀ j, IntertwiningMap τ (σ j) where
  toFun f j :=
    { toLinearMap := (LinearMap.proj j).comp f.toLinearMap
      isIntertwining' g := by
        ext v
        exact congrArg (fun A : V →ₗ[ℂ] (∀ j, W j) => A v j) (f.isIntertwining' g) }
  invFun f :=
    { toLinearMap := LinearMap.pi (fun j => (f j).toLinearMap)
      isIntertwining' g := by
        ext v j
        exact congrArg (fun A : V →ₗ[ℂ] W j => A v) ((f j).isIntertwining' g) }
  left_inv f := by ext v j; rfl
  right_inv f := by funext j; ext v; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A semisimple representation admits a finite product decomposition into
actual irreducible invariant subspaces. This is derived from the module
semisimplicity theorem and is not an input to tensor evaluation. -/
theorem exists_simple_pi_equiv {H : Type*} [AddCommGroup H] [Module ℂ H]
    [FiniteDimensional ℂ H] (σ : Representation ℂ L H)
    [IsSemisimpleModule ℂ[L] σ.asModule] :
    ∃ (d : ℕ) (S : Fin d → Subrepresentation σ),
      (∀ j, IsIrreducible (S j).toRepresentation) ∧
      Nonempty (Representation.Equiv σ (piRepresentation (fun j => (S j).toRepresentation))) := by
  have : Module.Finite ℂ[L] σ.asModule := Module.Finite.of_restrictScalars_finite ℂ _ _
  obtain ⟨d, T, e₀, hs⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp ℂ[L] σ.asModule
  let e := e₀.trans (DFinsupp.linearEquivFunOnFintype (R := ℂ[L]))
  let S : Fin d → Subrepresentation σ := fun j => Subrepresentation.ofSubmodule' (T j)
  have hsimple (j) : IsIrreducible (S j).toRepresentation := by
    have := hs j
    exact irreducible_of_simple_submodule σ (T j)
  let E : H ≃ₗ[ℂ] ∀ j, (S j).toSubmodule :=
    { toFun x j := ⟨(e (σ.asModuleEquiv.symm x) j).val, (e (σ.asModuleEquiv.symm x) j).property⟩
      invFun x := σ.asModuleEquiv (e.symm (fun j => ⟨(x j).val, (x j).property⟩))
      left_inv x := by
        change σ.asModuleEquiv (e.symm (e (σ.asModuleEquiv.symm x))) = x
        rw [e.symm_apply_apply, σ.asModuleEquiv.apply_symm_apply]
      right_inv x := by
        ext j
        change ((e (e.symm (fun j => ⟨(x j).val, (x j).property⟩))) j).val = (x j).val
        rw [e.apply_symm_apply]
      map_add' x y := by ext j; change (e (_ + _) j).val = _; rw [map_add]; rfl
      map_smul' c x := by
        ext j
        change (e (c • σ.asModuleEquiv.symm x) j).val = _
        exact congrArg (fun z : ∀ j, T j => (z j).val)
          ((e.restrictScalars ℂ).map_smul c (σ.asModuleEquiv.symm x)) }
  refine ⟨d, S, hsimple, ⟨{ toLinearEquiv := E, isIntertwining' := ?_ }⟩⟩
  intro g
  ext x j
  have he := congrArg (fun z : ∀ j, T j => (z j).val)
    (e.map_smul (MonoidAlgebra.single g (1 : ℂ)) (σ.asModuleEquiv.symm x))
  change (e (σ.asModuleEquiv.symm (σ g x)) j).val = σ g (e (σ.asModuleEquiv.symm x) j).val
  simp only [Pi.smul_apply, Submodule.coe_smul, single_smul, one_smul] at he
  convert he using 1 <;> rfl


section Family
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
  (τ : ∀ i, Representation ℂ L (V i)) [∀ i, IsIrreducible (τ i)]
  {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
  (σ : Representation ℂ L H)

/-- Tensor evaluation in one type, using the actual intertwining-map space. -/
def tensorEvaluation {W : Type*} [AddCommGroup W] [Module ℂ W]
    (υ : Representation ℂ L W) : W ⊗[ℂ] IntertwiningMap υ σ →ₗ[ℂ] H :=
  TensorProduct.lift
    { toFun v :=
        { toFun f := f v
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      map_add' v w := by ext f; exact map_add f v w
      map_smul' c v := by ext f; exact map_smul f c v }

@[simp] theorem tensorEvaluation_tmul {W : Type*} [AddCommGroup W] [Module ℂ W]
    (υ : Representation ℂ L W) (v : W) (f : IntertwiningMap υ σ) :
    tensorEvaluation σ υ (v ⊗ₜ[ℂ] f) = f v := rfl

abbrev EvaluationSource := ⨁ i, V i ⊗[ℂ] IntertwiningMap (τ i) σ

/-- Sum of the literal evaluation maps over the finite type family. -/
def evaluation : EvaluationSource τ σ →ₗ[ℂ] H :=
  DirectSum.toModule ℂ ι H (fun i => tensorEvaluation σ (τ i))

@[simp] theorem evaluation_lof_tmul (i : ι) (v : V i) (f : IntertwiningMap (τ i) σ) :
    evaluation τ σ (DirectSum.lof ℂ ι _ i (v ⊗ₜ[ℂ] f)) = f v := by
  simp [evaluation]

/-- Schur gives one-dimensional Hom for equivalent simple types and zero
for inequivalent ones. -/
theorem simple_hom_finrank {W Z : Type*}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
    (α : Representation ℂ L W) (β : Representation ℂ L Z)
    [IsIrreducible α] [IsIrreducible β] :
    Module.finrank ℂ (IntertwiningMap α β) =
      if Nonempty (Representation.Equiv α β) then 1 else 0 := by
  classical
  split_ifs with he
  · obtain ⟨e⟩ := he
    rw [← (intertwiningCongrRight α e).finrank_eq]
    exact IsIrreducible.finrank_intertwiningMap_self α
  · have : IsEmpty (Representation.Equiv α β) := ⟨fun e => he ⟨e⟩⟩
    exact Module.finrank_zero_of_subsingleton

/-- The full type family has exactly the target's vector-space dimension.
Both multiplicities and simple constituent counts are proved, not supplied. -/
theorem evaluation_source_finrank
    [IsSemisimpleModule ℂ[L] σ.asModule]
    (hp : ∀ i j, Nonempty (Representation.Equiv (τ i) (τ j)) → i = j)
    (hc : ∀ S : Subrepresentation σ, IsIrreducible S.toRepresentation →
      ∃ i, Nonempty (Representation.Equiv (τ i) S.toRepresentation)) :
    Module.finrank ℂ (EvaluationSource τ σ) = Module.finrank ℂ H := by
  classical
  obtain ⟨d, S, hs, ⟨e⟩⟩ := exists_simple_pi_equiv σ
  have hm (i : ι) : Module.finrank ℂ (IntertwiningMap (τ i) σ) =
      ∑ j, Module.finrank ℂ (IntertwiningMap (τ i) (S j).toRepresentation) := by
    rw [(intertwiningCongrRight (τ i) e).finrank_eq,
      (homPiEquiv (τ i) (fun j => (S j).toRepresentation)).finrank_eq,
      Module.finrank_pi_fintype]
  have hj (j : Fin d) :
      ∑ i, Module.finrank ℂ (V i) *
        Module.finrank ℂ (IntertwiningMap (τ i) (S j).toRepresentation) =
      Module.finrank ℂ (S j).toSubmodule := by
    have := hs j
    obtain ⟨k, ⟨ek⟩⟩ := hc (S j) (hs j)
    rw [Finset.sum_eq_single k]
    · rw [simple_hom_finrank, ite_eq_left ⟨ek⟩, mul_one]
      exact ek.toLinearEquiv.finrank_eq
    · intro i _ hik
      have hi : ¬ Nonempty (Representation.Equiv (τ i) (S j).toRepresentation) := by
        rintro ⟨ei⟩
        exact hik (hp i k ⟨ei.trans ek.symm⟩)
      rw [simple_hom_finrank, ite_eq_right hi, mul_zero]
    · simp
  calc
    Module.finrank ℂ (EvaluationSource τ σ) =
        ∑ i, Module.finrank ℂ (V i) * Module.finrank ℂ (IntertwiningMap (τ i) σ) := by
      rw [(DirectSum.linearEquivFunOnFintype ℂ ι _).finrank_eq, Module.finrank_pi_fintype]
      simp only [Module.finrank_tensorProduct]
    _ = ∑ j, Module.finrank ℂ (S j).toSubmodule := by
      simp_rw [hm, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => hj j)
    _ = Module.finrank ℂ H := by
      rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]

/-- Completeness supplies all simple subspaces, so actual evaluation is
surjective by the semisimple sum-of-simple-submodules theorem. -/
theorem evaluation_surjective [IsSemisimpleModule ℂ[L] σ.asModule]
    (hc : ∀ S : Subrepresentation σ, IsIrreducible S.toRepresentation →
      ∃ i, Nonempty (Representation.Equiv (τ i) S.toRepresentation)) :
    Function.Surjective (evaluation τ σ) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  have hspan : sSup (Submodule.restrictScalars ℂ ''
      {T : Submodule ℂ[L] σ.asModule | IsSimpleModule ℂ[L] T}) = ⊤ := by
    rw [← Submodule.restrictScalars_sSup, IsSemisimpleModule.sSup_simples_eq_top,
      Submodule.restrictScalars_top]
  change (⊤ : Submodule ℂ σ.asModule) ≤ _
  rw [← hspan]
  apply sSup_le
  rintro _ ⟨T, hT, rfl⟩ x hx
  have : IsSimpleModule ℂ[L] T := hT
  let S := Subrepresentation.ofSubmodule' T
  obtain ⟨i, ⟨e⟩⟩ := hc S (irreducible_of_simple_submodule σ T)
  let f : IntertwiningMap (τ i) σ := (inclusion σ S).comp e.toIntertwiningMap
  refine ⟨DirectSum.lof ℂ ι _ i (e.symm ⟨x, hx⟩ ⊗ₜ[ℂ] f), ?_⟩
  rw [evaluation_lof_tmul]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

/-- The canonical evaluation map is a linear equivalence. -/
def evaluationEquiv [IsSemisimpleModule ℂ[L] σ.asModule]
    (hp : ∀ i j, Nonempty (Representation.Equiv (τ i) (τ j)) → i = j)
    (hc : ∀ S : Subrepresentation σ, IsIrreducible S.toRepresentation →
      ∃ i, Nonempty (Representation.Equiv (τ i) S.toRepresentation)) :
    EvaluationSource τ σ ≃ₗ[ℂ] H :=
  LinearEquiv.ofBijective (evaluation τ σ)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (evaluation_source_finrank τ σ hp hc)).mpr (evaluation_surjective τ σ hc),
      evaluation_surjective τ σ hc⟩


/-- The lift acts on each type carrier and trivially on its multiplicity
factor. This is the literal direct-sum tensor action. -/
def liftSource : Representation ℂ L (EvaluationSource τ σ) :=
  Representation.directSum (fun i =>
    (τ i).tprod (Representation.trivial ℂ L (IntertwiningMap (τ i) σ)))

theorem evaluation_lift_intertwines (g : L) :
    (evaluation τ σ).comp (liftSource τ σ g) = (σ g).comp (evaluation τ σ) := by
  apply DirectSum.linearMap_ext
  intro i
  apply TensorProduct.ext
  ext v f
  change evaluation τ σ (liftSource τ σ g (DirectSum.lof ℂ ι _ i (v ⊗ₜ[ℂ] f))) =
    σ g (evaluation τ σ (DirectSum.lof ℂ ι _ i (v ⊗ₜ[ℂ] f)))
  simp only [liftSource, Representation.directSum_apply, DirectSum.lmap_lof,
    Representation.tprod_apply, TensorProduct.map_tmul, Representation.trivial_apply,
    evaluation_lof_tmul]
  exact congrArg (fun F : V i →ₗ[ℂ] H => F v) (f.isIntertwining' g)

/-- Evaluation is an equivalence of actual L representations. -/
def evaluationLiftEquiv [IsSemisimpleModule ℂ[L] σ.asModule]
    (hp : ∀ i j, Nonempty (Representation.Equiv (τ i) (τ j)) → i = j)
    (hc : ∀ S : Subrepresentation σ, IsIrreducible S.toRepresentation →
      ∃ i, Nonempty (Representation.Equiv (τ i) S.toRepresentation)) :
    Representation.Equiv (liftSource τ σ) σ where
  toLinearEquiv := evaluationEquiv τ σ hp hc
  isIntertwining' := evaluation_lift_intertwines τ σ

variable {Γ : Type*} [Group Γ]
  (ρ : Representation ℂ Γ H) (hcomm : MutualCommutantMultiplicity.ActionsCommute ρ σ)

/-- The commuting Γ action is trivial on the simple L-type and is the
actual postcomposition action on the Hom multiplicity factor. -/
def gammaSource : Representation ℂ Γ (EvaluationSource τ σ) :=
  Representation.directSum (fun i =>
    (Representation.trivial ℂ Γ (V i)).tprod
      (MutualCommutantMultiplicity.multiplicityRepresentation ρ σ hcomm (τ i)))

theorem evaluation_gamma_intertwines (g : Γ) :
    (evaluation τ σ).comp (gammaSource τ σ ρ hcomm g) =
      (ρ g).comp (evaluation τ σ) := by
  apply DirectSum.linearMap_ext
  intro i
  apply TensorProduct.ext
  ext v f
  change evaluation τ σ (gammaSource τ σ ρ hcomm g
      (DirectSum.lof ℂ ι _ i (v ⊗ₜ[ℂ] f))) =
    ρ g (evaluation τ σ (DirectSum.lof ℂ ι _ i (v ⊗ₜ[ℂ] f)))
  simp only [gammaSource, Representation.directSum_apply, DirectSum.lmap_lof,
    Representation.tprod_apply, TensorProduct.map_tmul, Representation.trivial_apply,
    evaluation_lof_tmul, MutualCommutantMultiplicity.multiplicityRepresentation_apply]

/-- The very same evaluation equivalence simultaneously intertwines the
actual commuting Γ action, with no tensor-factorization input. -/
def evaluationGammaEquiv [IsSemisimpleModule ℂ[L] σ.asModule]
    (hp : ∀ i j, Nonempty (Representation.Equiv (τ i) (τ j)) → i = j)
    (hc : ∀ S : Subrepresentation σ, IsIrreducible S.toRepresentation →
      ∃ i, Nonempty (Representation.Equiv (τ i) S.toRepresentation)) :
    Representation.Equiv (gammaSource τ σ ρ hcomm) ρ where
  toLinearEquiv := evaluationEquiv τ σ hp hc
  isIntertwining' := evaluation_gamma_intertwines τ σ ρ hcomm

@[simp] theorem evaluationEquiv_lof_tmul [IsSemisimpleModule ℂ[L] σ.asModule]
    (hp : ∀ i j, Nonempty (Representation.Equiv (τ i) (τ j)) → i = j)
    (hc : ∀ S : Subrepresentation σ, IsIrreducible S.toRepresentation →
      ∃ i, Nonempty (Representation.Equiv (τ i) S.toRepresentation))
    (i : ι) (v : V i) (f : IntertwiningMap (τ i) σ) :
    evaluationEquiv τ σ hp hc (DirectSum.lof ℂ ι _ i (v ⊗ₜ[ℂ] f)) = f v :=
  evaluation_lof_tmul τ σ i v f


end Family

end
end AdditiveDichotomyRebuild.FiniteMultiplicityEvaluation
