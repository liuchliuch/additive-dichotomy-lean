import AdditiveDichotomyRebuild.MutualCommutantMultiplicity

/-!
# Completeness of multiplicity types

Let ρ and σ be commuting semisimple actions of G and L with
`commutant σ = actionSpan ρ`. Every simple G-subrepresentation is
isomorphic to the multiplicity representation of a simple L-type.
Neither group needs to be finite.

The proof projects onto the given G-subrepresentation, finds a simple
L-type on which the projection is nonzero, and uses equivariant evaluation.
-/

open scoped MonoidAlgebra

namespace AdditiveDichotomyRebuild.CompleteMultiplicityTypes

noncomputable section

open Representation MutualCommutantMultiplicity FiniteMomentCommutant

variable {G L H V W : Type*} [Group G] [Group L]
  [AddCommGroup H] [Module ℂ H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The literal inclusion of an invariant subspace. -/
def inclusion (ρ : Representation ℂ G H) (S : Subrepresentation ρ) :
    IntertwiningMap S.toRepresentation ρ where
  toLinearMap := S.toSubmodule.subtype
  isIntertwining' g := by ext; rfl

/-- The two standard encodings of an invariant subspace have identical
underlying modules, with the group-algebra action checked on generators. -/
def subrepresentationModuleEquiv (ρ : Representation ℂ G H)
    (S : Subrepresentation ρ) : S.toRepresentation.asModule ≃ₗ[ℂ[G]] S.asSubmodule where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    apply Subtype.ext
    exact (IntertwiningMap.equivLinearMapAsModule S.toRepresentation ρ
      (inclusion ρ S)).map_smul a x


/-- Simplicity of the actual group-algebra submodule is irreducibility of
its restricted representation. -/
theorem irreducible_of_simple_submodule (ρ : Representation ℂ G H)
    (S : Submodule ℂ[G] ρ.asModule) [IsSimpleModule ℂ[G] S] :
    IsIrreducible (Subrepresentation.ofSubmodule' S).toRepresentation := by
  apply (irreducible_iff_isSimpleModule_asModule _).mpr
  have : IsSimpleModule ℂ[G] (Subrepresentation.ofSubmodule' S).asSubmodule := by
    change IsSimpleModule ℂ[G] S
    infer_instance
  exact IsSimpleModule.congr (subrepresentationModuleEquiv ρ
    (Subrepresentation.ofSubmodule' S))

/-- A nonzero complex-linear map is nonzero on some actual simple L-submodule.
This is proved from the sum of all simple submodules, not a completeness input. -/
theorem exists_simple_nonzero (σ : Representation ℂ L H)
    [IsSemisimpleModule ℂ[L] σ.asModule] (p : H →ₗ[ℂ] W) (hp : p ≠ 0) :
    ∃ T : Submodule ℂ[L] σ.asModule, IsSimpleModule ℂ[L] T ∧
      ∃ v : (Subrepresentation.ofSubmodule' T).toSubmodule, p v.1 ≠ 0 := by
  let q := p.comp σ.asModuleEquiv.toLinearMap
  have hq : q ≠ 0 := by
    intro h
    apply hp
    ext x
    exact congrArg (fun f : σ.asModule →ₗ[ℂ] W => f (σ.asModuleEquiv.symm x)) h
  have hspan : sSup (Submodule.restrictScalars ℂ ''
      {T : Submodule ℂ[L] σ.asModule | IsSimpleModule ℂ[L] T}) = ⊤ := by
    rw [← Submodule.restrictScalars_sSup, IsSemisimpleModule.sSup_simples_eq_top,
      Submodule.restrictScalars_top]
  obtain ⟨_, ⟨T, hT, rfl⟩, hne⟩ :=
    LinearMap.exists_ne_zero_of_sSup_eq_top hq _ hspan
  have hex : ∃ v : T.restrictScalars ℂ, q v.1 ≠ 0 := by
    by_contra! h
    apply hne
    ext v
    exact h v
  obtain ⟨v, hv⟩ := hex
  exact ⟨T, hT, ⟨v.1, v.2⟩, hv⟩

/-- Evaluation followed by a Γ-intertwiner is itself Γ-equivariant. -/
def evaluation (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    (hc : ActionsCommute ρ σ) (τ : Representation ℂ L V)
    (υ : Representation ℂ G W) (p : IntertwiningMap ρ υ) (v : V) :
    IntertwiningMap (multiplicityRepresentation ρ σ hc τ) υ where
  toLinearMap :=
    { toFun f := p (f v)
      map_add' f g := by simp
      map_smul' z f := by simp }
  isIntertwining' g := by
    ext f
    exact congrArg (fun F : H →ₗ[ℂ] W => F (f v)) (p.isIntertwining' g)


/-- Every actual irreducible Γ-subrepresentation is one of the actual
Hom_L multiplicity representations. The L-type is an actual simple submodule
of H, so its occurrence is part of the construction. -/
theorem multiplicity_types_complete
    (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    [IsSemisimpleModule ℂ[G] ρ.asModule]
    [IsSemisimpleModule ℂ[L] σ.asModule]
    (hc : ActionsCommute ρ σ) (heq : commutant σ = actionSpan ρ)
    (S : Subrepresentation ρ) [IsIrreducible S.toRepresentation] :
    ∃ T : Submodule ℂ[L] σ.asModule, IsSimpleModule ℂ[L] T ∧
      Nonempty (Representation.Equiv
        (multiplicityRepresentation ρ σ hc (Subrepresentation.ofSubmodule' T).toRepresentation)
        S.toRepresentation) := by
  have : Nontrivial S.toSubmodule := by
    change Nontrivial S.toRepresentation.asModule
    exact IsSimpleModule.nontrivial ℂ[G] S.toRepresentation.asModule
  obtain ⟨s, hs⟩ := exists_ne (0 : S.toSubmodule)
  have hi : inclusion ρ S ≠ 0 := by
    intro h
    apply hs
    apply Subtype.ext
    exact congrArg (fun f : IntertwiningMap S.toRepresentation ρ => f s) h
  obtain ⟨p, hp⟩ := exists_retraction ρ S.toRepresentation (inclusion ρ S) hi
  have hpn : p.toLinearMap ≠ 0 := by
    intro hz
    apply hs
    have he := congrArg (fun f : IntertwiningMap S.toRepresentation S.toRepresentation => f s) hp
    have hz' := congrArg (fun f : H →ₗ[ℂ] S.toSubmodule => f s.1) hz
    exact he.symm.trans hz'
  obtain ⟨T, hT, v, hv⟩ := exists_simple_nonzero σ p.toLinearMap hpn
  let Q := Subrepresentation.ofSubmodule' T
  have : IsSimpleModule ℂ[L] T := hT
  have : IsIrreducible Q.toRepresentation := irreducible_of_simple_submodule σ T
  let j := inclusion σ Q
  have hj : j ≠ 0 := by
    intro hz
    apply hv
    have he := congrArg (fun f : IntertwiningMap Q.toRepresentation σ => f v) hz
    change v.1 = 0 at he
    simp [he]
  have : Nontrivial (IntertwiningMap Q.toRepresentation σ) := ⟨⟨j, 0, hj⟩⟩
  have : IsIrreducible (multiplicityRepresentation ρ σ hc Q.toRepresentation) :=
    multiplicity_irreducible_of_mutual_commutant ρ σ hc heq Q.toRepresentation
  let A := evaluation ρ σ hc Q.toRepresentation S.toRepresentation p v
  have hA : A ≠ 0 := by
    intro hz
    exact hv (congrArg (fun f => f j) hz)
  exact ⟨T, hT, ⟨A.ofBijective ((IsIrreducible.bijective_or_eq_zero A).resolve_right hA)⟩⟩

/-- Completeness in the literal simple group-algebra submodule formulation
used by the exceptional-dimension spectral gap. -/
theorem simple_submodule_finrank_eq_multiplicity
    (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    [IsSemisimpleModule ℂ[G] ρ.asModule]
    [IsSemisimpleModule ℂ[L] σ.asModule]
    (hc : ActionsCommute ρ σ) (heq : commutant σ = actionSpan ρ)
    (S : Submodule ℂ[G] ρ.asModule) [IsSimpleModule ℂ[G] S] :
    ∃ T : Submodule ℂ[L] σ.asModule, IsSimpleModule ℂ[L] T ∧
      Module.finrank ℂ S = Module.finrank ℂ
        (IntertwiningMap (Subrepresentation.ofSubmodule' T).toRepresentation σ) := by
  have := irreducible_of_simple_submodule ρ S
  obtain ⟨T, hT, ⟨e⟩⟩ := multiplicity_types_complete ρ σ hc heq
    (Subrepresentation.ofSubmodule' S)
  refine ⟨T, hT, ?_⟩
  exact e.toLinearEquiv.finrank_eq.symm


/-- Any dimension property verified for actual simple L-types holds for
all actual simple Γ-submodules. This transports bounds, disjunctions, and
spectral gaps without postulating completeness. -/
theorem simple_submodule_dimension_property
    (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    [IsSemisimpleModule ℂ[G] ρ.asModule]
    [IsSemisimpleModule ℂ[L] σ.asModule]
    (hc : ActionsCommute ρ σ) (heq : commutant σ = actionSpan ρ)
    (P : ℕ → Prop)
    (hP : ∀ T : Submodule ℂ[L] σ.asModule, IsSimpleModule ℂ[L] T →
      P (Module.finrank ℂ
        (IntertwiningMap (Subrepresentation.ofSubmodule' T).toRepresentation σ)))
    (S : Submodule ℂ[G] ρ.asModule) [IsSimpleModule ℂ[G] S] :
    P (Module.finrank ℂ S) := by
  obtain ⟨T, hT, he⟩ := simple_submodule_finrank_eq_multiplicity ρ σ hc heq S
  rw [he]
  exact hP T hT

end

section Unitary

open Representation MutualCommutantMultiplicity FiniteMomentCommutant

variable {G L H : Type*} [Group G] [Group L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Native unitary completeness from the single actual commutant equality.
The reverse equality and both semisimplicity statements are derived. -/
theorem unitary_multiplicity_types_complete
    (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    (hρ : CanonicalExceptionalSpace.IsUnitary ρ)
    (hσ : CanonicalExceptionalSpace.IsUnitary σ)
    (heq : commutant ρ = actionSpan σ)
    (S : Subrepresentation ρ) [IsIrreducible S.toRepresentation] :
    ∃ T : Submodule ℂ[L] σ.asModule, IsSimpleModule ℂ[L] T ∧
      Nonempty (Representation.Equiv
        (multiplicityRepresentation ρ σ (actionsCommute_of_commutant_eq ρ σ heq)
          (Subrepresentation.ofSubmodule' T).toRepresentation)
        S.toRepresentation) := by
  have := CanonicalExceptionalSpace.unitary_semisimple_asModule ρ hρ
  have := CanonicalExceptionalSpace.unitary_semisimple_asModule σ hσ
  exact multiplicity_types_complete ρ σ (actionsCommute_of_commutant_eq ρ σ heq)
    (mutual_commutant ρ σ heq) S

/-- Every actual Γ-simple dimension is an actual occurring multiplicity.
This is the numerical identification needed by the unary bootstrap. -/
theorem unitary_simple_submodule_finrank_eq_multiplicity
    (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    (hρ : CanonicalExceptionalSpace.IsUnitary ρ)
    (hσ : CanonicalExceptionalSpace.IsUnitary σ)
    (heq : commutant ρ = actionSpan σ)
    (S : Submodule ℂ[G] ρ.asModule) [IsSimpleModule ℂ[G] S] :
    ∃ T : Submodule ℂ[L] σ.asModule, IsSimpleModule ℂ[L] T ∧
      Module.finrank ℂ S = Module.finrank ℂ
        (IntertwiningMap (Subrepresentation.ofSubmodule' T).toRepresentation σ) := by
  have := CanonicalExceptionalSpace.unitary_semisimple_asModule ρ hρ
  have := CanonicalExceptionalSpace.unitary_semisimple_asModule σ hσ
  exact simple_submodule_finrank_eq_multiplicity ρ σ
    (actionsCommute_of_commutant_eq ρ σ heq) (mutual_commutant ρ σ heq) S

/-- Native transport of any multiplicity-dimension estimate to all simple
Γ-submodules, with no finite-group assumption on Γ or L. -/
theorem unitary_simple_submodule_dimension_property
    (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    (hρ : CanonicalExceptionalSpace.IsUnitary ρ)
    (hσ : CanonicalExceptionalSpace.IsUnitary σ)
    (heq : commutant ρ = actionSpan σ)
    (P : ℕ → Prop)
    (hP : ∀ T : Submodule ℂ[L] σ.asModule, IsSimpleModule ℂ[L] T →
      P (Module.finrank ℂ
        (IntertwiningMap (Subrepresentation.ofSubmodule' T).toRepresentation σ)))
    (S : Submodule ℂ[G] ρ.asModule) [IsSimpleModule ℂ[G] S] :
    P (Module.finrank ℂ S) := by
  obtain ⟨T, hT, he⟩ := unitary_simple_submodule_finrank_eq_multiplicity ρ σ hρ hσ heq S
  rw [he]
  exact hP T hT

end Unitary
end AdditiveDichotomyRebuild.CompleteMultiplicityTypes
