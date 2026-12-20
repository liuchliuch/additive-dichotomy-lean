import AdditiveDichotomyRebuild.CanonicalExceptionalSpace
import Mathlib.RepresentationTheory.Irreducible

/-!
# Multiplicity spaces for mutual commutants

Suppose the commutant of one unitary action on a finite-dimensional
complex space equals the linear span of a second unitary action.
Complete reducibility and Jacobson density give the reverse equality.
The second group need not be finite.

Splitting nonzero intertwiners from an irreducible type shows that its
multiplicity space is irreducible under the first group whenever the
type occurs. Retractions and Schur's lemma rule out nonzero intertwiners
between the multiplicity spaces of inequivalent types.
-/

open scoped MonoidAlgebra

namespace AdditiveDichotomyRebuild.MutualCommutantMultiplicity

noncomputable section

open Representation
open FiniteMomentCommutant

variable {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]

/-- The linear span of the actual action operators. -/
def actionSpan (ρ : Representation ℂ G H) : Submodule ℂ (Module.End ℂ H) :=
  Submodule.span ℂ (Set.range ρ)

theorem asAlgebraHom_mem_actionSpan (ρ : Representation ℂ G H) (a : ℂ[G]) :
    ρ.asAlgebraHom a ∈ actionSpan ρ := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simpa using (actionSpan ρ).add_mem ha hb
  | single g z =>
    simpa using (actionSpan ρ).smul_mem z (Submodule.subset_span ⟨g, rfl⟩)

/-- Finite-dimensional semisimple bicommutant theorem, obtained from Jacobson
 density on a genuine finite vector-space basis. -/
theorem mem_actionSpan_of_commutes_commutant [FiniteDimensional ℂ H]
    (ρ : Representation ℂ G H) [IsSemisimpleModule ℂ[G] ρ.asModule]
    (T : Module.End ℂ H)
    (hT : ∀ F ∈ commutant ρ, T.comp F = F.comp T) : T ∈ actionSpan ρ := by
  classical
  let t : Module.End (Module.End ℂ[G] ρ.asModule) ρ.asModule :=
    { toFun := T
      map_add' := T.map_add
      map_smul' := by
        intro f x
        let e := (Representation.invariantsEquivIntertwiningMap ρ ρ).trans
          (Representation.IntertwiningMap.equivAlgEnd ρ).toLinearEquiv
        let F := e.symm f
        have he := congrArg (fun A : Module.End ℂ H => A x) (hT F.1 F.2)
        exact he }
  let b := Module.finBasis ℂ ρ.asModule
  obtain ⟨a, ha⟩ := jacobson_density t (Finset.univ.image b)
  have he : T = ρ.asAlgebraHom a := by
    apply (b.map ρ.asModuleEquiv).ext
    intro i
    exact ha (b i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  rw [he]
  exact asAlgebraHom_mem_actionSpan ρ a

variable {L : Type*} [Group L]

/-- Commuting with the L-action is equivalent to commuting with its linear span. -/
theorem commutes_actionSpan (ρ : Representation ℂ L H) (T : Module.End ℂ H)
    (hT : T ∈ commutant ρ) (F : Module.End ℂ H) (hF : F ∈ actionSpan ρ) :
    T.comp F = F.comp T := by
  have h := (mem_commutant_iff ρ T).mp hT
  induction hF using Submodule.span_induction with
  | mem F hF => obtain ⟨g, rfl⟩ := hF; exact h g
  | zero => simp
  | add F K hF hK ihF ihK => simp [LinearMap.comp_add, LinearMap.add_comp, ihF, ihK]
  | smul z F hF ih => simp [LinearMap.comp_smul, LinearMap.smul_comp, ih]

/-- The reverse centralizer identity is a theorem, not a second hypothesis. -/
theorem mutual_commutant [FiniteDimensional ℂ H]
    (ρ : Representation ℂ G H) [IsSemisimpleModule ℂ[G] ρ.asModule]
    (σ : Representation ℂ L H) (heq : commutant ρ = actionSpan σ) :
    commutant σ = actionSpan ρ := by
  apply le_antisymm
  · intro T hT
    apply mem_actionSpan_of_commutes_commutant ρ T
    intro F hF
    exact commutes_actionSpan σ T hT F (heq ▸ hF)
  · apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    apply (mem_commutant_iff σ (ρ g)).mpr
    intro l
    have hl : σ l ∈ commutant ρ := heq.symm ▸ Submodule.subset_span ⟨l, rfl⟩
    exact ((mem_commutant_iff ρ (σ l)).mp hl g).symm


/-- Literal commuting-action condition, before any commutant theorem is used. -/
def ActionsCommute (ρ : Representation ℂ G H) (σ : Representation ℂ L H) : Prop :=
  ∀ g l, (ρ g).comp (σ l) = (σ l).comp (ρ g)

/-- Each Γ-operator is an actual L-intertwiner. -/
def actingIntertwiner (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    (hc : ActionsCommute ρ σ) (g : G) : IntertwiningMap σ σ :=
  ⟨ρ g, hc g⟩

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The actual multiplicity representation on Hom_L(V,H), by postcomposition. -/
def multiplicityRepresentation (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    (hc : ActionsCommute ρ σ) (τ : Representation ℂ L V) :
    Representation ℂ G (IntertwiningMap τ σ) where
  toFun g := IntertwiningMap.llcomp τ σ σ (actingIntertwiner ρ σ hc g)
  map_one' := by ext f x; change ρ 1 (f x) = f x; simp
  map_mul' g h := by ext f x; change ρ (g * h) (f x) = ρ g (ρ h (f x)); simp

@[simp] theorem multiplicityRepresentation_apply
    (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    (hc : ActionsCommute ρ σ) (τ : Representation ℂ L V)
    (g : G) (f : IntertwiningMap τ σ) (v : V) :
    multiplicityRepresentation ρ σ hc τ g f v = ρ g (f v) := rfl

/-- Lift the actual reverse commutant identity through the injective forgetful
map. This is a span statement about real L-intertwiners. -/
theorem intertwiner_mem_span (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    (hc : ActionsCommute ρ σ) (heq : commutant σ = actionSpan ρ)
    (F : IntertwiningMap σ σ) :
    F ∈ Submodule.span ℂ (Set.range (actingIntertwiner ρ σ hc)) := by
  let u := IntertwiningMap.toLinearMapl (ρ := σ) (σ := σ)
  have hspan : (Submodule.span ℂ (Set.range (actingIntertwiner ρ σ hc))).map u =
      actionSpan ρ := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hF : F.toLinearMap ∈ commutant σ :=
    (mem_commutant_iff σ F.toLinearMap).mpr F.isIntertwining'
  have hmem : F.toLinearMap ∈
      (Submodule.span ℂ (Set.range (actingIntertwiner ρ σ hc))).map u := by
    rw [hspan, ← heq]
    exact hF
  obtain ⟨F', hF', he⟩ := hmem
  exact (IntertwiningMap.toLinearMap_injective σ σ he) ▸ hF'

/-- Γ-invariance of a multiplicity subspace implies invariance under every
L-endomorphism of H; the extension to the span is proved, not assumed. -/
theorem subrepresentation_postcompose_mem
    (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    (hc : ActionsCommute ρ σ) (heq : commutant σ = actionSpan ρ)
    (τ : Representation ℂ L V)
    (P : Subrepresentation (multiplicityRepresentation ρ σ hc τ))
    (F : IntertwiningMap σ σ) (f : IntertwiningMap τ σ) (hf : f ∈ P) :
    F.comp f ∈ P := by
  change F.comp f ∈ P.toSubmodule
  have hF := intertwiner_mem_span ρ σ hc heq F
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨g, rfl⟩ := hF
    exact P.apply_mem_toSubmodule g hf
  | zero => simp
  | add F K hF hK ihF ihK =>
    simpa [IntertwiningMap.comp_def] using P.toSubmodule.add_mem ihF ihK
  | smul z F hF ih =>
    simpa [IntertwiningMap.smul_comp] using P.toSubmodule.smul_mem z ih

/-- Γ-intertwiners between multiplicity spaces commute with postcomposition
by every L-endomorphism of H. -/
theorem multiplicity_intertwiner_postcompose
    (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    (hc : ActionsCommute ρ σ) (heq : commutant σ = actionSpan ρ)
    (τ : Representation ℂ L V) (υ : Representation ℂ L W)
    (A : IntertwiningMap (multiplicityRepresentation ρ σ hc τ)
      (multiplicityRepresentation ρ σ hc υ))
    (F : IntertwiningMap σ σ) (f : IntertwiningMap τ σ) :
    A (F.comp f) = F.comp (A f) := by
  have hF := intertwiner_mem_span ρ σ hc heq F
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨g, rfl⟩ := hF
    exact congrArg (fun k => k f) (A.isIntertwining' g)
  | zero => simp
  | add F K hF hK ihF ihK => simp [IntertwiningMap.comp_def, map_add, ihF, ihK] at *
  | smul z F hF ih => simp [IntertwiningMap.smul_comp, map_smul, ih]

/-- A nonzero map out of a simple type can be sent to any other multiplicity
vector by an actual L-endomorphism of H. This follows from splitting f. -/
theorem exists_postcompose_eq (σ : Representation ℂ L H)
    [IsSemisimpleModule ℂ[L] σ.asModule]
    (τ : Representation ℂ L V) [IsIrreducible τ]
    (f : IntertwiningMap τ σ) (hf : f ≠ 0) (g : IntertwiningMap τ σ) :
    ∃ F : IntertwiningMap σ σ, F.comp f = g := by
  let e := IntertwiningMap.equivLinearMapAsModule τ σ
  have hinj : Function.Injective (e f) := IsIrreducible.injective_or_eq_zero f |>.resolve_right hf
  obtain ⟨F, hF⟩ := IsSemisimpleModule.extension_property (e f) hinj (e g)
  refine ⟨(IntertwiningMap.equivAlgEnd σ).symm F, ?_⟩
  ext v
  exact congrArg (fun k : τ.asModule →ₗ[ℂ[L]] σ.asModule => k v) hF

/-- Actual irreducibility for an occurring L-type. The occurrence/nonzero
condition is necessary: absent types have zero multiplicity space. -/
theorem multiplicity_irreducible_of_mutual_commutant
    (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    [IsSemisimpleModule ℂ[L] σ.asModule]
    (hc : ActionsCommute ρ σ) (heq : commutant σ = actionSpan ρ)
    (τ : Representation ℂ L V) [IsIrreducible τ]
    [Nontrivial (IntertwiningMap τ σ)] :
    IsIrreducible (multiplicityRepresentation ρ σ hc τ) := by
  have hbt : (⊥ : Subrepresentation (multiplicityRepresentation ρ σ hc τ)) ≠ ⊤ := by
    intro h
    obtain ⟨f, hf⟩ := exists_ne (0 : IntertwiningMap τ σ)
    have : f ∈ (⊥ : Subrepresentation (multiplicityRepresentation ρ σ hc τ)) := by
      rw [h]; trivial
    exact hf this
  have : Nontrivial (Subrepresentation (multiplicityRepresentation ρ σ hc τ)) :=
    ⟨⟨⊥, ⊤, hbt⟩⟩
  refine ⟨?_⟩
  intro P
  by_cases hP : P = ⊥
  · exact Or.inl hP
  · right
    apply top_unique
    intro g hg
    have hex : ∃ f : IntertwiningMap τ σ, f ∈ P ∧ f ≠ 0 := by
      by_contra! hz
      apply hP
      apply le_bot_iff.mp
      intro f hf
      exact hz f hf
    obtain ⟨f, hf, hn⟩ := hex
    obtain ⟨F, rfl⟩ := exists_postcompose_eq σ τ f hn g
    exact subrepresentation_postcompose_mem ρ σ hc heq τ P F f hf


/-- A nonzero embedding of a simple type has an actual equivariant retraction. -/
theorem exists_retraction (σ : Representation ℂ L H)
    [IsSemisimpleModule ℂ[L] σ.asModule]
    (τ : Representation ℂ L V) [IsIrreducible τ]
    (f : IntertwiningMap τ σ) (hf : f ≠ 0) :
    ∃ r : IntertwiningMap σ τ, r.comp f = IntertwiningMap.id τ := by
  let e := IntertwiningMap.equivLinearMapAsModule τ σ
  have hinj : Function.Injective (e f) := IsIrreducible.injective_or_eq_zero f |>.resolve_right hf
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property (e f) hinj
    (LinearMap.id : Module.End ℂ[L] τ.asModule)
  refine ⟨(IntertwiningMap.equivLinearMapAsModule σ τ).symm r, ?_⟩
  ext v
  exact congrArg (fun k : Module.End ℂ[L] τ.asModule => k v) hr

/-- Schur separation in the direction used by a retraction projector. -/
theorem intertwiner_eq_zero_of_inequivalent
    (τ : Representation ℂ L V) (υ : Representation ℂ L W)
    [IsIrreducible τ] [IsIrreducible υ]
    (hne : ¬ Nonempty (Representation.Equiv τ υ))
    (f : IntertwiningMap υ τ) : f = 0 := by
  apply (IsIrreducible.bijective_or_eq_zero f).resolve_left
  intro hf
  exact hne ⟨(f.ofBijective hf).symm⟩

/-- Distinct L-types give zero Γ-intertwining space between their actual
multiplicity modules. The proof constructs the projector f r, rather than
assuming a block decomposition or its consequences. -/
theorem multiplicity_intertwiner_eq_zero
    (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    [IsSemisimpleModule ℂ[L] σ.asModule]
    (hc : ActionsCommute ρ σ) (heq : commutant σ = actionSpan ρ)
    (τ : Representation ℂ L V) (υ : Representation ℂ L W)
    [IsIrreducible τ] [IsIrreducible υ]
    (hne : ¬ Nonempty (Representation.Equiv τ υ))
    (A : IntertwiningMap (multiplicityRepresentation ρ σ hc τ)
      (multiplicityRepresentation ρ σ hc υ)) : A = 0 := by
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨r, hr⟩ := exists_retraction σ τ f hf
  let F := f.comp r
  have hF : F.comp f = f := by
    ext v
    exact congrArg f (congrArg (fun k : IntertwiningMap τ τ => k v) hr)
  have hz : r.comp (A f) = 0 := intertwiner_eq_zero_of_inequivalent τ υ hne _
  have hFA : F.comp (A f) = 0 := by
    ext w
    have h := congrArg (fun k : IntertwiningMap υ τ => k w) hz
    change r (A f w) = 0 at h
    change f (r (A f w)) = 0
    rw [h, map_zero]
  calc
    A f = A (F.comp f) := congrArg A hF.symm
    _ = F.comp (A f) := multiplicity_intertwiner_postcompose ρ σ hc heq τ υ A F f
    _ = 0 := hFA

/-- Pairwise inequivalence of occurring multiplicity modules. -/
theorem multiplicity_inequivalent_of_mutual_commutant
    (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    [IsSemisimpleModule ℂ[L] σ.asModule]
    (hc : ActionsCommute ρ σ) (heq : commutant σ = actionSpan ρ)
    (τ : Representation ℂ L V) (υ : Representation ℂ L W)
    [IsIrreducible τ] [IsIrreducible υ] [Nontrivial (IntertwiningMap τ σ)]
    (hne : ¬ Nonempty (Representation.Equiv τ υ)) :
    ¬ Nonempty (Representation.Equiv (multiplicityRepresentation ρ σ hc τ)
      (multiplicityRepresentation ρ σ hc υ)) := by
  rintro ⟨e⟩
  have hz := multiplicity_intertwiner_eq_zero ρ σ hc heq τ υ hne e.toIntertwiningMap
  obtain ⟨f, hf⟩ := exists_ne (0 : IntertwiningMap τ σ)
  apply hf
  apply e.injective
  have h := congrArg (fun k => k f) hz
  simpa using h

/-- The input commutant identity already implies the two actions commute. -/
theorem actionsCommute_of_commutant_eq
    (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    (heq : commutant ρ = actionSpan σ) : ActionsCommute ρ σ := by
  intro g l
  have hl : σ l ∈ commutant ρ := heq.symm ▸ Submodule.subset_span ⟨l, rfl⟩
  exact ((mem_commutant_iff ρ (σ l)).mp hl g).symm

end

section Unitary

open Representation FiniteMomentCommutant

variable {G L H V W : Type*} [Group G] [Group L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Native unitary statement: only one actual commutant equality is an input.
This is valid for finite L and, in fact, for arbitrary L as well. Γ need not be finite. -/
theorem unitary_multiplicity_irreducible
    (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    (hρ : CanonicalExceptionalSpace.IsUnitary ρ)
    (hσ : CanonicalExceptionalSpace.IsUnitary σ)
    (heq : commutant ρ = actionSpan σ)
    (τ : Representation ℂ L V) [IsIrreducible τ]
    [Nontrivial (IntertwiningMap τ σ)] :
    IsIrreducible (multiplicityRepresentation ρ σ
      (actionsCommute_of_commutant_eq ρ σ heq) τ) := by
  have := CanonicalExceptionalSpace.unitary_semisimple_asModule ρ hρ
  have := CanonicalExceptionalSpace.unitary_semisimple_asModule σ hσ
  exact multiplicity_irreducible_of_mutual_commutant ρ σ
    (actionsCommute_of_commutant_eq ρ σ heq) (mutual_commutant ρ σ heq) τ

/-- Native pairwise inequivalence for distinct occurring irreducible L-types. -/
theorem unitary_multiplicity_inequivalent
    (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    (hρ : CanonicalExceptionalSpace.IsUnitary ρ)
    (hσ : CanonicalExceptionalSpace.IsUnitary σ)
    (heq : commutant ρ = actionSpan σ)
    (τ : Representation ℂ L V) (υ : Representation ℂ L W)
    [IsIrreducible τ] [IsIrreducible υ] [Nontrivial (IntertwiningMap τ σ)]
    (hne : ¬ Nonempty (Representation.Equiv τ υ)) :
    ¬ Nonempty (Representation.Equiv
      (multiplicityRepresentation ρ σ (actionsCommute_of_commutant_eq ρ σ heq) τ)
      (multiplicityRepresentation ρ σ (actionsCommute_of_commutant_eq ρ σ heq) υ)) := by
  have := CanonicalExceptionalSpace.unitary_semisimple_asModule ρ hρ
  have := CanonicalExceptionalSpace.unitary_semisimple_asModule σ hσ
  exact multiplicity_inequivalent_of_mutual_commutant ρ σ
    (actionsCommute_of_commutant_eq ρ σ heq) (mutual_commutant ρ σ heq) τ υ hne


/-- The occurrence input can be supplied by one concrete nonzero L-map,
without any numerical or decomposition premise. -/
theorem unitary_multiplicity_irreducible_of_nonzero
    (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    (hρ : CanonicalExceptionalSpace.IsUnitary ρ)
    (hσ : CanonicalExceptionalSpace.IsUnitary σ)
    (heq : commutant ρ = actionSpan σ)
    (τ : Representation ℂ L V) [IsIrreducible τ]
    (f : IntertwiningMap τ σ) (hf : f ≠ 0) :
    IsIrreducible (multiplicityRepresentation ρ σ
      (actionsCommute_of_commutant_eq ρ σ heq) τ) := by
  have : Nontrivial (IntertwiningMap τ σ) := ⟨⟨f, 0, hf⟩⟩
  exact unitary_multiplicity_irreducible ρ σ hρ hσ heq τ

/-- The zero-intertwiner conclusion needs no occurrence assumptions. -/
theorem unitary_multiplicity_intertwiner_eq_zero
    (ρ : Representation ℂ G H) (σ : Representation ℂ L H)
    (hρ : CanonicalExceptionalSpace.IsUnitary ρ)
    (hσ : CanonicalExceptionalSpace.IsUnitary σ)
    (heq : commutant ρ = actionSpan σ)
    (τ : Representation ℂ L V) (υ : Representation ℂ L W)
    [IsIrreducible τ] [IsIrreducible υ]
    (hne : ¬ Nonempty (Representation.Equiv τ υ))
    (A : IntertwiningMap
      (multiplicityRepresentation ρ σ (actionsCommute_of_commutant_eq ρ σ heq) τ)
      (multiplicityRepresentation ρ σ (actionsCommute_of_commutant_eq ρ σ heq) υ)) : A = 0 := by
  have := CanonicalExceptionalSpace.unitary_semisimple_asModule ρ hρ
  have := CanonicalExceptionalSpace.unitary_semisimple_asModule σ hσ
  exact multiplicity_intertwiner_eq_zero ρ σ (actionsCommute_of_commutant_eq ρ σ heq)
    (mutual_commutant ρ σ heq) τ υ hne A

end Unitary
end AdditiveDichotomyRebuild.MutualCommutantMultiplicity
