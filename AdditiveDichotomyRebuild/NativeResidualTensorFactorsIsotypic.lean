import AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionHomogeneity
import AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionBlocks

/-! An irreducible representation of a central product restricts
isotypically to each actual factor. This uses only irreducibility of the
original extension, not a moment or primitivity assumption on it. -/
namespace AdditiveDichotomyRebuild.NativeResidualTensorFactorsIsotypic
open Representation FiniteMultiplicityEvaluation NativeFiniteIrreducibleTypes
open NativePrimitiveNormalRestrictionTypes NativePrimitiveNormalRestrictionBlocks
open NativePrimitiveNormalRestrictionHomogeneity NativeNormalPRestrictionCoordinates
open NativeDesignPrimitivity FiniteMomentCommutant
open scoped MonoidAlgebra
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
variable (P : Subgroup G) [P.Normal]

/-- In a central product, conjugation on the chosen factor is inner. -/
theorem normalTwist_inner (hgen : P ⊔ Subgroup.centralizer (P : Set G) = ⊤) (g : G) :
    ∃ p : P, ∀ q : P, normalTwist P g q = p⁻¹ * q * p := by
  have hg : g ∈ P ⊔ Subgroup.centralizer (P : Set G) := by rw [hgen]; trivial
  obtain ⟨p,hp,c,hc,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
  refine ⟨⟨p,hp⟩,fun q => ?_⟩
  apply Subtype.ext
  have he := Subgroup.mem_centralizer_iff.mp hc (p⁻¹ * q.val * p)
    (P.mul_mem (P.mul_mem (P.inv_mem hp) q.property) hp)
  change (normalTwist P (p * c) q).val = p⁻¹ * q.val * p
  simp only [normalTwist,MulAut.conjNormal_symm_apply,mul_inv_rev]
  calc
    c⁻¹ * p⁻¹ * q.val * (p * c) = c⁻¹ * ((p⁻¹ * q.val * p) * c) := by group
    _ = c⁻¹ * (c * (p⁻¹ * q.val * p)) := by rw [he]
    _ = p⁻¹ * q.val * p := by group

/-- An actual inner twist is equivalent via the representation matrix
of its conjugating element. -/
def innerTwistEquiv (τ : Representation ℂ P V) (a : P ≃* P)
    (p : P) (ha : ∀ q, a q = p⁻¹ * q * p) :
    Representation.Equiv (τ.comp a.toMonoidHom) τ where
  toLinearEquiv := LinearMap.GeneralLinearGroup.toLinearEquiv (τ.asGroupHom p)
  isIntertwining' q := by
    change τ p * τ (a q) = τ q * τ p
    rw [← map_mul,← map_mul,ha]
    congr 1
    group

variable [Fintype P]

/-- No simple type is permuted inside a central product. -/
theorem normal_type_fixed (hgen : P ⊔ Subgroup.centralizer (P : Set G) = ⊤)
    (g : G) (i : TypeIndex P) : typePermutation (normalTwist P g) i = i := by
  obtain ⟨p,hp⟩ := normalTwist_inner P hgen g
  let e := innerTwistEquiv P (typeRepresentation P i) (normalTwist P g) p hp
  exact typeRepresentation_injective P _ _
    ((typeEquiv ((typeRepresentation P i).comp (normalTwist P g).toMonoidHom)).trans e)

/-- A simple matrix representation cannot preserve two different occupied
coordinate blocks individually. -/
theorem labels_constant_of_irreducible
    {I β : Type*} [Fintype I] [DecidableEq I] [DecidableEq β]
    (ρ : G →* (Matrix I I ℂ)ˣ) [IsIrreducible (matrixRepresentation ρ)]
    (label : I → β)
    (hblock : ∀ g, MapsBlocks (matrixValue ρ g) label (Equiv.refl β)) :
    ∀ i j, label i = label j := by
  intro i j
  let S : Subrepresentation (matrixRepresentation ρ) :=
    { toSubmodule := blockSpace label (label i)
      apply_mem_toSubmodule g v hv := hblock g (label i) v hv }
  have hi : Pi.single i (1 : ℂ) ∈ S.toSubmodule := by
    intro k hk
    have hki : k ≠ i := by intro h; subst k; exact hk rfl
    simp [Pi.single_eq_of_ne hki]
  have hn : S ≠ ⊥ := by
    intro he
    have hz : (Pi.single i (1 : ℂ) : I → ℂ) = 0 := by
      have hh : Pi.single i (1 : ℂ) ∈ (⊥ : Subrepresentation (matrixRepresentation ρ)).toSubmodule := he ▸ hi
      change (Pi.single i (1 : ℂ) : I → ℂ) = 0 at hh
      exact hh
    have := congrFun hz i
    simp at this
  have ht : S = ⊤ := (eq_bot_or_eq_top S).resolve_left hn
  have hj : Pi.single j (1 : ℂ) ∈ S.toSubmodule := by rw [ht]; trivial
  by_contra hne
  have hz := hj j (fun h => hne h.symm)
  simp at hz

section Decomposition
variable {J : Type*} [Fintype J] [DecidableEq J] {W : J → Type*}
  [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)] [∀ j, FiniteDimensional ℂ (W j)]
variable (ρ : Representation ℂ G V) [IsIrreducible ρ]
  (τ : ∀ j, Representation ℂ P (W j)) [∀ j, IsIrreducible (τ j)]
  (E : Representation.Equiv (ρ.comp P.subtype) (piRepresentation τ))

include ρ E in
/-- Schur type blocks become individually invariant under the whole
central product, so ambient irreducibility forces a single actual type. -/
theorem central_product_type_labels
    (hgen : P ⊔ Subgroup.centralizer (P : Set G) = ⊤) :
    ∀ i j, typeOf (τ i) = typeOf (τ j) := by
  classical
  have : IsIrreducible (matrixRepresentation (ambientMatrices P ρ τ E)) :=
    coordinateMatrices_irreducible ρ (decompositionBasis P ρ τ E)
  have hlabels := labels_constant_of_irreducible (ambientMatrices P ρ τ E)
    (coordinateLabel P τ) (fun g => by
      have he : typePermutation (normalTwist P g) = Equiv.refl (TypeIndex P) := by
        apply Equiv.ext; intro i; exact normal_type_fixed P hgen g i
      simpa only [he] using maps_type_blocks P ρ τ E g)
  have pos (k : J) : 0 < Module.finrank ℂ (W k) := by
    have : Nontrivial (τ k).asModule := IsSimpleModule.nontrivial ℂ[P] (τ k).asModule
    have : Nontrivial (W k) := (τ k).asModuleEquiv.symm.toEquiv.nontrivial
    exact Module.finrank_pos
  exact fun i j => hlabels ⟨i,0,pos i⟩ ⟨j,0,pos j⟩
end Decomposition

variable (ρ : Representation ℂ G V) [IsIrreducible ρ] [FiniteDimensional ℂ V]

/-- Every actual irreducible constituent of a central-product factor has
the same type, with the finite simple decomposition chosen internally. -/
theorem central_product_constituents_equiv
    (hgen : P ⊔ Subgroup.centralizer (P : Set G) = ⊤)
    (S T : Subrepresentation (ρ.comp P.subtype))
    (hS : IsIrreducible S.toRepresentation) (hT : IsIrreducible T.toRepresentation) :
    Nonempty (Representation.Equiv S.toRepresentation T.toRepresentation) := by
  classical
  have : NeZero (Nat.card P : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := P)).ne'⟩
  obtain ⟨d,A,hA,⟨E⟩⟩ := exists_simple_pi_equiv (ρ.comp P.subtype)
  let (i : Fin d) : IsIrreducible (A i).toRepresentation := hA i
  exact constituents_equiv_of_type_labels (ρ.comp P.subtype)
    (fun i => (A i).toRepresentation) E
    (central_product_type_labels P ρ (fun i => (A i).toRepresentation) E hgen) S T hS hT

theorem central_product_restriction_isotypic
    (hgen : P ⊔ Subgroup.centralizer (P : Set G) = ⊤) :
    IsIsotypic ℂ[P] (Representation.asModule (ρ.comp P.subtype)) :=
  NativeNormalPRestrictionIsotypic.isIsotypic_of_constituents_equiv (ρ.comp P.subtype)
    (central_product_constituents_equiv P ρ hgen)

/-- The actual faithful simple constituent and its Hom tensor evaluation
are obtained internally from a faithful irreducible central product. -/
theorem central_product_exists_faithful_tensor
    (hgen : P ⊔ Subgroup.centralizer (P : Set G) = ⊤) (hf : Function.Injective ρ) :
    ∃ S : Subrepresentation (ρ.comp P.subtype), IsIrreducible S.toRepresentation ∧
      Function.Injective S.toRepresentation ∧
      Nonempty (Representation.Equiv
        (S.toRepresentation.tprod (Representation.trivial ℂ P
          (IntertwiningMap S.toRepresentation (ρ.comp P.subtype)))) (ρ.comp P.subtype)) := by
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[G] ρ.asModule
  have : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  have : NeZero (Nat.card P : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := P)).ne'⟩
  exact NativeNormalPRestrictionIsotypic.exists_faithful_tensor_decomposition
    (ρ.comp P.subtype) (hf.comp Subtype.val_injective)
    (central_product_constituents_equiv P ρ hgen)

end
end AdditiveDichotomyRebuild.NativeResidualTensorFactorsIsotypic
