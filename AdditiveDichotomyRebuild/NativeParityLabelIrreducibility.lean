import AdditiveDichotomyRebuild.NativeParitySubdirectCanonical
import AdditiveDichotomyRebuild.NativePauliEvenToUnaryWidth

/-! The actual linear quotient and the characteristic Pauli normalizer
give the same representation on the original binary labels. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace Representation

noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance {d : ℕ} : Fact (∀ p : Label d, p*p=1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

def naturalLabelEquiv (d : ℕ) : Additive (Label d) ≃ₗ[ZMod 2] HyperbolicSpace d :=
  let e : Additive (Label d) ≃+ HyperbolicSpace d :=
    { toFun := fun x => x.toMul.toAdd
      invFun := fun x => Additive.ofMul (Multiplicative.ofAdd x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  e.toLinearEquiv (fun c x => ZMod.map_smul e c x)

variable {d : ℕ} {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ]
variable (s : System (Label d) ι) (u : Γ →* MatUnit ι)
variable (hA : representedPauli s ≤ sectorImage u)
variable (hC : ((representedPauli s).subgroupOf (sectorImage u)).Characteristic)

include hA hC in
theorem sector_normalizes_representedPauli (g : Γ) :
    project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _) :=
  normalizer_le_of_characteristic hA hC
    ((sectorImage u).le_normalizer (show project (u g) ∈ sectorImage u from ⟨g,rfl⟩))

variable (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))

/-- The usual irreducibility of the actual canonical label action gives
the invariant-submodule condition of the physical Pauli normalizer. -/
theorem labelIrreducible_of_canonical
    (hi : IsIrreducible (labelRepresentation (canonicalLabelQuotient s u hn))) :
    LabelIrreducible s (sectorImage u) hA hC := by
  intro W hW
  let e := naturalLabelEquiv d
  let T : Subrepresentation (labelRepresentation (canonicalLabelQuotient s u hn)) :=
    { toSubmodule := W.map e.toLinearMap
      apply_mem_toSubmodule := by
        rintro q _ ⟨x,hx,rfl⟩
        obtain ⟨g,rfl⟩ := canonicalLabelProjection_surjective s u hn q
        have hmem := hW (sectorProjection u g) x hx
        exact ⟨_,hmem,rfl⟩ }
  have := hi
  rcases eq_bot_or_eq_top T with h | h
  · left
    have hh := congrArg (fun V : Subrepresentation
      (labelRepresentation (canonicalLabelQuotient s u hn)) => V.toSubmodule) h
    change W.map e.toLinearMap = ⊥ at hh
    apply (Submodule.map_injective_of_injective e.injective)
    simpa only [Submodule.map_bot] using hh
  · right
    have hh := congrArg (fun V : Subrepresentation
      (labelRepresentation (canonicalLabelQuotient s u hn)) => V.toSubmodule) h
    change W.map e.toLinearMap = ⊤ at hh
    apply (Submodule.map_injective_of_injective e.injective)
    rwa [Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective]

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
