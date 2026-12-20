import AdditiveDichotomyRebuild.NativePhysicalV4ActualLabelQuotients
import AdditiveDichotomyRebuild.NativeParityLabelMomentTwo
import AdditiveDichotomyRebuild.NativeParityQuadraticFromForm

/-! The actual binary label action of a projective block is the pullback
of its canonical quotient action. Its kernel and conjugation equations
match the inputs of the two-block module obstruction. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open Representation NativeCharacteristicPCore

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

local instance v4BlockLabelPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem irreducible_comp_surjective {B Q V : Type*} [Group B] [Group Q]
    [AddCommGroup V] [Module (ZMod 2) V] (σ : Representation (ZMod 2) Q V)
    (f : B →* Q) (hf : Function.Surjective f) [IsIrreducible σ] :
    IsIrreducible (σ.comp f) := by
  have hne : (⊥ : Subrepresentation (σ.comp f)) ≠ ⊤ := by
    intro h
    apply (bot_ne_top : (⊥ : Subrepresentation σ) ≠ ⊤)
    exact Subrepresentation.toSubmodule_injective
      (show (⊥ : Submodule (ZMod 2) V) = ⊤ from
        congrArg (fun W : Subrepresentation (σ.comp f) => W.toSubmodule) h)
  refine { exists_pair_ne := ⟨⊥,⊤,hne⟩, eq_bot_or_eq_top := ?_ }
  intro W
  let W' : Subrepresentation σ :=
    { toSubmodule := W.toSubmodule
      apply_mem_toSubmodule := by
        rintro q v hv
        obtain ⟨g,rfl⟩ := hf q
        exact W.apply_mem_toSubmodule g hv }
  rcases eq_bot_or_eq_top W' with h | h
  · have hW : W.toSubmodule = ⊥ :=
      congrArg (fun T : Subrepresentation σ => T.toSubmodule) h
    exact Or.inl (Subrepresentation.toSubmodule_injective hW)
  · have hW : W.toSubmodule = ⊤ :=
      congrArg (fun T : Subrepresentation σ => T.toSubmodule) h
    exact Or.inr (Subrepresentation.toSubmodule_injective hW)

variable {d : ℕ} {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ]

/-- The original projective block gives its irreducible binary Pauli
module, with exact conjugation by the original projector classes. -/
theorem exists_actual_binary_block_action
    (s : System (Label d) ι) (u : Γ →* MatUnit ι)
    (h : ∀ p, labelProjective s p ∈ sectorImage u)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hI : IsIrreducible (labelRepresentation (canonicalLabelQuotient s u hn))) :
    let P := (projectivePauli s).subgroupOf (sectorImage u)
    ∃ (ρ : Representation (ZMod 2) (sectorImage u) (HyperbolicSpace d))
      (labels : Multiplicative (HyperbolicSpace d) ≃* P),
      IsIrreducible ρ ∧ ρ.ker = P ∧
      ∀ g x, (labels (Multiplicative.ofAdd (ρ g x))).val =
        g * (labels (Multiplicative.ofAdd x)).val * g⁻¹ := by
  let P := (projectivePauli s).subgroupOf (sectorImage u)
  let Q := canonicalLabelQuotient s u hn
  let σ := labelRepresentation Q
  obtain ⟨f,hf,hK,hReal⟩ := exists_actual_label_projection s u h hn
  let ρ := σ.comp f
  let labels : Label d ≃* P :=
    (MonoidHom.ofInjective (sectorPauli_injective s u h)).trans
      (MulEquiv.subgroupCongr (projectivePauli_subgroupOf_eq_pauliImage s u h).symm)
  let : IsIrreducible σ := hI
  refine ⟨ρ,labels,irreducible_comp_surjective σ f hf,?_,?_⟩
  · rw [← hK]
    ext g
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
    change σ (f g) = 1 ↔ f g = 1
    rw [← σ.map_one]
    have hσ : Function.Injective σ := by
      intro x y he
      apply Subtype.ext
      apply LinearEquiv.ext
      intro v
      exact DFunLike.congr_fun he v
    exact hσ.eq_iff
  · intro g x
    obtain ⟨w,rfl⟩ := (project.comp u).rangeRestrict_surjective g
    change sectorPauli s u h (labelAut (f (sectorProjection u w) : HyperbolicLinear d)
        (Multiplicative.ofAdd x)) =
      sectorProjection u w * sectorPauli s u h (Multiplicative.ofAdd x) *
        (sectorProjection u w)⁻¹
    rw [hReal w]
    exact (sectorPauli_conjugation s u h (canonicalLabelProjection s u hn)
      (canonicalLabelProjection_realizes s u hn) w (Multiplicative.ofAdd x)).symm


/-- The actual irreducible quotient kills the image of every normal
2-subgroup, identifying the represented Paulis with the 2-core. -/
theorem projectivePauli_subgroupOf_eq_twoCore
    (s : System (Label d) ι) (u : Γ →* MatUnit ι)
    (h : ∀ p, labelProjective s p ∈ sectorImage u)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hI : IsIrreducible (labelRepresentation (canonicalLabelQuotient s u hn))) :
    (projectivePauli s).subgroupOf (sectorImage u) = pCore 2 (sectorImage u) := by
  let P := (projectivePauli s).subgroupOf (sectorImage u)
  let Q := canonicalLabelQuotient s u hn
  let σ := labelRepresentation Q
  let : IsIrreducible σ := hI
  let : P.Normal := projectivePauli_subgroupOf_normal s u h hn
  obtain ⟨f,hf,hker,_⟩ := exists_actual_label_projection s u h hn
  have hσ : Function.Injective σ := by
    intro x y he
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    exact DFunLike.congr_fun he v
  let N := pCore 2 (sectorImage u)
  let : (N.map f).Normal := Subgroup.Normal.map inferInstance f hf
  have hMap : N.map f = ⊥ :=
    normal_p_subgroup_eq_bot σ hσ _ ((pCore_isPGroup 2 (sectorImage u)).map f)
  have hle : N ≤ f.ker := (Subgroup.map_eq_bot_iff _).mp hMap
  rw [hker] at hle
  exact le_antisymm (normal_p_subgroup_le_pCore P (projectivePauli_subgroupOf_isPGroup s u h)) hle

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
