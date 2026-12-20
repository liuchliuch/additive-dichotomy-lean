import AdditiveDichotomyRebuild.NativeParityActualRankThree
import AdditiveDichotomyRebuild.NativePauliMomentOrbits

/-! Unit fourth moment makes the actual Pauli quotient transitive and
hence irreducible on its binary label space. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeExtraspecialOperatorBasis
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace Representation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {d : ℕ} {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ] [Fintype Γ]

private def labelAutHom : HyperbolicLinear d →* MulAut (Label d) where
  toFun := labelAut
  map_one' := MulEquiv.ext fun _ => rfl
  map_mul' _ _ := MulEquiv.ext fun _ => rfl

omit [Fintype Γ] in
private theorem realizes_labelAutHom
    (s : System (Label d) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (g : Γ) :
    RealizesAction s (u g) ((labelAutHom.comp (canonicalLabelAction s u hn)) g) := by
  rw [MonoidHom.comp_apply]
  exact canonicalLabelProjection_realizes s u hn g

private theorem labelAutHom_toAdd (A : HyperbolicLinear d) (x : HyperbolicSpace d) :
    (labelAutHom A (Multiplicative.ofAdd x)).toAdd = A x := rfl

theorem canonical_nonzero_transitive_of_moment_two
    (s : System (Label d) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 2)
    (x y : HyperbolicSpace d) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ q : canonicalLabelQuotient s u hn, q.val x = y := by
  let p : Label d := Multiplicative.ofAdd x
  let r : Label d := Multiplicative.ofAdd y
  have hp : p ≠ 1 := fun h => hx (congrArg (fun z : Label d => z.toAdd) h)
  have hr : r ≠ 1 := fun h => hy (congrArg (fun z : Label d => z.toAdd) h)
  obtain ⟨g,hg⟩ := NativePauliMomentOrbits.nonidentity_labels_transitive_of_moment_two
    s u (labelAutHom.comp (canonicalLabelAction s u hn)) (realizes_labelAutHom s u hn)
    hU hm p r hp hr
  have h := congrArg (fun z : Label d => z.toAdd) hg
  rw [MonoidHom.comp_apply, labelAutHom_toAdd] at h
  exact ⟨canonicalLabelProjection s u hn g,h⟩

theorem canonicalLabel_irr_of_moment_two (hd : 0 < d)
    (s : System (Label d) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 2) :
    IsIrreducible (labelRepresentation (canonicalLabelQuotient s u hn)) := by
  classical
  let x : HyperbolicSpace d := (Pi.single (⟨0,hd⟩ : Fin d) 1,0)
  have hx : x ≠ 0 := by
    intro h
    have he := congrArg (fun y : HyperbolicSpace d => y.1 ⟨0,hd⟩) h
    simp [x] at he
  have hne : (⊥ : Subrepresentation (labelRepresentation (canonicalLabelQuotient s u hn))) ≠ ⊤ := by
    intro h
    have hxt : x ∈ (⊤ : Subrepresentation (labelRepresentation (canonicalLabelQuotient s u hn))) := trivial
    exact hx (show x ∈ (⊥ : Subrepresentation (labelRepresentation (canonicalLabelQuotient s u hn))) from h.symm ▸ hxt)
  refine { exists_pair_ne := ⟨⊥,⊤,hne⟩, eq_bot_or_eq_top := ?_ }
  intro W
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  apply top_unique
  obtain ⟨w,hw,hwne⟩ : ∃ w, w ∈ W ∧ w ≠ 0 := by
    by_contra! h
    exact hW (le_bot_iff.mp (fun x hx => h x hx))
  intro y _
  by_cases hy : y = 0
  · exact hy.symm ▸ W.toSubmodule.zero_mem
  obtain ⟨q,rfl⟩ := canonical_nonzero_transitive_of_moment_two s u hn hU hm w y hwne hy
  exact W.apply_mem_toSubmodule q hw

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
