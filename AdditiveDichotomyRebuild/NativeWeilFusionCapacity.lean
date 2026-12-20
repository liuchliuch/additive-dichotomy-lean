import AdditiveDichotomyRebuild.NativeFusionVisibilityCharacter

/-! The two disjoint physical blocks act through a single projective
multiplicity representation. Each block remains visible there. -/
namespace AdditiveDichotomyRebuild.NativeWeilFusionCapacity

open Representation Representation.IntertwiningMap NativeFusionVisibility
open scoped TensorProduct

noncomputable section

variable {L F : Type*} [Group L] [Group F]
variable {H U : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup U] [Module ℂ U]
variable {ρ : Representation ℂ L H} {τ : Representation ℂ L U}

/-- The single action placing its two group factors on the two tensor factors. -/
def twoBlockAction (η : F →* ρ.IntertwiningMap ρ) :
    F × F →* (ρ.tprod ρ).IntertwiningMap (ρ.tprod ρ) where
  toFun x := (η x.1).tensor (η x.2)
  map_one' := by
    change (η 1).tensor (η 1) = 1
    rw [η.map_one]
    apply IntertwiningMap.ext
    exact TensorProduct.ext' fun x y => rfl
  map_mul' a b := by
    change (η (a.1 * b.1)).tensor (η (a.2 * b.2)) =
      (η a.1).tensor (η a.2) * (η b.1).tensor (η b.2)
    rw [η.map_mul, η.map_mul]
    apply IntertwiningMap.ext
    exact TensorProduct.ext' fun x y => rfl

@[simp]
theorem twoBlockAction_left (η : F →* ρ.IntertwiningMap ρ) (a : F) :
    twoBlockAction η (a, 1) = firstFactorAction η ρ a := by
  change (η a).tensor (η 1) = (η a).tensor (IntertwiningMap.id ρ)
  rw [η.map_one]
  rfl

@[simp]
theorem twoBlockAction_right (η : F →* ρ.IntertwiningMap ρ) (a : F) :
    twoBlockAction η (1, a) = (η a).lTensor ρ := by
  change (η 1).tensor (η a) = (IntertwiningMap.id ρ).tensor (η a)
  rw [η.map_one]
  rfl

/-- Swapping the physical tensor factors also swaps their actions on
each individual gauge multiplicity. -/
theorem twoBlock_scalar_left_iff_right (η : F →* ρ.IntertwiningMap ρ) (a : F) (z : ℂ) :
    multiplicityAction (twoBlockAction η) τ (a, 1) = z • 1 ↔
    multiplicityAction (twoBlockAction η) τ (1, a) = z • 1 := by
  let s := (Representation.TensorProduct.comm ρ ρ).toIntertwiningMap
  have hs : Function.Injective s :=
    (Representation.TensorProduct.comm ρ ρ).toLinearEquiv.injective
  have hab : s.comp (twoBlockAction η (a, 1)) =
      (twoBlockAction η (1, a)).comp s := by
    rw [twoBlockAction_left, twoBlockAction_right]
    apply IntertwiningMap.ext
    exact TensorProduct.ext' fun x y => rfl
  have hba : s.comp (twoBlockAction η (1, a)) =
      (twoBlockAction η (a, 1)).comp s := by
    rw [twoBlockAction_left, twoBlockAction_right]
    apply IntertwiningMap.ext
    exact TensorProduct.ext' fun x y => rfl
  have transfer (x y : F × F)
      (hxy : s.comp (twoBlockAction η y) = (twoBlockAction η x).comp s)
      (he : multiplicityAction (twoBlockAction η) τ x = z • 1) :
      multiplicityAction (twoBlockAction η) τ y = z • 1 := by
    apply LinearMap.ext
    intro f
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    apply hs
    have hy := congrArg (fun k : (ρ.tprod ρ).IntertwiningMap (ρ.tprod ρ) => k (f v)) hxy
    have hx := congrArg
      (fun k : Module.End ℂ (τ.IntertwiningMap (ρ.tprod ρ)) => k (s.comp f) v) he
    change s (twoBlockAction η y (f v)) = s (z • f v)
    rw [map_smul s]
    exact hy.trans hx
  exact ⟨transfer (a, 1) (1, a) hba, transfer (1, a) (a, 1) hab⟩

/-- An actual occurring target multiplicity sees both disjoint copies of
the nontrivial perfect action, including the trivial target type. -/
theorem two_block_visibility [Finite L] [Group.IsPerfect F] [τ.IsIrreducible]
    {Z : Subgroup L} {χ : Z →* ℂˣ} (hρ : HasCharacter Z χ ρ)
    (hcomplete : ContainsAll Z χ ρ) (η : Representation ℂ F H)
    (hcomm : ∀ a l, Commute (η a) (ρ l)) (hnt : ∃ a : F, η a ≠ 1)
    (g : τ.IntertwiningMap (ρ.tprod ρ)) (hg : g ≠ 0) :
    ∃ a : F, ∀ z : ℂ,
      multiplicityAction (twoBlockAction (commutingAction η hcomm)) τ (a, 1) ≠ z • 1 ∧
      multiplicityAction (twoBlockAction (commutingAction η hcomm)) τ (1, a) ≠ z • 1 := by
  let c := commutingAction η hcomm
  obtain ⟨a, ha⟩ := fusion_visibility hρ hcomplete η hcomm hnt 0 g hg
  refine ⟨a, fun z => ⟨?_, ?_⟩⟩
  · change multiplicityAction (twoBlockAction c) τ (a, 1) ≠ z • 1
    have he : twoBlockAction c (a, 1) = firstFactorAction c ρ a := twoBlockAction_left c a
    exact fun h => ha z (by
      change IntertwiningMap.llcomp τ _ _ (firstFactorAction c ρ a) = _
      exact (congrArg (IntertwiningMap.llcomp τ _ _) he).symm.trans h)
  · exact fun h => ha z (by
      have h' := (twoBlock_scalar_left_iff_right (τ := τ) c a z).mpr h
      change IntertwiningMap.llcomp τ _ _ (firstFactorAction c ρ a) = _
      exact (congrArg (IntertwiningMap.llcomp τ _ _) (twoBlockAction_left c a)).symm.trans h')

end

end AdditiveDichotomyRebuild.NativeWeilFusionCapacity
