import AdditiveDichotomyRebuild.NativeUnaryAlternatingFourMultiplicity
import AdditiveDichotomyRebuild.NativeUnaryProjectiveRayAction
import AdditiveDichotomyRebuild.NativeProductRayDeficit

/-! The cyclic stabilizer of the actual projective ray fixes a vector
in the literal deleted A₄ module. -/
namespace AdditiveDichotomyRebuild.NativeProductRayAlternatingFour

open GateSemantics ProjectiveTower FiniteCharacterAsymptotics
open NativeProductRayDeficit NativeUnaryBootstrapAssembly
open NativeUnaryAlternatingFourCharacter NativeUnaryProjectiveRayAction
open FiniteCharacterUnaryAdapter HomogeneousRayReflection TensorSquareReduction
open Representation Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {L : Subgroup U2}

/-- The literal deleted module has a single nonzero vector fixed by
every lift element stabilizing the chosen unary ray. -/
theorem exists_fixed_deleted_of_ray [Finite L]
    (e : projectiveImage L ≃* A4) {v : UnaryState} (hv : v ≠ 0) :
    ∃ x : Deleted, x ≠ 0 ∧
      ∀ a : L, ∀ c : ℂ, (matrix a.val).mulVec v = c • v →
        alternatingFourLiftRepresentation e a x = x := by
  let P := (projectiveImage L).map unaryProjectiveEquiv.toMonoidHom
  let transport : projectiveImage L ≃* P := unaryProjectiveEquiv.subgroupMap _
  let : Finite (projectiveImage L) :=
    Finite.of_surjective (projectiveMap L).rangeRestrict (projectiveMap L).rangeRestrict_surjective
  let : Finite P := Finite.of_surjective transport transport.surjective
  let r : UnaryRay := Projectivization.mk ℂ v hv
  let T := MulAction.stabilizer P r
  let : IsCyclic T := unaryRay_stabilizer_isCyclic P r
  let q : T →* A4 := (transport.symm.trans e).toMonoidHom.comp T.subtype
  let C := q.range
  let : IsCyclic C := isCyclic_of_surjective q.rangeRestrict q.rangeRestrict_surjective
  obtain ⟨x,hx,hfix⟩ := exists_nonzero_fixed_of_cyclic C
  refine ⟨x,hx,fun a c hc => ?_⟩
  let b := transport ((projectiveMap L).rangeRestrict a)
  have hb : (b.val : UnarySymmetryGroups.PU2) =
      UnarySymmetryGroups.projectivize (unaryUnitaryEquiv a.val) := rfl
  have hbT : b ∈ T := by
    change (b.val : UnarySymmetryGroups.PU2) • r = r
    rw [hb]
    dsimp only [r]
    rw [smul_mk_unaryRay]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    refine ⟨c,?_⟩
    change c • v = unaryLinear (unaryUnitaryEquiv a.val) v
    rw [unaryLinear_apply,unaryUnitaryEquiv_matrix,hc]
  have hq : q ⟨b,hbT⟩ = alternatingFourLiftMap e a := by
    change e (transport.symm (transport ((projectiveMap L).rangeRestrict a))) =
      e ((projectiveMap L).rangeRestrict a)
    rw [transport.symm_apply_apply]
  exact hfix (alternatingFourLiftMap e a) ⟨⟨b,hbT⟩,hq⟩

/-- Weighted Reynolds averaging gives an actual discarded copy of the
tetrahedral rotation representation along exponent widths of the lift. -/
theorem eventually_alternatingFour_discarded_pos
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (he : HasExactUnaryCharacters G)
    (e : projectiveImage (characterLift G hf hm) ≃* A4)
    {v : UnaryState} (hv : CommonHomogeneousEigenray G v) (hvnorm : ‖WithLp.toLp 2 v‖ = 1)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    let L := characterLift G hf hm
    ∀ᶠ k : ℕ in atTop,
      0 < (sourceHypotheses G hf hm he).discardedMultiplicity κ
        (alternatingFourLiftRepresentation e) (Fintype.card L*k) := by
  obtain ⟨x,hx,hfix⟩ := exists_fixed_deleted_of_ray e hv.1
  exact eventually_discardedMultiplicity_pos_of_stabilizer_invariants
    G hf hm he hv hvnorm κ hκ (alternatingFourLiftRepresentation e) x hx hfix

end
end AdditiveDichotomyRebuild.NativeProductRayAlternatingFour
