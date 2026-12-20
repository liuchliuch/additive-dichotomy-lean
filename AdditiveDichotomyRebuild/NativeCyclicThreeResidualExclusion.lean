import AdditiveDichotomyRebuild.NativeCyclicThreeCubeCharacter
import AdditiveDichotomyRebuild.NativeResidualOrderFromMomentDegrees
import AdditiveDichotomyRebuild.NativeProductRayDeficit

/-! The actual cube character rules out residual projective order three
once numerical degrees are known for its canonical bulk on one odd progression. -/
namespace AdditiveDichotomyRebuild.NativeCyclicThreeCubeCharacter

open GateSemantics ProjectiveTower TensorSquareReduction
open FiniteCharacterAsymptotics FiniteCharacterMultiplicity
open NativeUnaryBootstrapAssembly NativeResidualOrderFromMomentDegrees NativeProductRayDeficit
open SparseDegreeArithmetic Representation Filter
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The representation from the exact trace sum is the one used by the
weighted Reynolds projection. -/
theorem cubeRepresentation_eq_unaryCharacterRepresentation
    {L : Subgroup FiniteCharacterAsymptotics.U2}
    (hcard : Nat.card (projectiveImage L) = 3) :
    cubeRepresentation hcard = unaryCharacterRepresentation (cubeCharacter hcard) := by
  apply MonoidHom.ext
  intro a
  change cubePhase a • (LinearMap.id : Module.End ℂ ℂ) =
    (cubeCharacter hcard a : ℂ) • 1
  rw [cubeCharacter_coe,Module.End.one_eq_id]

/-- For the weighted ray sum, the phase condition is needed only at
the first width. Every unary stabilizer has the prescribed cube phase. -/
theorem cubeCharacter_phase_at_three
    {L : Subgroup FiniteCharacterAsymptotics.U2} [Fintype L]
    (hcard : Nat.card (projectiveImage L) = 3)
    {v : UnaryState} (hv : v ≠ 0) (a : L) (c : ℂ)
    (he : (matrix a.val).mulVec v = c • v) :
    (cubeCharacter hcard a : ℂ) = c^3 := by
  simpa only [cubeCharacter_coe,cubeRepresentation_character,selectedWidth,mul_zero,add_zero]
    using selectedWidth_character_of_eigenvector hcard a hv he 0

/-- The actual residual group of order three is incompatible with
a product ray and the numerical degrees of its cube-character bulk. -/
theorem no_product_ray_of_cyclic_three_of_degrees
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (h₃ : Nat.card (UnarySymmetryGroups.K G) = 3)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ2 : κ < Real.log 2)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (B : ℝ)
    (hnum :
      let L := characterLift G hf hm
      let hC : Nat.card (projectiveImage L) = 3 :=
        (characterLift_projective_card G hf hm hexact).trans h₃
      ∀ᶠ k : ℕ in atTop, NumericDegreeAlternatives P B
        (Module.finrank ℂ (IntertwiningMap (cubeRepresentation hC)
          ((sourceHypotheses G hf hm hexact).liftBulk κ (selectedWidth L k)).toRepresentation))) :
    HomogeneousRayReflection.homogeneousRaySet G = ∅ := by
  let L := characterLift G hf hm
  have hC : Nat.card (projectiveImage L) = 3 :=
    (characterLift_projective_card G hf hm hexact).trans h₃
  have hdet (a : L) : (matrix a.val).det = 1 := a.property.1
  let τ := cubeRepresentation hC
  letI : IsIrreducible τ := isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)
  have hτ : τ = unaryCharacterRepresentation (cubeCharacter hC) :=
    cubeRepresentation_eq_unaryCharacterRepresentation hC
  have hstep : 0 < 2*Fintype.card L := Nat.mul_pos (by decide) Fintype.card_pos
  refine no_product_ray_of_full_multiplicity_and_discarded_copy G hf hm hexact κ hκ0 hκ2
    τ P hP B 3 (2*Fintype.card L) hstep (1/3) (-2/3)
    (by norm_num) (by norm_num) ?_ ?_ hnum
  · apply Filter.Eventually.of_forall
    intro k
    have hfull := cubeRepresentation_full_multiplicity_real hC hdet k
    change (Module.finrank ℂ (multiplicitySpace τ (selectedWidth L k)) : ℝ) =
      (1/3) * 2^(selectedWidth L k) + -2/3
    rw [hfull]
    ring
  · intro v hv hvnorm
    have hphase := cubeCharacter_phase_at_three hC hv.1
    have he := eventually_character_discardedMultiplicity_pos
      G hf hm hexact hv hvnorm κ hκ0.le (cubeCharacter hC) 3 hphase
    obtain ⟨N,hN⟩ := eventually_atTop.1 he
    refine eventually_atTop.2 ⟨N,fun k hk => ?_⟩
    have hmore := hN (2*k) (by omega)
    rw [← hτ] at hmore
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hmore

end
end AdditiveDichotomyRebuild.NativeCyclicThreeCubeCharacter
