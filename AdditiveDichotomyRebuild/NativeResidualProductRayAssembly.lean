import AdditiveDichotomyRebuild.NativeFiniteTowerStructuralAssembly
import AdditiveDichotomyRebuild.NativeCyclicThreeResidualExclusion
import AdditiveDichotomyRebuild.NativeProductRayDihedralExclusion
import AdditiveDichotomyRebuild.NativeProductRayAlternatingFourExclusion

/-! The six actual residual groups use the same numerical criterion on
the allowed representations of the original unary lift. -/
namespace AdditiveDichotomyRebuild.NativeResidualProductRayAssembly

open GateSemantics ProjectiveTower TensorSquareReduction UnarySymmetryGroups
open UnaryCharacterExactification HomogeneousRayReflection
open NativeFiniteTowerStructuralAssembly NativeResidualOrderFromMomentDegrees
open NativeCyclicThreeCubeCharacter NativeProductRayDihedral NativeProductRayAlternatingFour
open NativeUnaryBootstrapAssembly FiniteCharacterAsymptotics NativeResidualCharacterTrace
open SparseDegreeArithmetic Representation Filter
open scoped Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The uniform numerical restriction on individual scalar-allowed
bulk multiplicities, at the actual physical widths. -/
def ResidualBulkNumeric (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (he : HasExactUnaryCharacters G)
    (κ : ℝ) (P : Finset ℕ) (B : ℝ) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ (characterLift G hf hm) V) [IsIrreducible τ],
    ∀ᶠ n : ℕ in atTop, AllowedAt τ n →
      NumericDegreeAlternatives P B (Module.finrank ℂ
        (IntertwiningMap τ ((sourceHypotheses G hf hm he).liftBulk κ n).toRepresentation))

private theorem pullback_bulk_numeric (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (he : HasExactUnaryCharacters G)
    (κ : ℝ) (P : Finset ℕ) (B : ℝ) (hN : ResidualBulkNumeric G hf hm he κ P B)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ (characterLift G hf hm) V) [IsIrreducible τ]
    (r s : ℕ) (hs : 0 < s) :
    ∀ᶠ k : ℕ in atTop, AllowedAt τ (r+s*k) →
      NumericDegreeAlternatives P B (Module.finrank ℂ
        (IntertwiningMap τ ((sourceHypotheses G hf hm he).liftBulk κ (r+s*k)).toRepresentation)) :=
  (progression_tendsto r hs).eventually (hN τ)

private theorem pullback_bulk_numeric_zero (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (he : HasExactUnaryCharacters G)
    (κ : ℝ) (P : Finset ℕ) (B : ℝ) (hN : ResidualBulkNumeric G hf hm he κ P B)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ (characterLift G hf hm) V) [IsIrreducible τ]
    (s : ℕ) (hs : 0 < s) :
    ∀ᶠ k : ℕ in atTop, AllowedAt τ (s*k) →
      NumericDegreeAlternatives P B (Module.finrank ℂ
        (IntertwiningMap τ ((sourceHypotheses G hf hm he).liftBulk κ (s*k)).toRepresentation)) := by
  filter_upwards [pullback_bulk_numeric G hf hm he κ P B hN τ 0 s hs] with k hk
  exact (congrArg (fun n : ℕ => AllowedAt τ n →
    NumericDegreeAlternatives P B (Module.finrank ℂ
      (IntertwiningMap τ ((sourceHypotheses G hf hm he).liftBulk κ n).toRepresentation)))
    (Nat.zero_add (s*k))).mp hk

/-- The common numerical theorem supplies the exact two residual
invariants for the original tower. -/
theorem residual_invariants_of_bulk_numeric (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (he : HasExactUnaryCharacters G)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ2 : κ < Real.log 2)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (B : ℝ)
    (hN : ResidualBulkNumeric G hf hm he κ P B) :
    homogeneousRaySet G = ∅ ∧ (∀ g : K G, orderOf g ≤ 3) := by
  let L := characterLift G hf hm
  let τ := Representation.trivial ℂ L ℂ
  letI : IsIrreducible τ := isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)
  have hL : 0 < Fintype.card L := Fintype.card_pos
  have h₂L : 0 < 2*Fintype.card L := Nat.mul_pos (by decide) hL
  have h₂ := pullback_bulk_numeric_zero G hf hm he κ P B hN τ (2*Fintype.card L) h₂L
  have horder : ∀ g : K G, orderOf g ≤ 3 := by
    apply exact_unary_order_le_three_of_trivial_multiplicity_degrees G hf hm he κ hκ0 hκ2 P hP B
    filter_upwards [h₂] with k hk
    apply hk
    convert NativeProductRayDeficit.trivial_allowedAt_card_mul L (2*k) using 1
    ac_rfl
  refine ⟨?_,horder⟩
  have heven (hexp : ∀ g : K G, g^2 = 1) : homogeneousRaySet G = ∅ := by
    apply no_product_ray_of_exact_unary_exponent_two G hf hm he hexp κ hκ0 hκ2 P hP B
    have hb := pullback_bulk_numeric_zero G hf hm he κ P B hN τ (Fintype.card L) hL
    filter_upwards [hb] with k hk
    exact hk (NativeProductRayDeficit.trivial_allowedAt_card_mul L k)
  rcases residual_exact_unary_group_models G hf hm horder with hc | hModel | hModel | hModel | hModel | hModel
  · apply heven
    letI := (Nat.card_eq_one_iff_unique.mp hc).1
    intro g
    exact Subsingleton.elim _ _
  · obtain ⟨e⟩ := hModel
    apply heven
    intro g
    apply e.injective
    rw [map_pow,map_one]
    exact (show ∀ x : Multiplicative (ZMod 2), x^2 = 1 by decide) (e g)
  · obtain ⟨e⟩ := hModel
    have h₃ : Nat.card (K G) = 3 := (Nat.card_congr e.toEquiv).trans (by simp)
    let hC : Nat.card (projectiveImage L) = 3 :=
      (characterLift_projective_card G hf hm he).trans h₃
    let τ₃ := cubeRepresentation hC
    letI : IsIrreducible τ₃ := isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)
    apply no_product_ray_of_cyclic_three_of_degrees G hf hm he h₃ κ hκ0 hκ2 P hP B
    have h₃N := pullback_bulk_numeric G hf hm he κ P B hN τ₃ 3 (2*Fintype.card L) h₂L
    filter_upwards [h₃N] with k hk
    exact hk (cubeRepresentation_allowed hC k)
  · obtain ⟨e⟩ := hModel
    apply heven
    intro g
    apply e.injective
    rw [map_pow,map_one]
    exact (show ∀ x : Multiplicative (ZMod 2 × ZMod 2), x^2 = 1 by decide) (e g)
  · obtain ⟨e⟩ := hModel
    apply no_product_ray_of_dihedral_of_degrees G hf hm he e κ hκ0 hκ2 P hP B
    dsimp only
    intro χ
    let τχ := NativeProductRayDeficit.unaryCharacterRepresentation χ
    letI : IsIrreducible τχ := isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)
    exact pullback_bulk_numeric G hf hm he κ P B hN τχ 3 (Fintype.card L) hL
  · obtain ⟨e⟩ := hModel
    apply no_product_ray_of_alternating_four_of_degrees G hf hm he e κ hκ0 hκ2 P hP B
    let es := nativeAlternatingFourProjectiveEquiv G hf hm he e
    let τ₄ := NativeUnaryAlternatingFourCharacter.alternatingFourLiftRepresentation es
    letI : IsIrreducible τ₄ := alternatingFourLiftRepresentation_irreducible es
    exact pullback_bulk_numeric_zero G hf hm he κ P B hN τ₄ (Fintype.card L) hL

end
end AdditiveDichotomyRebuild.NativeResidualProductRayAssembly
