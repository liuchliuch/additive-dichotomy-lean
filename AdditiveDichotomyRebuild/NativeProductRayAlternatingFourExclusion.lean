import AdditiveDichotomyRebuild.NativeProductRayAlternatingFourStabilizer
import AdditiveDichotomyRebuild.NativeUnaryAlternatingFourMultiplicity
import AdditiveDichotomyRebuild.NativeResidualOrderFromMomentDegrees
import AdditiveDichotomyRebuild.SmallMomentIrreducibility

/-! The A₄ row of the residual product-ray argument uses the same
literal three-dimensional representation for the degree and deficit. -/
namespace AdditiveDichotomyRebuild.NativeProductRayAlternatingFour

open GateSemantics ProjectiveTower TensorSquareReduction HomogeneousRayReflection
open FiniteCharacterAsymptotics FiniteCharacterMultiplicity FiniteMomentCommutant
open NativeUnaryAlternatingFourCharacter NativeUnaryBootstrapAssembly
open NativeResidualOrderFromMomentDegrees SparseDegreeArithmetic Representation Filter
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem a4_involution_count :
    ((Finset.univ : Finset A4).filter (fun g => g ≠ 1 ∧ g^2 = 1)).card = 3 := by decide

private theorem a4_card : Nat.card A4 = 12 :=
  alternatingGroup.card_of_card_eq_four (by simp)

private theorem deleted_sum_character_square :
    (∑ g : A4, deletedRepresentation.character g * deletedRepresentation.character g⁻¹) = 12 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hterm (g : A4) :
      deletedRepresentation.character g * deletedRepresentation.character g⁻¹ =
        (if g = 1 then (9:ℂ) else 0) + (if g ≠ 1 ∧ g^2=1 then 1 else 0) := by
    rw [deleted_character_by_order,deleted_character_by_order,orderOf_inv]
    by_cases h : g = 1
    · subst g
      norm_num
    have h1 : orderOf g ≠ 1 := fun he => h (orderOf_eq_one_iff.mp he)
    have h2 : orderOf g = 2 ↔ g^2=1 := by
      refine ⟨fun he => ?_,fun he => orderOf_eq_prime he h⟩
      exact (congrArg (fun k : ℕ => g^k) he).symm.trans (pow_orderOf_eq_one g)
    by_cases hq : g^2=1
    · norm_num [h,h1,h2.mpr hq,hq]
    · have h2' : orderOf g ≠ 2 := fun he => hq (h2.mp he)
      simp [h,h1,h2',hq]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have hCount : (∑ g : A4, if g ≠ 1 ∧ g^2=1 then (1:ℂ) else 0) = 3 := by
    rw [← Finset.sum_filter,Finset.sum_const,a4_involution_count]
    norm_num
  rw [hCount]
  norm_num [Finset.sum_ite_eq']

private theorem finrank_deleted_commutant : Module.finrank ℂ (commutant deletedRepresentation) = 1 := by
  let ρ := deletedRepresentation
  let : Invertible (Nat.card A4 : ℂ) := invertibleOfNonzero (by rw [a4_card]; norm_num)
  let e : commutant ρ ≃ₗ[ℂ] IntertwiningMap ρ ρ :=
    { toFun := fun A => ⟨A.val,(mem_commutant_iff ρ A.val).mp A.property⟩
      invFun := fun A => ⟨A.toLinearMap,(mem_commutant_iff ρ A.toLinearMap).mpr A.isIntertwining'⟩
      left_inv := by intro A; rfl
      right_inv := by intro A; cases A; rfl
      map_add' := by intro A B; rfl
      map_smul' := by intro c A; rfl }
  rw [e.finrank_eq]
  have h := card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  change (Nat.card A4 : ℂ)⁻¹ * (∑ g : A4, deletedRepresentation.character g *
    deletedRepresentation.character g⁻¹) =
      (Module.finrank ℂ (IntertwiningMap ρ ρ) : ℂ) at h
  rw [a4_card,deleted_sum_character_square] at h
  have hd : (Module.finrank ℂ (IntertwiningMap ρ ρ) : ℂ) = 1 :=
    h.symm.trans (by norm_num)
  exact_mod_cast hd

/-- The selected type is genuinely irreducible on the actual finite
unary lift, as witnessed by the norm-one deleted character. -/
theorem alternatingFourLiftRepresentation_irreducible {L : Subgroup U2} [Fintype L]
    (e : projectiveImage L ≃* A4) : IsIrreducible (alternatingFourLiftRepresentation e) := by
  let τ := alternatingFourLiftRepresentation e
  let q := alternatingFourLiftMap e
  let : Nontrivial Deleted := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [finrank_deleted]; decide)
  have hq : Function.Surjective q := e.surjective.comp (projectiveMap L).rangeRestrict_surjective
  have hcomm : commutant τ = commutant deletedRepresentation := by
    ext T
    rw [mem_commutant_iff,mem_commutant_iff]
    constructor
    · intro h g
      obtain ⟨a,rfl⟩ := hq g
      exact h a
    · exact fun h a => h (q a)
  apply SmallMomentIrreducibility.isIrreducible_of_finrank_commutant_eq_one τ
  rw [hcomm]
  exact finrank_deleted_commutant

private theorem twelve_dvd_lift_card {L : Subgroup U2} [Fintype L]
    (e : projectiveImage L ≃* A4) : 12 ∣ Fintype.card L := by
  have hcard : Nat.card (projectiveImage L) = 12 := (Nat.card_congr e.toEquiv).trans a4_card
  refine ⟨Nat.card (scalarKernel L),?_⟩
  rw [← Nat.card_eq_fintype_card,← scalar_card_mul_projective_card L,hcard,mul_comm]

/-- Identify the projective image of the actual lift with the supplied
literal alternating-group identification of the native unary group. -/
abbrev nativeAlternatingFourProjectiveEquiv
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (he : HasExactUnaryCharacters G)
    (e : UnarySymmetryGroups.K G ≃* A4) : projectiveImage (characterLift G hf hm) ≃* A4 :=
  (FiniteCharacterUnaryAdapter.projectiveImageEquivK G (NativeFiniteUnaryLift.lift G)
    (NativeFiniteUnaryLift.lift_projective_image_K he)).trans e

/-- The actual A₄ rotation sector excludes an original product ray once
its bulk degree satisfies the numerical alternatives on exponent widths. -/
theorem no_product_ray_of_alternating_four_of_degrees
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (he : HasExactUnaryCharacters G)
    (e : UnarySymmetryGroups.K G ≃* A4)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ2 : κ < Real.log 2)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (B : ℝ)
    (hnum :
      let L := characterLift G hf hm
      let τ := alternatingFourLiftRepresentation (nativeAlternatingFourProjectiveEquiv G hf hm he e)
      let source := sourceHypotheses G hf hm he
      ∀ᶠ k : ℕ in atTop, AllowedAt τ (Fintype.card L*k) →
        NumericDegreeAlternatives P B (Module.finrank ℂ (IntertwiningMap τ
          (source.liftBulk κ (Fintype.card L*k)).toRepresentation))) :
    homogeneousRaySet G = ∅ := by
  let L := characterLift G hf hm
  let es := nativeAlternatingFourProjectiveEquiv G hf hm he e
  let τ := alternatingFourLiftRepresentation es
  let : IsIrreducible τ := alternatingFourLiftRepresentation_irreducible es
  let source := sourceHypotheses G hf hm he
  have hcard : 0 < Fintype.card L := Fintype.card_pos
  have hdet (a : L) : (matrix a.val).det = 1 := a.property.1
  have hwidth (k : ℕ) : 12 ∣ Fintype.card L*k := dvd_mul_of_dvd_left (twelve_dvd_lift_card es) k
  refine no_product_ray_of_full_multiplicity_and_discarded_copy G hf hm he κ hκ0 hκ2
    τ P hP B 0 (Fintype.card L) hcard (1/4) 0 (by norm_num) le_rfl ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    let n := Fintype.card L*k
    have hn : 0 < n := Nat.mul_pos hcard (by omega)
    have hdiv := hwidth k
    have hn₂ : 2 ≤ n := by
      have h2 : 2 ∣ n := (show 2 ∣ 12 by decide).trans hdiv
      exact Nat.le_of_dvd hn h2
    have hD := (alternating_four_selected_width es hdet hn hdiv).2
    have hCalc : (Module.finrank ℂ (multiplicitySpace τ n) : ℝ) = (1/4)*2^n := by
      rw [hD,Nat.cast_pow,Nat.cast_ofNat]
      conv_rhs => rw [show n = 2+(n-2) by omega,pow_add]
      ring
    have hWidth : 0 + Fintype.card L*k = n := Nat.zero_add _
    apply (congrArg (fun j : ℕ =>
      (Module.finrank ℂ (multiplicitySpace τ j) : ℝ) = (1/4)*2^j + 0) hWidth).mpr
    simpa only [add_zero] using hCalc
  · intro v hv hvnorm
    simpa only [Nat.zero_add] using eventually_alternatingFour_discarded_pos G hf hm he es hv hvnorm κ hκ0.le
  · filter_upwards [hnum] with k hk
    apply (congrArg (fun j : ℕ => NumericDegreeAlternatives P B
      (Module.finrank ℂ (IntertwiningMap τ
        ((sourceHypotheses G hf hm he).liftBulk κ j).toRepresentation)))
      (Nat.zero_add (Fintype.card L*k))).mpr
    exact hk (alternating_four_lift_allowed_at es hdet
      (even_iff_two_dvd.mpr ((show 2 ∣ 12 by decide).trans (hwidth k))))

end
end AdditiveDichotomyRebuild.NativeProductRayAlternatingFour
