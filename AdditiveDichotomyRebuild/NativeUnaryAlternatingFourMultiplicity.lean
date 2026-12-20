import AdditiveDichotomyRebuild.NativeUnaryAlternatingFourCharacter
import AdditiveDichotomyRebuild.NativeDihedralPhysicalCharacter

/-! The full physical multiplicity of the three-dimensional alternating
rotation type at the widths selected in the source. -/
namespace AdditiveDichotomyRebuild.NativeUnaryAlternatingFourCharacter

open GateSemantics FiniteCharacterAsymptotics FiniteCharacterMultiplicity
open NativeDihedralSocleExtraction Representation
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {L : Subgroup U2}

/-- The literal projectivization followed by its alternating-group identification. -/
abbrev alternatingFourLiftMap (e : projectiveImage L ≃* A4) : L →* A4 :=
  e.toMonoidHom.comp (projectiveMap L).rangeRestrict

/-- The three-dimensional rotation type on the actual finite lift. -/
abbrev alternatingFourLiftRepresentation (e : projectiveImage L ≃* A4) :
    Representation ℂ L Deleted := deletedRepresentation.comp (alternatingFourLiftMap e)

theorem alternating_four_lift_map_eq_one_iff (e : projectiveImage L ≃* A4) (a : L) :
    alternatingFourLiftMap e a = 1 ↔ a ∈ scalarKernel L := by
  change e ((projectiveMap L).rangeRestrict a) = 1 ↔ projectiveMap L a = 1
  rw [map_eq_one_iff _ e.injective]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

/-- On even physical widths, this projective type has the required literal
central character on the determinant-one lift. -/
theorem alternating_four_lift_allowed_at (e : projectiveImage L ≃* A4)
    (hdet : ∀ a : L, (matrix a.val).det = 1) {n : ℕ} (he : Even n) :
    AllowedAt (alternatingFourLiftRepresentation e) n := by
  intro a ha
  change deletedRepresentation (alternatingFourLiftMap e a) =
    scalarCoefficient a ^ n • LinearMap.id
  rw [(alternating_four_lift_map_eq_one_iff e a).mpr ha,map_one,
    scalar_coefficient_even_pow hdet ha he,one_smul] <;> rfl

variable [Fintype L]

/-- The actual rotation character has full physical multiplicity `2^(n−2)`
at every positive even width. The nonidentity projective terms all vanish. -/
theorem alternating_four_multiplicity_finrank (e : projectiveImage L ≃* A4)
    (hdet : ∀ a : L, (matrix a.val).det = 1) {n : ℕ} (hn : 0 < n) (he : Even n) :
    Module.finrank ℂ (multiplicitySpace (alternatingFourLiftRepresentation e) n) = 2^(n-2) := by
  classical
  let q := alternatingFourLiftMap e
  let τ := alternatingFourLiftRepresentation e
  have hAllowed : AllowedAt τ n := alternating_four_lift_allowed_at e hdet he
  have hScalar (a : L) (ha : a ∈ scalarKernel L) :
      τ.character a⁻¹ * Matrix.trace (matrix a.val)^n = (Module.finrank ℂ Deleted : ℂ) * 2^n := by
    rw [allowed_scalar_character_inv τ hAllowed ha]
    exact scalar_character_summand τ hAllowed ha
  have hNon (a : L) (ha : a ∉ scalarKernel L) :
      τ.character a⁻¹ * Matrix.trace (matrix a.val)^n = 0 := by
    have hq : q a ≠ 1 := fun h => ha ((alternating_four_lift_map_eq_one_iff e a).mp h)
    rcases order_cases (q a) with h | h | h
    · exact (hq (orderOf_eq_one_iff.mp h)).elim
    · have hq₂ : (q a)^2 = 1 :=
        (congrArg (fun k : ℕ => (q a)^k) h).symm.trans (pow_orderOf_eq_one (q a))
      have hLift : (projectiveMap L a)^2 = 1 := by
        have hker : a^2 ∈ scalarKernel L := (alternating_four_lift_map_eq_one_iff e (a^2)).mp (by
          change q (a^2) = 1
          rw [map_pow,hq₂])
        change projectiveMap L (a^2) = 1 at hker
        rwa [map_pow] at hker
      have hz := physical_character_of_projective_two hdet a hn ha hLift
      rw [physicalRepresentation_character] at hz
      rw [hz,mul_zero]
    · have hz : τ.character a⁻¹ = 0 := by
        change deletedRepresentation.character (q a⁻¹) = 0
        rw [map_inv,deleted_character_by_order,orderOf_inv,h] <;> norm_num
      rw [hz,zero_mul]
  have hSum : (∑ a ∈ Finset.univ.filter (fun a : L => a ∉ scalarKernel L),
      τ.character a⁻¹ * Matrix.trace (matrix a.val)^n) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    exact hNon a (Finset.mem_filter.mp ha).2
  have hCard : Nat.card (projectiveImage L) = 12 :=
    (Nat.card_congr e.toEquiv).trans (alternatingGroup.card_of_card_eq_four (by simp))
  have hAverage := weightedAverage_eq_leading_add_remainder (fun a => τ.character a⁻¹)
    (Module.finrank ℂ Deleted) n hScalar
  rw [hSum,hCard,finrank_deleted,mul_zero,add_zero] at hAverage
  change inverseCharacterAverage τ n = _ at hAverage
  rw [inverseCharacterAverage_eq_multiplicity] at hAverage
  have hge : 2 ≤ n := by obtain ⟨j,hj⟩ := he; omega
  have hpower : ((3 : ℂ)/12) * 2^n = ((2^(n-2) : ℕ) : ℂ) := by
    calc
      _ = ((3 : ℂ)/12) * 2^(2+(n-2)) := by rw [show 2+(n-2)=n by omega]
      _ = (2 : ℂ)^(n-2) := by rw [pow_add] <;> ring
      _ = _ := by norm_cast
  exact_mod_cast hAverage.trans hpower

/-- The exact width selection of the alternating row in the source. -/
theorem alternating_four_selected_width (e : projectiveImage L ≃* A4)
    (hdet : ∀ a : L, (matrix a.val).det = 1) {n : ℕ} (hn : 0 < n) (hd : 12 ∣ n) :
    AllowedAt (alternatingFourLiftRepresentation e) n ∧
      Module.finrank ℂ (multiplicitySpace (alternatingFourLiftRepresentation e) n) = 2^(n-2) := by
  have he : Even n := even_iff_two_dvd.mpr ((show 2 ∣ 12 by decide).trans hd)
  exact ⟨alternating_four_lift_allowed_at e hdet he,alternating_four_multiplicity_finrank e hdet hn he⟩

end
end AdditiveDichotomyRebuild.NativeUnaryAlternatingFourCharacter
