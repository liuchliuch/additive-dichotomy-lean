import AdditiveDichotomyRebuild.NativeExtraspecialOperatorBasis
import AdditiveDichotomyRebuild.MultiplicityBellForms
import AdditiveDichotomyRebuild.SmallMomentIrreducibility
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.GroupTheory.Coset.Card

/-! The central character and center-quotient dimension of an actual faithful
irreducible unitary representation of a finite group of class at most two.
Schur scalarity, vanishing off the center, and the cardinality are conclusions. -/

namespace AdditiveDichotomyRebuild.NativeClassTwoOperatorSystemDimension

noncomputable section
open scoped BigOperators Matrix
open MultiplicityBellForms FiniteMomentCommutant SmallMomentIrreducibility
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {P ι : Type*} [Group P] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Fintype ι] in
private theorem scalar_matrix_injective :
    Function.Injective (fun c : ℂ => c • (1 : Matrix ι ι ℂ)) :=
  smul_left_injective ℂ (one_ne_zero : (1 : Matrix ι ι ℂ) ≠ 0)

omit [Fintype P] [DecidableEq P] in
/-- Schur's lemma produces the actual nonzero scalar of every central element. -/
theorem exists_centerScalar (ρ : P →* Matrix.unitaryGroup ι ℂ)
    [Representation.IsIrreducible (representation ρ)] (z : Subgroup.center P) :
    ∃ c : ℂˣ, (ρ z.val).val = (c : ℂ) • (1 : Matrix ι ι ℂ) := by
  obtain ⟨c,hc⟩ := commuting_eq_scalar ρ (ρ z.val).val (by
    intro g
    have h := (Subgroup.mem_center_iff.mp z.property g).symm
    simpa only [map_mul, Matrix.UnitaryGroup.mul_val] using
      congrArg (fun a : P => (ρ a).val) h)
  have hn : c ≠ 0 := by
    intro hz
    have hzero : (ρ z.val).val = 0 := by simpa [hz] using hc
    exact (Unitary.toUnits (ρ z.val)).ne_zero hzero
  exact ⟨Units.mk0 c hn,hc⟩

def centerScalarValue (ρ : P →* Matrix.unitaryGroup ι ℂ)
    [Representation.IsIrreducible (representation ρ)] (z : Subgroup.center P) : ℂˣ :=
  Classical.choose (exists_centerScalar ρ z)

omit [Fintype P] [DecidableEq P] in
theorem centerScalarValue_spec (ρ : P →* Matrix.unitaryGroup ι ℂ)
    [Representation.IsIrreducible (representation ρ)] (z : Subgroup.center P) :
    (ρ z.val).val = (centerScalarValue ρ z : ℂ) • (1 : Matrix ι ι ℂ) :=
  Classical.choose_spec (exists_centerScalar ρ z)

/-- The central scalar is a genuine multiplicative character with values in units. -/
def centerScalar (ρ : P →* Matrix.unitaryGroup ι ℂ)
    [Representation.IsIrreducible (representation ρ)] : Subgroup.center P →* ℂˣ where
  toFun z := centerScalarValue ρ z
  map_one' := by
    apply Units.ext
    apply scalar_matrix_injective (ι := ι)
    simpa using (centerScalarValue_spec ρ 1).symm
  map_mul' z w := by
    apply Units.ext
    apply scalar_matrix_injective (ι := ι)
    dsimp only
    rw [← centerScalarValue_spec ρ (z*w)]
    change (ρ (z.val*w.val)).val = _
    rw [map_mul, Matrix.UnitaryGroup.mul_val, centerScalarValue_spec ρ z,
      centerScalarValue_spec ρ w]
    simp [smul_smul, mul_comm]

omit [Fintype P] [DecidableEq P] in
theorem centerScalar_spec (ρ : P →* Matrix.unitaryGroup ι ℂ)
    [Representation.IsIrreducible (representation ρ)] (z : Subgroup.center P) :
    (ρ z.val).val = (centerScalar ρ z : ℂ) • (1 : Matrix ι ι ℂ) :=
  Classical.choose_spec (exists_centerScalar ρ z)

omit [Fintype P] [DecidableEq P] in
theorem centerScalar_injective (ρ : P →* Matrix.unitaryGroup ι ℂ)
    [Representation.IsIrreducible (representation ρ)] (hf : Function.Injective ρ) :
    Function.Injective (centerScalar ρ) := by
  intro z w h
  apply Subtype.ext
  apply hf
  apply Subtype.ext
  rw [centerScalar_spec, centerScalar_spec, h]

omit [DecidableEq P] in
theorem centerScalar_norm (ρ : P →* Matrix.unitaryGroup ι ℂ)
    [Representation.IsIrreducible (representation ρ)] (z : Subgroup.center P) :
    ‖(centerScalar ρ z : ℂ)‖ = 1 := by
  exact ((Units.coeHom ℂ).comp (centerScalar ρ) |>.isOfFinOrder
    (isOfFinOrder_of_finite z)).norm_eq_one

omit [Fintype P] [DecidableEq P] in
/-- Noncentral elements are conjugated to a distinct scalar multiple because
their commutators are central and the represented group is faithful. -/
theorem trace_eq_zero_of_not_mem_center (ρ : P →* Matrix.unitaryGroup ι ℂ)
    [Representation.IsIrreducible (representation ρ)] (hf : Function.Injective ρ)
    (hclass2 : ∀ a b : P, a*b*a⁻¹*b⁻¹ ∈ Subgroup.center P)
    {a : P} (ha : a ∉ Subgroup.center P) : Matrix.trace (ρ a).val = 0 := by
  classical
  obtain ⟨b,hb⟩ : ∃ b : P, b*a ≠ a*b := by
    simpa only [Subgroup.mem_center_iff, not_forall] using ha
  let z : Subgroup.center P := ⟨b*a*b⁻¹*a⁻¹,hclass2 b a⟩
  have hz : z ≠ 1 := by
    intro h
    have he : b*a*b⁻¹*a⁻¹ = 1 := congrArg Subtype.val h
    have he' : b*a*b⁻¹ = a := mul_inv_eq_one.mp he
    apply hb
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using
      congrArg (fun x : P => x*b) he'
  have hc : (centerScalar ρ z : ℂ) ≠ 1 := by
    intro h
    apply hz
    apply centerScalar_injective ρ hf
    apply Units.ext
    simpa using h
  apply NativeExtraspecialOperatorBasis.trace_zero_of_scalar_conjugation
    (Unitary.toUnits (ρ b)) (ρ a).val (centerScalar ρ z : ℂ) hc
  change (ρ b).val * (ρ a).val * ((ρ b)⁻¹).val = _
  rw [← map_inv, ← Matrix.UnitaryGroup.mul_val, ← map_mul,
    ← Matrix.UnitaryGroup.mul_val, ← map_mul]
  have he : b*a*b⁻¹ = z.val*a := by dsimp [z]; group
  rw [he, map_mul, Matrix.UnitaryGroup.mul_val, centerScalar_spec]
  simp

omit [DecidableEq P] in
theorem trace_norm_sq_center (ρ : P →* Matrix.unitaryGroup ι ℂ)
    [Representation.IsIrreducible (representation ρ)] (z : Subgroup.center P) :
    ‖Matrix.trace (ρ z.val).val‖ ^ 2 = (Fintype.card ι : ℝ)^2 := by
  rw [centerScalar_spec, Matrix.trace_smul, Matrix.trace_one]
  simp only [smul_eq_mul, norm_mul, centerScalar_norm, one_mul,
    Complex.norm_natCast]

/-- The literal second moment counts only the center, with value d² on it. -/
theorem secondMoment_eq_center_ratio (ρ : P →* Matrix.unitaryGroup ι ℂ)
    [Representation.IsIrreducible (representation ρ)] (hf : Function.Injective ρ)
    (hclass2 : ∀ a b : P, a*b*a⁻¹*b⁻¹ ∈ Subgroup.center P) :
    secondMoment (Unitary.toUnits.comp ρ) =
      (Fintype.card (Subgroup.center P) : ℝ) * (Fintype.card ι : ℝ)^2 /
        Fintype.card P := by
  classical
  have hsetcard : Nat.card (Subgroup.center P : Set P) = Nat.card (Subgroup.center P) := by
    exact Nat.card_congr
      { toFun := fun z => ⟨z.val,z.property⟩
        invFun := fun z => ⟨z.val,z.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hs : (∑ a : P, ‖Matrix.trace (ρ a).val‖^2) =
      (Fintype.card (Subgroup.center P) : ℝ) * (Fintype.card ι : ℝ)^2 := by
    simp only [Fintype.card_eq_nat_card]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_eq_nat_card, hsetcard] using
      Finset.sum_congr_set (Subgroup.center P : Set P)
      (fun a => ‖Matrix.trace (ρ a).val‖^2) (fun _ => (Fintype.card ι : ℝ)^2)
      (fun a ha => trace_norm_sq_center ρ ⟨a,ha⟩)
      (fun a ha => by rw [trace_eq_zero_of_not_mem_center ρ hf hclass2 ha]; simp)
  change (∑ a : P, ‖Matrix.trace (ρ a).val‖^2) / (Fintype.card P : ℝ) = _
  rw [hs]

/-- Actual finite irreducibility and literal class two force the number of
central cosets to equal the dimension of the entire matrix algebra. -/
theorem quotient_center_card_eq_sq (ρ : P →* Matrix.unitaryGroup ι ℂ)
    [Representation.IsIrreducible (representation ρ)] (hf : Function.Injective ρ)
    (hclass2 : ∀ a b : P, a*b*a⁻¹*b⁻¹ ∈ Subgroup.center P) :
    Fintype.card (P ⧸ Subgroup.center P) = Fintype.card ι ^ 2 := by
  classical
  have hirr : Representation.IsIrreducible
      (matrixRepresentation (Unitary.toUnits.comp ρ)) := inferInstanceAs
        (Representation.IsIrreducible (representation ρ))
  have hm := (isIrreducible_iff_secondMoment_eq_one (Unitary.toUnits.comp ρ)
    (fun g => (ρ g).property.1)).mp hirr
  rw [secondMoment_eq_center_ratio ρ hf hclass2] at hm
  have hp : (Fintype.card P : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : 0 < (Fintype.card (Subgroup.center P) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Subgroup.center P))
  have he : (Fintype.card (Subgroup.center P) : ℝ) * (Fintype.card ι : ℝ)^2 =
      Fintype.card P := (div_eq_one_iff_eq hp).mp hm
  have hcard : Fintype.card P = Fintype.card (P ⧸ Subgroup.center P) *
      Fintype.card (Subgroup.center P) := by
    simpa only [Nat.card_eq_fintype_card] using
      (Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center P))
  rw [hcard, Nat.cast_mul] at he
  have hreal : (Fintype.card (P ⧸ Subgroup.center P) : ℝ) =
      (Fintype.card ι : ℝ)^2 := by nlinarith
  exact_mod_cast hreal

end
end AdditiveDichotomyRebuild.NativeClassTwoOperatorSystemDimension
