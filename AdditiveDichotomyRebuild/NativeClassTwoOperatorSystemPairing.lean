import AdditiveDichotomyRebuild.NativeExtraspecialOperatorBasis
import Mathlib.GroupTheory.Commutator.Basic

/-! The actual central quotient and its scalar commutator pairing for a
class-two group.  The pairing descends in both variables and its radical
is proved trivial from faithfulness of the center character. -/
namespace AdditiveDichotomyRebuild.NativeClassTwoOperatorSystemPairing
open scoped commutatorElement
noncomputable section
set_option maxHeartbeats 1000000

variable {P : Type*} [Group P]

abbrev CentralQuotient (P : Type*) [Group P] := P ⧸ Subgroup.center P

/-- The commutator is an actual element of the original center. -/
def centralCommutator (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P) (a b : P) :
    Subgroup.center P := ⟨⁅a,b⁆,hc a b⟩

private theorem commutator_mul_left
    (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P) (a b c : P) :
    ⁅a*b,c⁆ = ⁅a,c⁆ * ⁅b,c⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul,
    Subgroup.mem_center_iff.mp (hc b c) a]
  simp only [mul_assoc, mul_inv_cancel_left]
  exact Subgroup.mem_center_iff.mp (hc b c) ⁅a,c⁆ |>.symm

private theorem commutator_mul_right
    (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P) (a b c : P) :
    ⁅a,b*c⁆ = ⁅a,b⁆ * ⁅a,c⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj]
  calc
    ⁅a,b⁆ * b * ⁅a,c⁆ * b⁻¹ = ⁅a,b⁆ * (b * ⁅a,c⁆) * b⁻¹ := by group
    _ = ⁅a,b⁆ * (⁅a,c⁆ * b) * b⁻¹ := by
      rw [Subgroup.mem_center_iff.mp (hc a c) b]
    _ = _ := by group

/-- Orientation matches conjugation: the second input conjugates the first. -/
def rawPairing (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P)
    (χ : Subgroup.center P →* ℂˣ) : P →* (P →* ℂˣ) where
  toFun a := {
    toFun b := χ (centralCommutator hc b a)
    map_one' := by
      change χ (centralCommutator hc 1 a) = 1
      convert χ.map_one using 1
      congr 1
      apply Subtype.ext
      simp [centralCommutator]
    map_mul' b c := by
      rw [← χ.map_mul]
      congr 1
      apply Subtype.ext
      exact commutator_mul_left hc b c a }
  map_one' := by
    apply MonoidHom.ext
    intro b
    change χ (centralCommutator hc b 1) = 1
    convert χ.map_one using 1
    congr 1
    apply Subtype.ext
    simp [centralCommutator]
  map_mul' a b := by
    apply MonoidHom.ext
    intro c
    change χ (centralCommutator hc c (a*b)) =
      χ (centralCommutator hc c a) * χ (centralCommutator hc c b)
    rw [← χ.map_mul]
    congr 1
    apply Subtype.ext
    exact commutator_mul_right hc c a b

private theorem center_le_rawPairing_ker
    (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P)
    (χ : Subgroup.center P →* ℂˣ) (a : P) :
    Subgroup.center P ≤ (rawPairing hc χ a).ker := by
  intro b hb
  change χ (centralCommutator hc b a) = 1
  convert χ.map_one using 1
  congr 1
  apply Subtype.ext
  exact commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp hb a).symm

/-- Descend the second variable through the actual quotient by the center. -/
def innerPairing (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P)
    (χ : Subgroup.center P →* ℂˣ) : P →* (CentralQuotient P →* ℂˣ) where
  toFun a := QuotientGroup.lift (Subgroup.center P) (rawPairing hc χ a)
    (center_le_rawPairing_ker hc χ a)
  map_one' := by
    apply MonoidHom.ext
    intro b
    induction b using QuotientGroup.induction_on with | H b =>
      change rawPairing hc χ 1 b = 1
      simp
  map_mul' a b := by
    apply MonoidHom.ext
    intro c
    induction c using QuotientGroup.induction_on with | H c =>
      change rawPairing hc χ (a*b) c = rawPairing hc χ a c * rawPairing hc χ b c
      simp

private theorem center_le_innerPairing_ker
    (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P)
    (χ : Subgroup.center P →* ℂˣ) :
    Subgroup.center P ≤ (innerPairing hc χ).ker := by
  intro a ha
  apply MonoidHom.ext
  intro b
  induction b using QuotientGroup.induction_on with | H b =>
    change χ (centralCommutator hc b a) = 1
    convert χ.map_one using 1
    congr 1
    apply Subtype.ext
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp ha b)

/-- The canonical scalar commutator pairing on P/Z(P). -/
def pairing (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P)
    (χ : Subgroup.center P →* ℂˣ) :
    CentralQuotient P →* (CentralQuotient P →* ℂˣ) :=
  QuotientGroup.lift (Subgroup.center P) (innerPairing hc χ)
    (center_le_innerPairing_ker hc χ)

@[simp] theorem pairing_mk_mk
    (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P)
    (χ : Subgroup.center P →* ℂˣ) (a b : P) :
    pairing hc χ (QuotientGroup.mk a) (QuotientGroup.mk b) =
      χ (centralCommutator hc b a) := rfl

/-- Faithfulness of the central character proves nondegeneracy; it is not
an additional hypothesis about a prescribed abstract symplectic form. -/
theorem pairing_injective
    (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P)
    (χ : Subgroup.center P →* ℂˣ) (hi : Function.Injective χ) :
    Function.Injective (pairing hc χ) := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  induction a using QuotientGroup.induction_on with | H a =>
    apply (QuotientGroup.eq_one_iff a).mpr
    rw [Subgroup.mem_center_iff]
    intro b
    have he := DFunLike.congr_fun ha (QuotientGroup.mk b)
    change χ (centralCommutator hc b a) = 1 at he
    have hz : centralCommutator hc b a = 1 := hi (he.trans χ.map_one.symm)
    exact commutatorElement_eq_one_iff_mul_comm.mp (congrArg Subtype.val hz)

/-- The actual central quotient is commutative under the literal class-two relation. -/
@[instance_reducible] def quotientCommGroup (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P) :
    CommGroup (CentralQuotient P) :=
  { (inferInstance : Group (CentralQuotient P)) with
    mul_comm := by
      intro a b
      induction a using QuotientGroup.induction_on with | H a =>
        induction b using QuotientGroup.induction_on with | H b =>
          apply commutatorElement_eq_one_iff_mul_comm.mp
          change ⁅QuotientGroup.mk' (Subgroup.center P) a,
            QuotientGroup.mk' (Subgroup.center P) b⁆ = 1
          rw [← map_commutatorElement (QuotientGroup.mk' (Subgroup.center P))]
          exact (QuotientGroup.eq_one_iff _).mpr (hc a b) }

/-- Chosen actual lifts of each quotient element. -/
def representativeElement (q : CentralQuotient P) : P :=
  Classical.choose (QuotientGroup.mk'_surjective (Subgroup.center P) q)

@[simp] theorem representativeElement_spec (q : CentralQuotient P) :
    QuotientGroup.mk (representativeElement q) = q :=
  Classical.choose_spec (QuotientGroup.mk'_surjective (Subgroup.center P) q)

theorem pairing_representatives
    (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P)
    (χ : Subgroup.center P →* ℂˣ) (a b : CentralQuotient P) :
    pairing hc χ a b = χ (centralCommutator hc (representativeElement b)
      (representativeElement a)) := by
  conv_lhs => rw [← representativeElement_spec a,← representativeElement_spec b]
  rfl

end
end AdditiveDichotomyRebuild.NativeClassTwoOperatorSystemPairing
