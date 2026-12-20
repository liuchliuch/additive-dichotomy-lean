import AdditiveDichotomyRebuild.NativeResidualAlmostSimple
import Mathlib.GroupTheory.Index

/-! The actual projective quotient modulo its simple socle embeds in the
outer automorphism group of that very same simple subgroup. -/
namespace AdditiveDichotomyRebuild.NativeResidualAlmostSimpleOuter
open NativeResidualAlmostSimple
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

abbrev Inner (H : Type*) [Group H] : Subgroup (MulAut H) :=
  (MulAut.conj : H →* MulAut H).range

instance innerNormal (H : Type*) [Group H] : (Inner H).Normal := by
  constructor
  intro a ha b
  obtain ⟨h,rfl⟩ := ha
  refine ⟨b h,?_⟩
  apply MulEquiv.ext
  intro x
  change b h * x * (b h)⁻¹ = b (h * b.symm x * h⁻¹)
  simp

abbrev Outer (H : Type*) [Group H] := MulAut H ⧸ Inner H

variable {Q : Type*} [Group Q] (A : AlmostSimpleData Q)
local instance : A.simpleSubgroup.Normal := A.minimalNormal.1

/-- Under the actual faithful conjugation map, the preimage of the actual
inner automorphisms is exactly the actual simple subgroup. -/
theorem conjugation_comap_inner :
    (Inner A.simpleSubgroup).comap (MulAut.conjNormal (H := A.simpleSubgroup)) =
      A.simpleSubgroup := by
  apply le_antisymm
  · intro q hq
    obtain ⟨t,ht⟩ := hq
    have he : MulAut.conjNormal (H := A.simpleSubgroup) t.val =
        MulAut.conjNormal (H := A.simpleSubgroup) q :=
      MulAut.conjNormal_val.trans ht
    have hval := A.conjugation_injective he
    exact hval ▸ t.property
  · intro q hq
    exact ⟨⟨q,hq⟩,MulAut.conjNormal_val.symm⟩

/-- Actual ambient conjugation followed by the actual outer quotient. -/
def outerConjugation : Q →* Outer A.simpleSubgroup :=
  (QuotientGroup.mk' (Inner A.simpleSubgroup)).comp
    (MulAut.conjNormal (H := A.simpleSubgroup))

theorem outerConjugation_ker : (outerConjugation A).ker = A.simpleSubgroup := by
  ext q
  change (QuotientGroup.mk' (Inner A.simpleSubgroup))
    (MulAut.conjNormal (H := A.simpleSubgroup) q) = 1 ↔ q ∈ A.simpleSubgroup
  exact (QuotientGroup.eq_one_iff (MulAut.conjNormal (H := A.simpleSubgroup) q)).trans
    (SetLike.ext_iff.mp (conjugation_comap_inner A) q)

/-- The actual quotient Q/T embeds in Out(T), with the map constructed
from conjugation rather than a supplied abstract quotient embedding. -/
def quotientOuterHom : Q ⧸ A.simpleSubgroup →* Outer A.simpleSubgroup :=
  (QuotientGroup.kerLift (outerConjugation A)).comp
    (QuotientGroup.quotientMulEquivOfEq (outerConjugation_ker A).symm).toMonoidHom

@[simp] theorem quotientOuterHom_mk (q : Q) :
    quotientOuterHom A (QuotientGroup.mk' A.simpleSubgroup q) =
      QuotientGroup.mk' (Inner A.simpleSubgroup)
        (MulAut.conjNormal (H := A.simpleSubgroup) q) := by
  change QuotientGroup.kerLift (outerConjugation A)
    (QuotientGroup.quotientMulEquivOfEq (outerConjugation_ker A).symm
      (QuotientGroup.mk q)) = _
  rw [QuotientGroup.quotientMulEquivOfEq_mk,QuotientGroup.kerLift_mk]
  rfl

theorem quotientOuterHom_injective : Function.Injective (quotientOuterHom A) :=
  (QuotientGroup.kerLift_injective (outerConjugation A)).comp
    (QuotientGroup.quotientMulEquivOfEq (outerConjugation_ker A).symm).injective

/-- The actual almost-simple index divides the order of the actual outer
automorphism group; finite simple classification formulas may now be
applied to this actual index. -/
theorem index_dvd_card_outer [Finite Q] :
    A.simpleSubgroup.index ∣ Nat.card (Outer A.simpleSubgroup) := by
  rw [Subgroup.index_eq_card]
  exact Subgroup.card_dvd_of_injective (quotientOuterHom A) (quotientOuterHom_injective A)
end
end AdditiveDichotomyRebuild.NativeResidualAlmostSimpleOuter
