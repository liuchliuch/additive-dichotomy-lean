import AdditiveDichotomyRebuild.NativeDihedralFixedFieldPrimes
import AdditiveDichotomyRebuild.NativeFiniteFittingSymplectic
import AdditiveDichotomyRebuild.NativeTensorAlgebraNormalizerRestriction
import AdditiveDichotomyRebuild.NativeClassTwoOperatorSystemDimension

/-! A noncentral normal p-subgroup of a literal finite moment-two
image forces both a p-power degree and a primitive scalar on a source
commutator. The conclusion applies to arbitrary sector dimensions. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open NativeFiniteFittingSymplectic NativeTensorAlgebraNormalizerRestriction
open NativeClassTwoOperatorSystemDimension NativeNormalAbelianScalars
open NativeNormalPRestrictionIsotypic NativeCharacteristicPCore
open ScalarCommutatorPrimeWitness PerfectProjectiveCentralizer FormConventionBridge
open Representation
open scoped commutatorElement

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {Γ ι : Type*} [Group Γ] [Fintype Γ] [Fintype ι] [DecidableEq ι]

/-- The finite faithful ordinary image supplies the p-group conditions.
Pulling back the actual commutator to the original group preserves its
primitive scalar action. -/
theorem momentTwo_noncentral_normal_pSubgroup
    (A : Γ →* Matrix.unitaryGroup ι ℂ) (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    {p : ℕ} [Fact p.Prime]
    (N : Subgroup A.range) [N.Normal] (hN : IsPGroup p N)
    (hn : ¬ N ≤ Subgroup.center A.range) :
    (∃ b : ℕ, Fintype.card ι = p ^ b) ∧
    ∃ z : ℂˣ, IsPrimitiveRoot (z : ℂ) p ∧ ∃ a : Γ, (A a).val = (z : ℂ) • 1 := by
  classical
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  let : Fintype N := Fintype.ofFinite N
  let ρ : A.range →* Matrix.unitaryGroup ι ℂ := A.range.subtype
  let R := ρ.comp N.subtype
  have hf : Function.Injective ρ := Subtype.val_injective
  have hR : Function.Injective R := hf.comp Subtype.val_injective
  have hmρ : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g => (ρ g).val)).symm.trans hm
  have hnab : ¬ IsMulCommutative N := fun h =>
    hn (moment_two_normal_abelian_central ρ hf hd hmρ N (isMulCommutative_iff.mp h))
  have hc := moment_two_normal_p_class_two ρ hf hd hmρ N hN
  have hp := moment_two_normal_p_power_central ρ hf hd hmρ N hN
  let : (MultiplicityBellForms.representation R).IsIrreducible :=
    moment_two_nonabelian_normal_p_restriction_irreducible ρ hf hd hmρ N hN hnab
  have hcard := quotient_center_card_eq_sq R hR hc
  obtain ⟨s, hs⟩ := (hN.to_quotient (Subgroup.center N)).exists_card_eq
  have hs' : Fintype.card ι ^ 2 = p ^ s := by
    rw [← hcard, ← Nat.card_eq_fintype_card]
    exact hs
  have hdiv : Fintype.card ι ∣ p ^ s := ⟨Fintype.card ι, by simpa [pow_two] using hs'.symm⟩
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdiv
  refine ⟨⟨b, hb⟩, ?_⟩
  rw [isMulCommutative_iff, not_forall] at hnab
  obtain ⟨u, hu⟩ := hnab
  obtain ⟨v, huv⟩ := not_forall.mp hu
  let c : Subgroup.center N := ⟨groupCommutator u v, hc u v⟩
  let z := centerScalar R c
  let U := Unitary.toUnits.comp R
  have hU : Function.Injective U := Unitary.toUnits_injective.comp hR
  have hmap : U c.val = groupCommutator (U u) (U v) := by
    simp only [c, groupCommutator, map_inv, map_mul]
  have hcomm : groupCommutator (U u) (U v) = scalarMatrixUnit z := by
    rw [← hmap]
    apply Units.ext
    exact centerScalar_spec R c
  have hne : groupCommutator (U u) (U v) ≠ 1 := by
    rw [← hmap]
    intro h
    exact huv ((groupCommutator_eq_one_iff u v).mp (hU (h.trans U.map_one.symm)))
  have hcentral : ∃ t : ℂˣ, (U u) ^ p = scalarMatrixUnit t := by
    let w : Subgroup.center N := ⟨u ^ p, hp u⟩
    refine ⟨centerScalar R w, ?_⟩
    rw [← map_pow]
    apply Units.ext
    exact centerScalar_spec R w
  have hz := matrix_scalar_commutator_primitive (U u) (U v) z
    (Fact.out : p.Prime) hcomm hne hcentral
  obtain ⟨a, ha⟩ := A.rangeRestrict_surjective c.val.val
  refine ⟨z, hz, a, ?_⟩
  have hA : A a = R c.val := congrArg Subtype.val ha
  rw [hA]
  exact centerScalar_spec R c

/-- Transport the scalar action and dimension through the checked
coordinate equivalence of an actual multiplicity. -/
theorem momentTwo_noncentral_normal_pSubgroup_of_equiv
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (η : Representation ℂ Γ M) (A : Γ →* Matrix.unitaryGroup ι ℂ)
    (E : Representation.Equiv η (MultiplicityBellForms.representation A))
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    {p : ℕ} [Fact p.Prime]
    (N : Subgroup A.range) [N.Normal] (hN : IsPGroup p N)
    (hn : ¬ N ≤ Subgroup.center A.range) :
    (∃ b : ℕ, Module.finrank ℂ M = p ^ b) ∧
    ∃ z : ℂˣ, IsPrimitiveRoot (z : ℂ) p ∧ ∃ a : Γ, η a = (z : ℂ) • 1 := by
  obtain ⟨⟨b, hb⟩, z, hz, a, ha⟩ := momentTwo_noncentral_normal_pSubgroup A hd hm N hN hn
  refine ⟨⟨b, ?_⟩, z, hz, a, ?_⟩
  · rw [E.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, hb]
  · have hA : (MultiplicityBellForms.representation A) a = (z : ℂ) • 1 := by
      change Matrix.toLin' (A a).val = _
      rw [ha, map_smul, Matrix.toLin'_one]
      rfl
    apply LinearMap.ext
    intro x
    apply E.injective
    have he := congrArg (fun T => T x) (E.toIntertwiningMap.isIntertwining' a)
    change E (η a x) = (MultiplicityBellForms.representation A) a (E x) at he
    rw [hA] at he
    change E (η a x) = E (((z : ℂ) • (1 : Module.End ℂ M)) x)
    simpa only [LinearMap.smul_apply, Module.End.one_apply, map_smul] using he

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
