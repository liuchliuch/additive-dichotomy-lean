import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherAbelianNormalizer
import CFSG.LocalAnalysis.ComponentInitial.DiagonalSemilinear
import Mathlib.GroupTheory.IsPerfect
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Free

/-! A perfect residual contains no nonidentity four-field operator scalar
in binary half-dimension coprime to three. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "GL₂" => LinearMap.GeneralLinearGroup (ZMod 2) V
local notation "End₂" => Module.End (ZMod 2) V

private theorem perfect_hom_apply_eq_one {G H : Type*} [Group G] [Group H]
    [Group.IsPerfect G] [IsMulCommutative H] (f : G →* H) (g : G) : f g = 1 :=
  MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker f Group.IsPerfect.mem_commutator)

/-- In binary dimension `2*d`, for `3 ∤ d`, the normal subgroup generating
an operator field of order four intersects every perfect subgroup trivially. -/
theorem disjoint_perfect_of_operator_field_four
    {U T : Subgroup GL₂} (hTU : T ≤ U) (hTn : (T.subgroupOf U).Normal)
    (hF : IsField (operatorAlgebra T)) (hcard : Nat.card (operatorAlgebra T) = 4)
    {d : ℕ} (hV : finrank (ZMod 2) V = 2*d) (hd : ¬ 3 ∣ d)
    (R : Subgroup U) [Group.IsPerfect R] : Disjoint (T.subgroupOf U) R := by
  let F := operatorAlgebra T
  let : Field F := hF.toField
  let : Module F V := Module.compHom V ((operatorAlgebra T).val : F →+* End₂)
  let : IsScalarTower (ZMod 2) F V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let : FiniteDimensional F V := Module.Finite.of_finite
  let : Finite End₂ := Module.finite_of_finite (ZMod 2)
  let : Finite F := Subtype.finite
  let : FiniteDimensional (ZMod 2) F := Module.Finite.of_finite
  have hfour : Nat.card F = 2^2 := hcard
  have hsize : Nat.card F = 2 ^ finrank (ZMod 2) F := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hdeg : finrank (ZMod 2) F = 2 :=
    Nat.pow_right_injective (by decide : 2 ≤ 2) (hsize.symm.trans hfour)
  have hdim : finrank F V = d := by
    have h := Module.finrank_mul_finrank (ZMod 2) F V
    rw [hdeg,hV] at h
    omega
  let norm := conj_mem_of_subgroupOf_normal hTU hTn
  let σ : R →* RingAut F := (operatorConjHom norm).comp R.subtype
  let : IsCyclic (RingAut F) := (card_ringAut_and_isCyclic Nat.prime_two F hfour).2
  let ρ : R →* (V ≃ₗ[F] V) :=
    { toFun := fun g =>
        { toAddEquiv := g.val.val.toLinearEquiv.toAddEquiv
          map_smul' := fun a x => by
            have e := operatorConjHom_apply_apply norm g.val a x
            change g.val.val.toLinearEquiv (a • x) = (σ g a) • g.val.val.toLinearEquiv x at e
            rw [perfect_hom_apply_eq_one σ g] at e
            exact e }
      map_one' := LinearEquiv.ext fun _ => rfl
      map_mul' := fun _ _ => LinearEquiv.ext fun _ => rfl }
  let Δ : R →* Fˣ := LinearEquiv.det.comp ρ
  let : IsMulCommutative Fˣ := IsMulCommutative.of_comm mul_comm
  rw [disjoint_iff_inf_le]
  rintro t ⟨htT,htR⟩
  have ht : t.val ∈ T := Subgroup.mem_subgroupOf.mp htT
  let r : R := ⟨t,htR⟩
  let ζ : Fˣ :=
    { val := ⟨t.val.val,Algebra.subset_adjoin ⟨t.val,ht,rfl⟩⟩
      inv := ⟨t.val.inv,Algebra.subset_adjoin ⟨t.val⁻¹,T.inv_mem ht,rfl⟩⟩
      val_inv := Subtype.ext t.val.val_inv
      inv_val := Subtype.ext t.val.inv_val }
  have hscalar : (ρ r : V →ₗ[F] V) = (ζ : F) • (1 : V →ₗ[F] V) := by
    apply LinearMap.ext
    intro x
    rfl
  have hp : ζ ^ d = 1 := by
    apply Units.ext
    have e : LinearEquiv.det (ρ r) = 1 := perfect_hom_apply_eq_one Δ r
    have h := congrArg (fun u : Fˣ => (u : F)) e
    rw [LinearEquiv.coe_det, hscalar, LinearMap.det_smul, map_one, mul_one, hdim] at h
    simpa only [Units.val_pow_eq_pow_val] using h
  have hunits : Nat.card Fˣ = 3 := by
    rw [Nat.card_units, hfour]
    decide
  have horder := orderOf_dvd_natCard ζ
  rw [hunits] at horder
  have hζ : ζ = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp horder with h | h
    · exact orderOf_eq_one_iff.mp h
    · exact (hd (h ▸ orderOf_dvd_of_pow_eq_one hp)).elim
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply Units.ext
  exact congrArg (fun u : Fˣ => ((u : F) : End₂)) hζ

/-- The containment form of `disjoint_perfect_of_operator_field_four`. -/
theorem eq_bot_of_le_perfect_of_operator_field_four
    {U T : Subgroup GL₂} (hTU : T ≤ U) (hTn : (T.subgroupOf U).Normal)
    (hF : IsField (operatorAlgebra T)) (hcard : Nat.card (operatorAlgebra T) = 4)
    {d : ℕ} (hV : finrank (ZMod 2) V = 2*d) (hd : ¬ 3 ∣ d)
    (R : Subgroup U) [Group.IsPerfect R] (hTR : T.subgroupOf U ≤ R) : T = ⊥ := by
  have h : T.subgroupOf U = ⊥ :=
    (disjoint_perfect_of_operator_field_four hTU hTn hF hcard hV hd R).eq_bot_of_le hTR
  exact (Subgroup.subgroupOf_eq_bot.mp h).eq_bot_of_le hTU

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
