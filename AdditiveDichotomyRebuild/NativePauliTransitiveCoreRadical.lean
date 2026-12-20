import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSemilinear
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOperatorField
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreQuadratic

/-! The original rank-two involution and transitivity exclude abelian
normal subgroups, leaving a semisimple socle for subsequent recognition. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "GL₂" => LinearMap.GeneralLinearGroup (ZMod 2) V
local notation "End₂" => Module.End (ZMod 2) V

private def operatorUnit (T : Subgroup GL₂) : T →* (operatorAlgebra T)ˣ where
  toFun a :=
    { val := ⟨a.val.val,Algebra.subset_adjoin ⟨a.val,a.property,rfl⟩⟩
      inv := ⟨a.val.inv,Algebra.subset_adjoin ⟨a.val⁻¹,T.inv_mem a.property,rfl⟩⟩
      val_inv := Subtype.ext a.val.val_inv
      inv_val := Subtype.ext a.val.inv_val }
  map_one' := Units.ext (Subtype.ext rfl)
  map_mul' _ _ := Units.ext (Subtype.ext rfl)

omit [FiniteDimensional (ZMod 2) V] in
private theorem operatorUnit_injective (T : Subgroup GL₂) : Function.Injective (operatorUnit T) :=
  fun _ _ h => Subtype.ext (Units.ext (congrArg (fun a : (operatorAlgebra T)ˣ => (a.val : End₂)) h))

private theorem order_three_cases {X : Type*} [Group X] [Finite X] {a : X}
    (hX : Nat.card X = 3) (ha : orderOf a = 3) (x : X) : x = 1 ∨ x = a ∨ x = a⁻¹ := by
  have htop : Subgroup.zpowers a = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers,ha,hX])
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (show x ∈ Subgroup.zpowers a by rw [htop]; exact Subgroup.mem_top x)
  rw [← zpow_mod_orderOf,ha] at hk
  change a ^ (k % (3:ℤ)) = x at hk
  have h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases h with h | h | h
  · exact Or.inl (by rw [← hk,h,zpow_zero])
  · exact Or.inr (Or.inl (by rw [← hk,h,zpow_one]))
  · apply Or.inr ∘ Or.inr
    rw [← hk,h]
    have ha3 : a ^ 3 = 1 := ha ▸ pow_orderOf_eq_one a
    rw [show (a ^ (2:ℤ)) = a^2 from zpow_natCast a 2]
    exact eq_inv_of_mul_eq_one_left (by simpa only [pow_succ] using ha3)

omit [FiniteDimensional (ZMod 2) V] in
private theorem eigenscalar_sum_inv {T : Subgroup GL₂} (hF : IsField (operatorAlgebra T)) (t : T)
    (ht : orderOf t = 3) : (t.val : End₂) + (t.val⁻¹ : GL₂).val = 1 := by
  let F := operatorAlgebra T
  let : Field F := hF.toField
  let c : F := (operatorUnit T t).val
  have ht3 : t ^ 3 = 1 := ht ▸ pow_orderOf_eq_one t
  have htne : t ≠ 1 := fun h => by simp [h] at ht
  have hcne : c ≠ 1 := fun h => htne (operatorUnit_injective T (Units.ext h))
  have hc3 : c ^ 3 = 1 := by
    have hpow := congrArg (fun a : T => (operatorUnit T a).val) ht3
    simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using hpow
  have hcyclo : c^2+c+1 = 0 := (mul_eq_zero.mp (show (c-1)*(c^2+c+1)=0 by
    linear_combination hc3)).resolve_left (sub_ne_zero.mpr hcne)
  have htwo : (1:F)+1 = 0 := by
    rw [← map_one (algebraMap (ZMod 2) F), ← map_add, show (1 : ZMod 2)+1=0 by decide,map_zero]
  have hneg : -(1:F) = 1 := (neg_eq_iff_add_eq_zero.mpr htwo)
  have hsum : c+c^2=1 := by
    rw [add_comm c, ← hneg]
    exact eq_neg_of_add_eq_zero_left hcyclo
  have he := congrArg (fun a : F => (a : End₂)) hsum
  change (t.val : End₂) + ((t^2).val : End₂) = 1 at he
  rw [show t^2=t⁻¹ from eq_inv_of_mul_eq_one_left (by simpa only [pow_succ] using ht3)] at he
  exact he

private theorem no_normal_order_three_from_diagonal {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.IsAlt) (hnd : B.Nondegenerate) (hv : 2 < finrank (ZMod 2) V)
    {U T : Subgroup GL₂} (hTU : T ≤ U) (hTn : (T.subgroupOf U).Normal)
    (hU : U ≤ bilinIsometryGroup B)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ g ∈ U, (g : End₂) x = y)
    (hF : IsField (operatorAlgebra T)) (hTcard : Nat.card T = 3) (t : T) (ht : orderOf t = 3) : False := by
  have : Finite End₂ := Module.finite_of_finite (ZMod 2)
  have : Finite T := Subtype.finite
  let a := t.val
  let A := B.compRight (a : End₂)
  have hsum : (a : End₂) + (a⁻¹ : GL₂).val = 1 := eigenscalar_sum_inv hF t ht
  have hsym (x y : V) : B x y = B y x := by
    rw [← hB.neg_eq]
    exact CharTwo.neg_eq _
  have hqinv (g : GL₂) (hg : g ∈ U) (x : V) : A ((g : End₂) x) ((g : End₂) x) = A x x := by
    let b : T := ⟨g⁻¹*a*g,conj_mem_of_subgroupOf_normal hTU hTn g⁻¹ (U.inv_mem hg) a t.property⟩
    have hb0 : b ≠ 1 := by
      intro h
      have h' : g⁻¹*a*g = 1 := congrArg Subtype.val h
      have ha : a = 1 := by
        calc a = g*(g⁻¹*a*g)*g⁻¹ := by group
          _ = _ := by rw [h',mul_one,mul_inv_cancel]
      have ht1 : t = 1 := Subtype.ext ha
      simp [ht1] at ht
    have hcomp : (a : End₂) ((g : End₂) x) = (g : End₂) ((b.val : End₂) x) := by
      have he : a*g = g*b.val := by change a*g = g*(g⁻¹*a*g); group
      exact congrArg (fun f : GL₂ => (f : End₂) x) he
    change B ((g : End₂) x) ((a : End₂) ((g : End₂) x)) = B x ((a : End₂) x)
    rw [hcomp,(mem_bilinIsometryGroup.mp (hU hg))]
    rcases (order_three_cases hTcard ht b).resolve_left hb0 with hb | hb
    · rw [hb]
    · rw [hb]
      change B x ((a⁻¹ : GL₂).val x) = B x ((a : End₂) x)
      have he := (mem_bilinIsometryGroup.mp (hU (hTU t.property))) x ((a⁻¹ : GL₂).val x)
      rw [show (a : End₂) ((a⁻¹ : GL₂).val x) = x from a.toLinearEquiv.apply_symm_apply x] at he
      exact he.symm.trans (hsym _ _)
  have hA : A.IsAlt := diagonal_zero_of_constant_on_nonzero hv A (fun x y hx hy => by
    obtain ⟨g,hg,hxy⟩ := htrans x y hx hy
    have h := hqinv g hg x
    rw [hxy] at h
    exact h.symm)
  have hkill (x y : V) : B x y = 0 := by
    have hc : A x y + A y x = 0 := by
      have he := hA (x+y)
      simp only [map_add,LinearMap.add_apply,hA.self_eq_zero,zero_add,add_zero] at he
      exact (add_comm _ _).trans he
    change B x ((a : End₂) y)+B y ((a : End₂) x)=0 at hc
    have he := (mem_bilinIsometryGroup.mp (hU (hTU t.property))) x ((a⁻¹ : GL₂).val y)
    rw [show (a : End₂) ((a⁻¹ : GL₂).val y)=y from a.toLinearEquiv.apply_symm_apply y] at he
    rw [hsym y,he,← map_add,← LinearMap.add_apply,hsum,Module.End.one_apply] at hc
    exact hc
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank (ZMod 2) V)
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  exact hx (hnd.1 x (hkill x))

/-- A transitive binary symplectic action with a rank-two involution in
half-dimension greater than two has trivial abelian normal subgroups. -/
theorem abelian_normal_eq_bot_of_rank_two {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {d : ℕ} (hd : 2 < d)
    (hV : finrank (ZMod 2) V = 2*d)
    {U T : Subgroup GL₂} (hTU : T ≤ U) (hTn : (T.subgroupOf U).Normal)
    (hU : U ≤ bilinIsometryGroup B) (hcomm : ∀ a ∈ T, ∀ b ∈ T, a*b = b*a)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ g ∈ U, (g : End₂) x = y)
    (g : GL₂) (hg : g ∈ U) (hg₂ : g^2 = 1)
    (hr : finrank (ZMod 2) (g.val - LinearMap.id).range = 2) : T = ⊥ := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank (ZMod 2) V)
  let F := operatorAlgebra T
  have hF := transitive_normalizer_operatorAlgebra_isField hTU hTn hcomm htrans
  let : Field F := hF.toField
  let : Module F V := Module.compHom V ((operatorAlgebra T).val : F →+* End₂)
  have : IsScalarTower (ZMod 2) F V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : Finite V := Module.finite_of_finite (ZMod 2)
  have : FiniteDimensional F V := Module.Finite.of_finite
  have : Finite End₂ := Module.finite_of_finite (ZMod 2)
  have : Finite F := Subtype.finite
  have : FiniteDimensional (ZMod 2) F := Module.Finite.of_finite
  let g' : U := ⟨g,hg⟩
  let σ : F ≃+* F := operatorConjHom (conj_mem_of_subgroupOf_normal hTU hTn) g'
  have hσ (c : F) (v : V) : g.toLinearEquiv (c • v) = σ c • g.toLinearEquiv v :=
    operatorConjHom_apply_apply (conj_mem_of_subgroupOf_normal hTU hTn) g' c v
  have hi : Function.Involutive g.toLinearEquiv := by
    intro x
    have he := congrArg (fun a : GL₂ => (a : End₂) x) hg₂
    rw [pow_two] at he
    exact he
  have hs := (extension_degree_dvd_two_of_rank_two g.toLinearEquiv hi σ hσ hd hV hr).2
  rcases (Nat.dvd_prime Nat.prime_two).mp hs with hs | hs
  · have hcard : Nat.card F = 2 := by rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,hs,pow_one]
    have hu : Nat.card Fˣ = 1 := by rw [Nat.card_units,hcard]
    apply eq_bot_iff.mpr
    intro t ht
    have ho := orderOf_dvd_natCard (operatorUnit T ⟨t,ht⟩)
    rw [hu] at ho
    have he := orderOf_eq_one_iff.mp (Nat.dvd_one.mp ho)
    have he' : operatorUnit T ⟨t,ht⟩ = operatorUnit T 1 := he.trans (map_one _).symm
    exact congrArg Subtype.val (operatorUnit_injective T he')
  · by_contra hn
    have hcard : Nat.card F = 4 := by rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,hs]; decide
    have hu : Nat.card Fˣ = 3 := by rw [Nat.card_units,hcard]
    have htd := Subgroup.card_dvd_of_injective (operatorUnit T) (operatorUnit_injective T)
    rw [hu] at htd
    rcases (Nat.dvd_prime Nat.prime_three).mp htd with h | hTcard
    · exact hn (Subgroup.card_eq_one.mp h)
    obtain ⟨τ,hτne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hn
    have hτd := orderOf_dvd_natCard τ
    rw [hTcard] at hτd
    have hτ := ((Nat.dvd_prime Nat.prime_three).mp hτd).resolve_left (fun h => hτne (orderOf_eq_one_iff.mp h))
    exact no_normal_order_three_from_diagonal hB hnd (by omega) hTU hTn hU htrans hF hTcard τ hτ

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
