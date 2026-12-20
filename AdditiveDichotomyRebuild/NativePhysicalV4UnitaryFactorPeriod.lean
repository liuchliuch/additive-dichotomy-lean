import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryPrimitiveSimple
import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryFactorBound
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSymplectic

/-! A primitive-period element fixes the intrinsic simple factors of an
actual minimal normal subgroup and acts nontrivially on each one. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open NativeBinaryGLCocycle NativePauliTransitiveCore Module
open NativeCentralFittingResidualSocle NativeSocleSimpleFactors NativeSocleSimpleFactorsProduct
open CFSG.Timmesfeld CFSG.ComponentClassification.OuterAutomorphisms

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- A primitive prime for the whole binary dimension exceeds that
dimension, since its period divides the multiplicative field order. -/
theorem primitive_prime_gt_binary_dimension {d q : ℕ} (hd : 0 < d)
    (hq : IsPrimitivePrimeDivisor q (2*d)) : 2*d < q := by
  let : Fact q.Prime := ⟨hq.prime⟩
  have hn : (2 : ZMod q) ≠ 0 := by
    intro he
    have hdiv := (ZMod.natCast_eq_zero_iff 2 q).mp he
    exact (hq.ne_two (by omega)) ((Nat.prime_dvd_prime_iff_eq hq.prime Nat.prime_two).mp hdiv)
  have h := ZMod.orderOf_dvd_card_sub_one hn
  rw [orderOf_two_of_primitive_prime (by omega) hq] at h
  have hq₂ := hq.prime.two_le
  have hle := Nat.le_of_dvd (by omega : 0 < q-1) h
  omega

/-- Every intrinsic simple factor sees the actual element whose prime
order has period equal to the total binary dimension. -/
theorem primitive_period_divides_factor_aut {d q : ℕ} (hd : 0 < d)
    (hq : IsPrimitivePrimeDivisor q (2*d))
    (Q : Subgroup (HyperbolicLinear d)) (N : Subgroup Q) [N.Normal]
    (hF : Factorization N) (g : Q) (hg : orderOf g = q) (i : Factor N) :
    q ∣ Nat.card (MulAut i.val) := by
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun u : HyperbolicLinear d => (u : HyperbolicSpace d → HyperbolicSpace d))
    DFunLike.coe_injective
  let : Fact q.Prime := ⟨hq.prime⟩
  let ρ := Q.subtype.comp N.subtype
  have hρ : Function.Injective ρ := Q.subtype_injective.comp N.subtype_injective
  have hc := simple_factor_count_le_binary_half hF ρ hρ
  have hlt := primitive_prime_gt_binary_dimension hd hq
  let α : MulAut N := (MulAut.conjNormal : Q →* MulAut N) g
  have hα : α^q = 1 := by
    dsimp only [α]
    rw [← map_pow,← hg,pow_orderOf_eq_one,map_one]
  have hfix := factorPermutation_eq_one_of_large_prime (by omega) α hα
  have hInv : i.val.map α.toMonoidHom = i.val :=
    congrArg Subtype.val (congrArg (fun u : Equiv.Perm (Factor N) => u i) hfix)
  let β : MulAut i.val := (α.subgroupMap i.val).trans (MulEquiv.subgroupCongr hInv)
  have hβ (x : i.val) : (β x).val = α x.val := rfl
  have hβp (k : ℕ) (x : i.val) : ((β^k) x).val = (α^k) x.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
        simp only [pow_succ',MulAut.mul_apply,hβ,ih]
  have he : β^q = 1 := by
    apply MulEquiv.ext
    intro z
    apply Subtype.ext
    rw [hβp,hα]
    rfl
  have hβne : β ≠ 1 := by
    intro h
    apply (hF.2.1 i).2.2
    have hcomm (x : i.val) : Commute g.val x.val.val.val := by
      have hx : α x.val = x.val := by
        rw [← hβ,h]
        rfl
      have hx' : g.val * x.val.val.val * g.val⁻¹ = x.val.val.val :=
        congrArg (fun z : N => z.val.val) hx
      exact (mul_inv_eq_iff_eq_mul).mp hx'
    have hgv : orderOf g.val = q := by rw [Subgroup.orderOf_coe,hg]
    apply IsMulCommutative.of_comm
    intro x y
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact commute_of_primitive_centralizer hd hq g.val hgv x.val.val.val y.val.val.val
      (hcomm x) (hcomm y)
  have hOrd : orderOf β = q := orderOf_eq_prime he hβne
  exact hOrd ▸ orderOf_dvd_natCard β

/-- A perfect ambient minimal normal group has the existing intrinsic
simple-factor decomposition, since its characteristic center is trivial. -/
theorem factorization_of_perfect_minimal_normal {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [Group.IsPerfect N] (hmin : MinimalNormal N) : Factorization N := by
  let : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hmin.2.1
  have hchar (K : Subgroup N) (hK : K.Characteristic) : K = ⊥ ∨ K = ⊤ := by
    let : K.Characteristic := hK
    exact minimal_normal_characteristic_simple N hmin K
  have hz : Subgroup.center N = ⊥ := by
    rcases hchar (Subgroup.center N) inferInstance with h | h
    · exact h
    · exact False.elim (Group.IsPerfect.not_isMulCommutative N (Subgroup.center_eq_top_iff.mp h))
  exact factorization hchar hz

/-- Excluding the period prime from one intrinsic factor's outer group
places that prime in the minimal normal subgroup's own order and makes
the subgroup simple. No faithfulness of ambient conjugation is needed. -/
theorem simple_of_transitive_perfect_minimal_normal_of_no_primitive_outer {d : ℕ}
    (hd : 3 < d) (Q : Subgroup (HyperbolicLinear d))
    (hTrans : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → ∃ q : Q, q.val x = y)
    (N : Subgroup Q) [N.Normal] [Group.IsPerfect N] (hmin : MinimalNormal N)
    (i : Factor N)
    (hOuter : ∀ q : ℕ, IsPrimitivePrimeDivisor q (2*d) → ¬ q ∣ Nat.card (Outer i.val)) :
    IsSimpleGroup N := by
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d))
    DFunLike.coe_injective
  have hF := factorization_of_perfect_minimal_normal N hmin
  obtain ⟨q,hq,g,hg⟩ := exists_primitive_period_element_of_transitive hd Q hTrans
  have hA := primitive_period_divides_factor_aut (by omega) hq Q N hF g hg i
  have hi := outer_prime_in_group hq.prime (hOuter q hq) hA
  have hN := hi.trans (Subgroup.card_dvd_of_injective i.val.subtype Subtype.val_injective)
  exact simple_of_perfect_minimal_normal_of_primitive_period (by omega) hq Q N hmin.2.1 hmin.2.2 hN

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
