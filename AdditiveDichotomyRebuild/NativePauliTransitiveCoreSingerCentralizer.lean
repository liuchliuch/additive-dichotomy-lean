import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenLinear
import CFSG.LinearAlgebra.IrreducibleBinaryCentralizerField
import CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds.Toolkit
import CFSG.GroupTheory.WeirSylow.Symplectic

/-! A binary symplectic isometry commuting with a primitive-period element
has order dividing the associated norm-one torus order. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open CFSG.Timmesfeld
open CFSG.LinearAlgebra
open CFSG.Quasithin.G11
open CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds
open CFSG.QuasithinUnique.Setup.X1 (index_fixV_le_card mem_fixV_zpowers
  two_pow_orderOf_le_index_fixV)
open Module

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V]

local notation "A" => LinearMap.GeneralLinearGroup (ZMod 2) V
local notation "E" => Module.End (ZMod 2) V

private theorem primitive_no_nonzero_fixed {d q : ℕ} [Fact q.Prime]
    (hd : 0 < d) (hq : IsPrimitivePrimeDivisor q (2*d))
    (hV : finrank (ZMod 2) V = 2*d) {g : V ≃ₗ[ZMod 2] V}
    (hg : orderOf g = q) {v : V} (hv : g v = v) : v = 0 := by
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let τ := linEquivMulAut g
  let F := CFSG.Quasithin.fixV (Subgroup.zpowers τ)
  have hτ : orderOf τ = q := by rw [MulEquiv.orderOf_eq]; exact hg
  have ha := two_pow_orderOf_le_index_fixV
    (W := Multiplicative V) mul_self_eq_one_multiplicative (hq.ne_two (by omega)) hτ
  have hcard : Nat.card (Multiplicative V) = 2^(2*d) := by
    rw [Nat.card_congr Multiplicative.toAdd,Module.natCard_eq_pow_finrank
      (K := ZMod 2),Nat.card_zmod,hV]
  rw [primitive_binary_order (by omega) hq,← hcard] at ha
  have hindex : F.index = Nat.card (Multiplicative V) :=
    le_antisymm (index_fixV_le_card (Subgroup.zpowers τ)) ha
  have hmul := F.card_mul_index
  rw [hindex] at hmul
  have hFcard : Nat.card F = 1 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Multiplicative V))
    simpa only [one_mul] using hmul
  have hFbot : F = ⊥ := Subgroup.card_eq_one.mp hFcard
  have hmem : Multiplicative.ofAdd v ∈ F := mem_fixV_zpowers.mpr hv
  rw [hFbot] at hmem
  exact Multiplicative.ofAdd.injective (Subgroup.mem_bot.mp hmem)

/-- A binary primitive-period element acts irreducibly in the degree
specified by its period. -/
theorem primitive_binary_isIrreducible {d q : ℕ} [Fact q.Prime]
    (hd : 0 < d) (hq : IsPrimitivePrimeDivisor q (2*d))
    (hV : finrank (ZMod 2) V = 2*d) {g : A} (hg : orderOf g = q)
    (W : Submodule (ZMod 2) V)
    (hW : ∀ h ∈ Subgroup.zpowers g, ∀ w ∈ W,
      (h : V →ₗ[ZMod 2] V) w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) V
  let x := e g
  have hx : orderOf x = q := by rw [MulEquiv.orderOf_eq]; exact hg
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  obtain ⟨v,hv,hv0⟩ := W.exists_mem_ne_zero_of_ne_bot hbot
  have hav : x v ≠ v := fun he => hv0 (primitive_no_nonzero_fixed hd hq hV hx he)
  have hinv : Invariant (Subgroup.zpowers x) W := by
    intro h hh w hw
    obtain ⟨k,rfl⟩ := hh
    have hm := hW (g^k) ((Subgroup.zpowers g).zpow_mem (Subgroup.mem_zpowers g) _) w hw
    change (x^k) w ∈ W
    have hmap : e (g^k) = x^k := map_zpow e g k
    rw [← hmap]
    exact hm
  let y : GLV W := restrictHom (Subgroup.zpowers x) W hinv ⟨x,Subgroup.mem_zpowers x⟩
  have hyq : y^q = 1 := by
    rw [← map_pow]
    have hp : (⟨x,Subgroup.mem_zpowers x⟩ : Subgroup.zpowers x)^q = 1 := by
      apply Subtype.ext
      change x^q = 1
      exact hx ▸ pow_orderOf_eq_one x
    rw [hp,map_one]
  have hne : y ≠ 1 := by
    intro h
    exact hav (restrictHom_eq_one_iff.mp h v hv)
  have hy := orderOf_eq_prime hyq hne
  have hle := orderOf_two_le_finrank_of_orderOf (V := W) (g := y)
    (hq.ne_two (by omega)) hy
  rw [primitive_binary_order (by omega) hq] at hle
  right
  apply Submodule.eq_top_of_finrank_eq
  have hwle := Submodule.finrank_le W
  omega

/-- A primitive-period element in degree 2d forces every commuting
isometry to have order dividing 2^d+1. -/
theorem order_dvd_norm_one_of_commutes_primitive {d q : ℕ} [Fact q.Prime]
    (hd : 0 < d) (hq : IsPrimitivePrimeDivisor q (2*d))
    (hV : finrank (ZMod 2) V = 2*d) {g c : A}
    (hg : orderOf g = q) (hgc : Commute g c)
    (B : LinearMap.BilinForm (ZMod 2) V) (hB : B.Nondegenerate)
    (hBg : ∀ x y, B (g.val x) (g.val y) = B x y)
    (hBc : ∀ x y, B (c.val x) (c.val y) = B x y) :
    orderOf c ∣ 2^d+1 := by
  let S := Subgroup.zpowers g
  let T : E := g.val
  let R := Algebra.adjoin (ZMod 2) ({T} : Set E)
  have hcentral : g ∈ Subgroup.centralizer (S : Set A) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    obtain ⟨k,rfl⟩ := hx
    exact (Commute.refl g).zpow_left k |>.eq
  obtain ⟨hR,j,hj,hjdiv,hcardR,hordR,-⟩ :=
    irreducible_binary_linear_centralizer_field_degree_bound
      (n := 2*d) (by omega) hV S (primitive_binary_isIrreducible hd hq hV hg) g hcentral
  have hje : j = 2*d := by
    have hL := Nat.le_of_dvd hj ((hq.dvd_sub_one_iff (by omega) j).mp (hg ▸ hordR))
    have hU := Nat.le_of_dvd (by omega : 0 < 2*d) hjdiv
    omega
  have hRcard : Nat.card R = 2^(2*d) := hje ▸ hcardR
  let : Field R := hR.toField
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let : Finite E := Finite.of_injective (fun a : E => (a : V → V)) DFunLike.coe_injective
  let : Finite R := Subtype.finite
  let : Fintype V := Fintype.ofFinite V
  let : Fintype R := Fintype.ofFinite R
  let : Module.Finite (ZMod 2) R := Module.Finite.of_finite
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let ev := fun x : R => x.val v
  have hev : Function.Injective ev := by
    intro x y hxy
    by_contra hne
    have hn : x-y ≠ 0 := sub_ne_zero.mpr hne
    have h0 : ((x-y : R) : E) v = 0 := by
      change x.val v-y.val v = 0
      exact sub_eq_zero.mpr hxy
    have hi := congrArg (fun z : R => z.val v) (inv_mul_cancel₀ hn)
    change (((x-y)⁻¹ : R) : E) (((x-y : R) : E) v) = v at hi
    rw [h0,map_zero] at hi
    exact hv hi.symm
  have hevS : Function.Surjective ev := by
    have hVcard : Nat.card V = 2^(2*d) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,hV]
    exact ((Fintype.bijective_iff_injective_and_card ev).mpr
      ⟨hev,by rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,hRcard,hVcard]⟩).2
  obtain ⟨a,ha⟩ := hevS (c.val v)
  have hca : c.val = a.val := by
    have hcomm : ∀ r : R, c.val*r.val = r.val*c.val := by
      intro r
      have hm := adjoin_singleton_le_centralizer T
        (S := ({c.val} : Set E)) (by
          intro u hu
          rw [Set.mem_singleton_iff.mp hu]
          exact congrArg Units.val hgc.eq.symm)
      exact (Subalgebra.mem_centralizer_iff _).mp (hm r.property) c.val (by simp)
    ext x
    obtain ⟨r,rfl⟩ := hevS x
    change (c.val*r.val) v = (a.val*r.val) v
    rw [hcomm,Module.End.mul_apply,← ha]
    exact congrArg (fun z : R => z.val v) (mul_comm r a)
  let φ : R ≃ₐ[ZMod 2] R := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) R ^ d
  let t : R := ⟨T,Algebra.subset_adjoin rfl⟩
  have φpow (z : R) : φ z = z^(2^d) := by
    rw [CFSG.GroupTheory.WeirSylow.frob_pow_apply,Fintype.card_eq_nat_card,Nat.card_zmod]
  have hplus : q ∣ 2^d+1 := (hq.dvd_add_one_iff (by omega) d).mpr
    ⟨dvd_rfl,Nat.not_dvd_of_pos_of_lt hd (by omega)⟩
  have hinv : (φ t).val = (g⁻¹).val := by
    rw [φpow]
    have hpow : g^(2^d+1) = 1 := orderOf_dvd_iff_pow_eq_one.mp (hg.symm ▸ hplus)
    have hh : g^(2^d) = g⁻¹ := by
      rw [pow_succ] at hpow
      exact eq_inv_of_mul_eq_one_left hpow
    exact congrArg Units.val hh
  have hadj : ∀ z : R, ∀ x y : V, B (z.val x) y = B x ((φ z).val y) := by
    intro z
    obtain ⟨w,hw⟩ := z
    refine Algebra.adjoin_induction (p := fun r hr =>
      ∀ x y : V, B (r x) y = B x ((φ (⟨r,hr⟩ : R)).val y)) ?_ ?_ ?_ ?_ hw
    · intro r hr x y
      obtain rfl : r = T := Set.mem_singleton_iff.mp hr
      change B (g.val x) y = B x ((φ t).val y)
      rw [hinv]
      have h := hBg x ((g⁻¹).val y)
      have hg' : g.val ((g⁻¹).val y) = y := by
        change (g.val*(g⁻¹).val) y = y
        rw [← Units.val_mul,mul_inv_cancel]
        rfl
      rwa [hg'] at h
    · intro k x y
      change B (k • x) y = B x ((φ (algebraMap (ZMod 2) R k)).val y)
      rw [AlgEquiv.commutes]
      exact (map_smul (B.flip y) k x).trans (map_smul (B x) k y).symm
    · intro r u hr hu ihr ihu x y
      let r' : R := ⟨r,hr⟩
      let u' : R := ⟨u,hu⟩
      change B (r x+u x) y = B x ((φ (r'+u')).val y)
      calc
        B (r x+u x) y = B (r x) y+B (u x) y := by
          rw [map_add,LinearMap.add_apply]
        _ = B x ((φ r').val y)+B x ((φ u').val y) := by rw [ihr,ihu]
        _ = B x ((φ (r'+u')).val y) := by
          rw [show φ (r'+u') = φ r'+φ u' from map_add φ.toAlgHom r' u']
          exact (map_add (B x) _ _).symm
    · intro r u hr hu ihr ihu x y
      let r' : R := ⟨r,hr⟩
      let u' : R := ⟨u,hu⟩
      change B (r (u x)) y = B x ((φ (r'*u')).val y)
      rw [ihr,ihu,show φ (r'*u') = φ r'*φ u' from map_mul φ.toAlgHom r' u',
        mul_comm (φ r') (φ u')]
      rfl
  have hnorm : φ a*a = 1 := by
    apply Subtype.ext
    ext y
    have hy : ∀ x, B x (((φ a*a : R) : E) y-y) = 0 := by
      intro x
      rw [map_sub]
      change B x ((φ a).val (a.val y)) - B x y = 0
      rw [← hadj a,← hca,hBc,sub_self]
    have hzero := hB.2 _ hy
    exact sub_eq_zero.mp hzero
  have hapow : a^(2^d+1) = 1 := by rwa [φpow,← pow_succ] at hnorm
  refine orderOf_dvd_of_pow_eq_one (Units.ext ?_)
  rw [Units.val_pow_eq_pow_val,hca]
  exact congrArg Subtype.val hapow

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
