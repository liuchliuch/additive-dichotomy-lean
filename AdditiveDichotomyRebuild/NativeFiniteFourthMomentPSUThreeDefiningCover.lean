import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUCover
import CFSG.RankThree.CentralLiftU.UnitaryThreeSplit
import CFSG.LieType.Steinberg.CentralExt.SUThreeCharThree

/-! In odd defining characteristic the actual perfect PSU(3) layer
has kernel coprime to the root prime. The two Axiom central-cover
theorems handle characteristic three and the larger odd primes. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple CFSG.Blueprint CFSG.Open CFSG.Open.StatedAPI
open CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary CFSG.LieType.Steinberg
open CFSG.LieType.Steinberg.CentralExt.CoprimeSplit CFSG.RankThree.CentralLiftU
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private theorem surjective_of_central_lift {S E Q : Type*} [Group S] [Group E] [Group Q]
    [Group.IsPerfect E] (π : E →* Q) (hπ : π.ker ≤ Subgroup.center E)
    (a : S →* E) (ha : Function.Surjective (π.comp a)) : Function.Surjective a := by
  have hdecomp (x : E) : ∃ s, x * (a s)⁻¹ ∈ Subgroup.center E := by
    obtain ⟨s,hs⟩ := ha (π x)
    refine ⟨s,hπ ?_⟩
    change π (a s) = π x at hs
    rw [MonoidHom.mem_ker,map_mul,map_inv,hs,mul_inv_cancel]
  have hcomm : commutator E ≤ a.range := by
    rw [commutator_def,Subgroup.commutator_le]
    intro x _ y _
    obtain ⟨s,hs⟩ := hdecomp x
    obtain ⟨t,ht⟩ := hdecomp y
    have he := commutatorElement_mul_mul_of_mem_center hs ht (a s) (a t)
    rw [inv_mul_cancel_right,inv_mul_cancel_right] at he
    rw [he, ← map_commutatorElement]
    exact ⟨_,rfl⟩
  intro x
  exact hcomm (by rw [Group.IsPerfect.commutator_eq_top]; exact Subgroup.mem_top x)

private theorem psu_three_perfect_p_kernel_trivial {E Q : Type}
    [Group E] [Finite E] [Group.IsPerfect E] [Group Q]
    {p f : ℕ} (hp₂ : p ≠ 2) (h : LieModel Q .PSU 3 p f)
    (π : E →* Q) (hπ : Function.Surjective π) (hcen : π.ker ≤ Subgroup.center E)
    (hpk : IsPGroup p π.ker) : π.ker = ⊥ := by
  obtain ⟨⟨hp,hf,-,-⟩,F,hField,hFin,hF',⟨e⟩⟩ :=
    h.statedClassicalModel_of_ne_zero (by decide)
  let : Field F := hField
  let : Finite F := hFin
  let : Fintype F := Fintype.ofFinite F
  let : Fact p.Prime := ⟨hp⟩
  have hF : Nat.card F = (p^f)^2 := hF'
  have : CharP F p := charP_of_card_eq_prime_pow (f := f*2)
    (by rw [← Nat.card_eq_fintype_card,hF',← pow_mul])
  let S := SU (unitaryInvolution F p f) 3
  let eS := equivStatedSU hF 3
  let z := (StatedScalars (Fin 3) F).subgroupOf (StatedSU 3 (p^f) F)
  let q : S →* Q := e.symm.toMonoidHom.comp ((QuotientGroup.mk' z).comp eS.toMonoidHom)
  have hq : Function.Surjective q :=
    e.symm.surjective.comp ((QuotientGroup.mk'_surjective z).comp eS.surjective)
  let B := pullback q π
  let u := pullbackFst q π
  have hu := pullbackFst_surjective (β := q) hπ
  have huC := ker_pullbackFst_le_center (β := q) hcen
  have hup := isPGroup_ker_pullbackFst (β := q) hpk
  have : Group.IsPerfect S := isPerfect_SU_three hF hp₂
  obtain ⟨s,hs⟩ : ∃ s : S →* B, ∀ g, u (s g) = g := by
    by_cases hp₃ : p = 3
    · subst p
      obtain ⟨hPerf,hsurj,hcentral⟩ := derived_restrict_facts u hu huC
      let : Group.IsPerfect (commutator B) := hPerf
      have hPow := isPGroup_ker_comp_subtype u hup (commutator B)
      exact exists_section_of_ker_comp_eq_bot u (commutator B) hsurj
        (CFSG.LieType.Steinberg.CentralExt.SUThreeCharThree.su_three_char_three_cover_trivial'
          hF _ hsurj hcentral hPow)
    · exact exists_section_SU_three_large hF hp₂ hp (by have := hp.two_le; omega) hu huC hup
  let a : S →* E := (MonoidHom.snd S E).comp (B.subtype.comp s)
  have ha (x : S) : π (a x) = q x := by
    have he := (mem_pullback.mp (s x).property).symm
    change π (a x) = q ((s x : B).val.1) at he
    rwa [show (s x : B).val.1 = x from hs x] at he
  have hsurj : Function.Surjective a :=
    surjective_of_central_lift π hcen a (fun y => by
      obtain ⟨x,hx⟩ := hq y
      exact ⟨x,(ha x).trans hx⟩)
  have hcp : Nat.Coprime p (Nat.card Fˣ) := by
    rw [hp.coprime_iff_not_dvd,Nat.card_units]
    intro hd
    have hpp : p ∣ Nat.card F := by rw [hF',← pow_mul]; exact dvd_pow_self _ (by omega)
    have he := Nat.dvd_sub hpp hd
    rw [Nat.sub_sub_self Nat.card_pos] at he
    exact hp.ne_one (Nat.dvd_one.mp he)
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨x,rfl⟩ := hsurj y
  have hx : q x = 1 := (ha x).symm.trans hy
  have hz : eS x ∈ z := by
    have hxx : (eS x : StatedProj (StatedSU 3 (p^f) F)) = 1 := by
      apply e.symm.injective
      change q x = e.symm 1
      rw [map_one]
      exact hx
    exact (QuotientGroup.eq_one_iff (N := z) (eS x)).mp hxx
  obtain ⟨c,hc⟩ : ∃ c : Fˣ, Matrix.GeneralLinearGroup.scalar (Fin 3) c = (eS x).val := hz
  have hxd : x ^ Nat.card Fˣ = 1 := by
    apply eS.injective
    rw [map_pow,map_one]
    apply Subtype.ext
    change (eS x).val ^ Nat.card Fˣ = 1
    rw [← hc,← map_pow,pow_card_eq_one',map_one]
  obtain ⟨k,hk⟩ := hpk ⟨a x,hy⟩
  have hk' : (a x)^p^k = 1 := congrArg Subtype.val hk
  have hm : (a x)^Nat.card Fˣ = 1 := by rw [← map_pow,hxd,map_one]
  exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hcp.pow_left k)
    (orderOf_dvd_of_pow_eq_one hk') (orderOf_dvd_of_pow_eq_one hm)))

/-- The entire scalar kernel in the literal perfect layer is coprime
to the odd defining prime, with no degree restriction. -/
theorem psu_three_socleLift_kernel_coprime {G : Type} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {p f : ℕ}
    (hp₂ : p ≠ 2) (h : LieModel A.simpleSubgroup .PSU 3 p f) :
    Nat.Coprime p (Nat.card (socleLiftProjection A).ker) := by
  let E := socleLift A
  let π := socleLiftProjection A
  have : Group.IsPerfect E := socleLift_perfect A
  let : Fact p.Prime := ⟨h.admissible.1⟩
  let N := copPart p π.ker (socleLiftProjection_ker_central A)
  let q : E ⧸ N →* A.simpleSubgroup := QuotientGroup.lift N π (fun _ hx => hx.1)
  have hq : Function.Surjective q := fun y => by
    obtain ⟨x,rfl⟩ := socleLiftProjection_surjective A y
    exact ⟨(x : E ⧸ N),rfl⟩
  have hqc : q.ker ≤ Subgroup.center (E ⧸ N) := by
    intro x hx
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
    refine Subgroup.mem_center_iff.mpr fun t => ?_
    obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective t
    rw [← QuotientGroup.mk_mul,← QuotientGroup.mk_mul,
      Subgroup.mem_center_iff.mp (socleLiftProjection_ker_central A (show π y = 1 from hx)) z]
  have hpq : IsPGroup p q.ker := by
    rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨n,hn⟩ := exists_pow_prime_pow_mem_copPart (p := p)
      (socleLiftProjection_ker_central A) (show π y = 1 from hx)
    refine ⟨n,Subtype.ext ?_⟩
    rw [Subgroup.coe_pow,Subgroup.coe_one,← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff]
    exact hn
  have : Group.IsPerfect (E ⧸ N) :=
    Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  have hbot := psu_three_perfect_p_kernel_trivial hp₂ h q hq hqc hpq
  rw [h.admissible.1.coprime_iff_not_dvd]
  intro hd
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hd
  have hxN : (x : E) ∈ N := by
    have he : ((x : E) : E ⧸ N) ∈ q.ker := x.property
    rw [hbot, Subgroup.mem_bot,QuotientGroup.eq_one_iff] at he
    exact he
  have hc := hxN.2
  rw [Subgroup.orderOf_coe,hx,Nat.coprime_self] at hc
  exact h.admissible.1.ne_one hc

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
