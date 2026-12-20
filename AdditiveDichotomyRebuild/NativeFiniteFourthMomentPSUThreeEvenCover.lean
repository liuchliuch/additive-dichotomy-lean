import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUCover
import CFSG.LocalAnalysis.ShultStronglyClosedTI.UnitaryCentralCover

/-! Axiom's rank-one even-unitary theorem applied to the two-primary
quotient of the actual perfect layer. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple CFSG.Blueprint CFSG.Open.StatedAPI
open CFSG.LieType.Steinberg.CentralExt.CoprimeSplit

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

/-- The kernel of the actual perfect layer has odd order for every
even-field PSU(3) simple socle. -/
theorem psu_three_socleLift_kernel_coprime_two {G : Type} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {f : ℕ}
    (h : LieModel A.simpleSubgroup .PSU 3 2 f) :
    Nat.Coprime 2 (Nat.card (socleLiftProjection A).ker) := by
  let E := socleLift A
  let π := socleLiftProjection A
  have : Group.IsPerfect E := socleLift_perfect A
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := copPart 2 π.ker (socleLiftProjection_ker_central A)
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
  have hpq : IsPGroup 2 q.ker := by
    rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨n,hn⟩ := exists_pow_prime_pow_mem_copPart (p := 2)
      (socleLiftProjection_ker_central A) (show π y = 1 from hx)
    refine ⟨n,Subtype.ext ?_⟩
    rw [Subgroup.coe_pow,Subgroup.coe_one,← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff]
    exact hn
  have : Group.IsPerfect (E ⧸ N) :=
    Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  have hf : 2 ≤ f := by
    obtain ⟨_,hf,_,hne⟩ := h.admissible
    by_contra! hlt
    obtain rfl : f = 1 := by omega
    exact hne (by decide)
  obtain ⟨_,K,hK,hFin,hCard,⟨e⟩⟩ := h.statedClassicalModel_of_ne_zero (by decide)
  let : Field K := hK
  let : Finite K := hFin
  let : Fintype K := Fintype.ofFinite K
  have hF : Nat.card K = 2^(2*f) := by rw [hCard,←pow_mul,mul_comm]
  let : CharP K 2 := charP_of_card_eq_prime_pow (f := 2*f)
    (by rw [← Nat.card_eq_fintype_card,hF])
  let e' : A.simpleSubgroup ≃*
      CFSG.Open.GLAProj (CFSG.Open.GLASUGroup (Fin 3) K (2^f)) := e
  let r := e'.toMonoidHom.comp q
  have hKern : r.ker = q.ker := MonoidHom.ker_comp_of_injective q e'.toMonoidHom e'.injective
  have hr := (CFSG.ShultStronglyClosedTI.even_unitary_three_perfect_central_two_cover_trivial
    f hf hF r (e'.surjective.comp hq) (hKern.symm ▸ hqc) (hKern.symm ▸ hpq)).1
  have hbot : q.ker = ⊥ := hKern.symm.trans hr
  rw [h.admissible.1.coprime_iff_not_dvd]
  intro hd
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 2 hd
  have hxN : (x : E) ∈ N := by
    have he : ((x : E) : E ⧸ N) ∈ q.ker := x.property
    rw [hbot, Subgroup.mem_bot,QuotientGroup.eq_one_iff] at he
    exact he
  have hc := hxN.2
  rw [Subgroup.orderOf_coe,hx,Nat.coprime_self] at hc
  exact h.admissible.1.ne_one hc


end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
