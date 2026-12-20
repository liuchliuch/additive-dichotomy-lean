import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSU
import CFSG.LocalAnalysis.ComponentInitial.UnitaryEvenCover
import CFSG.LocalAnalysis.ComponentInitial.UnitaryOddCover
import CFSG.LieType.Steinberg.CentralExt.CoprimeSplit

/-! On the actual perfect lift of a large PSU_n(2) socle, the central
kernel has odd order.  The two CFSG central-cover theorems handle even
and odd n, after quotienting the kernel's odd part. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeResidualTensorFactorsCentral
open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LieType.Steinberg.CentralExt.CoprimeSplit
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G]

/-- The literal perfect layer inside the original linear group. -/
abbrev socleLift (A : AlmostSimpleData (G ⧸ Subgroup.center G)) : Subgroup G :=
  derivedLift (QuotientGroup.mk' (Subgroup.center G)) A.simpleSubgroup

private theorem socle_perfect (A : AlmostSimpleData (G ⧸ Subgroup.center G)) :
    Group.IsPerfect A.simpleSubgroup := by
  have := A.simple
  exact simple_perfect _ A.nonabelian

theorem socleLift_perfect (A : AlmostSimpleData (G ⧸ Subgroup.center G)) :
    Group.IsPerfect (socleLift A) := by
  have := A.minimalNormal.1
  have := socle_perfect A
  apply derivedLift_perfect _ (QuotientGroup.mk'_surjective _) _ A.simpleSubgroup
  rw [QuotientGroup.ker_mk']

private theorem socleLift_map (A : AlmostSimpleData (G ⧸ Subgroup.center G)) :
    (socleLift A).map (QuotientGroup.mk' (Subgroup.center G)) = A.simpleSubgroup := by
  have := socle_perfect A
  exact map_derivedLift _ (QuotientGroup.mk'_surjective _) A.simpleSubgroup

/-- Projection of the actual perfect layer onto the actual simple socle. -/
def socleLiftProjection (A : AlmostSimpleData (G ⧸ Subgroup.center G)) :
    socleLift A →* A.simpleSubgroup :=
  MulEquiv.subgroupCongr (socleLift_map A) |>.toMonoidHom.comp
    ((QuotientGroup.mk' (Subgroup.center G)).subgroupMap (socleLift A))

theorem socleLiftProjection_surjective (A : AlmostSimpleData (G ⧸ Subgroup.center G)) :
    Function.Surjective (socleLiftProjection A) :=
  (MulEquiv.subgroupCongr (socleLift_map A)).surjective.comp (MonoidHom.subgroupMap_surjective _ _)

theorem socleLiftProjection_ker_central (A : AlmostSimpleData (G ⧸ Subgroup.center G)) :
    (socleLiftProjection A).ker ≤ Subgroup.center (socleLift A) := by
  intro x hx
  have hq : QuotientGroup.mk' (Subgroup.center G) x.val = 1 := congrArg Subtype.val hx
  have hz : x.val ∈ Subgroup.center G := (QuotientGroup.eq_one_iff _).mp hq
  exact Subgroup.mem_center_iff.mpr (fun y => Subtype.ext (Subgroup.mem_center_iff.mp hz y.val))

private theorem psu_two_perfect_central_two_kernel_eq_bot {E : Type*} [Group E] [Finite E]
    [Group.IsPerfect E] {K : Type} [Group K] [Finite K] {n : ℕ}
    (hn : 8 ≤ n) (hK : LieModel K .PSU n 2 1) (f : E →* K)
    (hf : Function.Surjective f) (hc : f.ker ≤ Subgroup.center E) (hp : IsPGroup 2 f.ker) :
    f.ker = ⊥ := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨r, hr⟩ := he
    have heq : n = 2 * r := by omega
    rw [heq] at hK
    exact (even_even_dimensional_unitary_prime_field_central_two_cover_trivial f hf hc hp
      (by omega) hK).1
  · obtain ⟨r, hr⟩ := ho
    rw [hr] at hK
    exact (even_odd_dimensional_unitary_prime_field_central_two_cover_trivial f hf hc hp
      (by omega) hK).1

/-- An actual perfect central cover of the large binary unitary family
has odd kernel.  This uses the CFSG coprime part of the given kernel. -/
theorem psu_two_perfect_central_kernel_coprime {E : Type*} [Group E] [Finite E]
    [Group.IsPerfect E] {K : Type} [Group K] [Finite K] {n : ℕ}
    (hn : 8 ≤ n) (hK : LieModel K .PSU n 2 1) (f : E →* K)
    (hf : Function.Surjective f) (hc : f.ker ≤ Subgroup.center E) :
    Nat.Coprime 2 (Nat.card f.ker) := by
  let N := copPart 2 f.ker hc
  let g : E ⧸ N →* K := QuotientGroup.lift N f (fun _ hx => hx.1)
  have hg_mk (x : E) : g (x : E ⧸ N) = f x := rfl
  have hg : Function.Surjective g := fun y => by
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨(x : E ⧸ N), rfl⟩
  have hgc : g.ker ≤ Subgroup.center (E ⧸ N) := by
    intro x hx
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    refine Subgroup.mem_center_iff.mpr fun t => ?_
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective t
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      Subgroup.mem_center_iff.mp (hc (show f y = 1 from hx)) z]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpg : IsPGroup 2 g.ker := by
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨a, ha⟩ := exists_pow_prime_pow_mem_copPart (p := 2) hc (show f y = 1 from hx)
    refine ⟨a, Subtype.ext ?_⟩
    rw [Subgroup.coe_pow, Subgroup.coe_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ha
  have : Group.IsPerfect (E ⧸ N) :=
    Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  have hb := psu_two_perfect_central_two_kernel_eq_bot hn hK g hg hgc hpg
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  intro hd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 hd
  have hxN : (x : E) ∈ N := by
    have he : ((x : E) : E ⧸ N) ∈ g.ker := x.property
    rw [hb, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at he
    exact he
  have hodd := hxN.2
  rw [Subgroup.orderOf_coe, hx] at hodd
  exact (by decide : ¬ Nat.Coprime 2 2) hodd

/-- The odd-kernel conclusion applies to the original linear socle lift. -/
theorem socleLiftProjection_kernel_coprime_psu_two [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {n : ℕ} (hn : 8 ≤ n) (hK : LieModel K .PSU n 2 1) :
    Nat.Coprime 2 (Nat.card (socleLiftProjection A).ker) := by
  have : Finite K := Finite.of_injective e.symm e.symm.injective
  have := socleLift_perfect A
  let f := e.toMonoidHom.comp (socleLiftProjection A)
  have hker : f.ker = (socleLiftProjection A).ker := by
    ext x
    exact e.map_eq_one_iff
  rw [← hker]
  exact psu_two_perfect_central_kernel_coprime hn hK f
    (e.surjective.comp (socleLiftProjection_surjective A))
    (hker.symm ▸ socleLiftProjection_ker_central A)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
