import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSymplectic
import CFSG.LieType.Chevalley.GraphFixedSchreier
import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierLinearTwoAllFields
import CFSG.Walter.PSL2Facts.Even

/-! A primitive binary prime of sufficiently large period cannot divide
the outer automorphism group of the characteristic-two twisted E₆ model. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module CFSG.Timmesfeld CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification.CatalogueSchreierLinearTwo CFSG.GorensteinWalter
open scoped MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

private theorem large_twisted_primitive_prime {r e : ℕ} (he : 0 < e)
    (hr : IsPrimitivePrimeDivisor r e) : e < r := by
  let : Fact r.Prime := ⟨hr.prime⟩
  have hz : (2 : ZMod r) ≠ 0 := fun h =>
    hr.ne_two he ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp h))
  have h := ZMod.orderOf_dvd_card_sub_one hz
  rw [orderOf_two_of_primitive_prime he hr] at h
  have hl := Nat.le_of_dvd (by have := hr.prime.two_le; omega : 0 < r-1) h
  omega

private theorem no_primitive_prime_orbit_rank_one_aut
    {K : Type} [Field K] [Finite K] [CharP K 2] (σ : K ≃+* K)
    (i : Fin TwistTag.E6.foldedTag.rank) {k r e : ℕ}
    (hK : Nat.card K = 2^k) (hGap : 2*k < e) (hr : IsPrimitivePrimeDivisor r e) :
    ¬ r ∣ Nat.card (MulAut (orbitRankOneHomFixed .E6 K σ.toRingHom i).range) := by
  let F := ↥(orbitField .E6 K σ.toRingHom i)
  let : Algebra (ZMod 2) F := ZMod.algebra F 2
  let : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  let g := finrank (ZMod 2) F
  have hFg : Nat.card F = 2^g := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
  have hgpos : 0 < g := Module.finrank_pos
  have hcard := Nat.card_le_card_of_injective (fun x : F => (x : K)) Subtype.val_injective
  rw [hFg,hK] at hcard
  have hgk := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hcard
  let ρ := orbitRankOneHomFixed .E6 K σ.toRingHom i
  have hρ : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨a,ha,hx'⟩ := orbitRankOneHomFixed_ker x hx
    have ha' : (a : F)^2 = 1 := by rw [← Units.val_pow_eq_pow_val,ha,Units.val_one]
    have ha1 : (a : F) = 1 := CharTwo.sq_injective (by simpa using ha')
    apply Subtype.ext
    rw [hx',ha1,one_smul]
    rfl
  let equiv := (CFSG.Walter.psl2MulEquivSL2OfCharTwo (K := F)).trans (MonoidHom.ofInjective hρ)
  have hAut : Nat.card (MulAut ρ.range) = 2^g*((2^g)^2-1)*g := by
    rw [← Nat.card_congr (MulAut.congr equiv).toEquiv,
      ← Nat.card_congr (semilinearEquivAut F).toEquiv,SemidirectProduct.card,pgl2_card_formula,
      hFg,(card_ringAut_and_isCyclic Nat.prime_two F hFg).1]
  have he : 0 < e := by omega
  have hrlarge := large_twisted_primitive_prime he hr
  change ¬ r ∣ Nat.card (MulAut ρ.range)
  rw [hAut]
  intro h
  rcases hr.prime.dvd_mul.mp h with h' | hg
  · rcases hr.prime.dvd_mul.mp h' with hp | hPer
    · exact hr.ne_two he ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp
        (hr.prime.dvd_of_dvd_pow hp))
    · rw [← pow_mul] at hPer
      have hdvd := (hr.dvd_sub_one_iff he (g*2)).mp hPer
      exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < g*2) (by omega : g*2 < e)) hdvd
  · exact (Nat.not_dvd_of_pos_of_lt hgpos (by omega)) hg

/-- The period bound uses the full extension field. A prime of larger
binary period does not occur in the outer group. -/
theorem no_large_primitive_prime_outside_twisted_E6
    {K : Type} [Field K] [Finite K] [CharP K 2] (σ : K ≃+* K)
    {k r e : ℕ} (hK : Nat.card K = 2^k) (hGap : 2*k < e) (hr3 : 3 < r)
    (hr : IsPrimitivePrimeDivisor r e) :
    ¬ r ∣ Nat.card (Outer (graphFixedRootGroup .E6 K σ.toRingHom)) := by
  let C := graphFixedRootGroup .E6 K σ.toRingHom
  let S := graphFixedUnipotentStabilizer .E6 K σ.toRingHom
  let π : S →* Outer C := (QuotientGroup.mk' (inner C)).comp S.subtype
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨w₀, hw₀⟩ := Finite.exists_max (coxeterSystem TwistTag.E6.tag).length
  have hopp := (exceptional_fixed_Sylow_opposition .E6 K 2 σ w₀ hw₀).2.2.2.2.2
  have hπ : Function.Surjective π := by
    intro u
    obtain ⟨α,rfl⟩ := QuotientGroup.mk'_surjective (inner C) u
    obtain ⟨c,β,hU,hV,rfl⟩ := hopp α
    refine ⟨⟨β,⟨hU,hV⟩⟩,?_⟩
    have hc : MulAut.conj c ∈ inner C := ⟨c,rfl⟩
    change QuotientGroup.mk' _ β = QuotientGroup.mk' _ (MulAut.conj c*β)
    rw [map_mul,QuotientGroup.mk'_apply _ (MulAut.conj c),
      (QuotientGroup.eq_one_iff _).mpr hc,one_mul]
  obtain ⟨-,⟨φ,hφ⟩,-,-⟩ := diagram_fixed_intrinsic_simple_pairs .E6 K σ
  intro hrOut
  let : Fact r.Prime := ⟨hr.prime⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' r
    (hrOut.trans (Subgroup.card_dvd_of_surjective hπ))
  have hxφ : φ x = 1 := by
    apply orderOf_eq_one_iff.mp
    have hdvd := hx ▸ (orderOf_map_dvd φ x)
    rcases (Nat.dvd_prime hr.prime).mp hdvd with he | he
    · exact he
    · exfalso
      have hh := orderOf_dvd_natCard (φ x)
      rw [he,Nat.card_perm,Nat.card_eq_fintype_card (α := Fin TwistTag.E6.foldedTag.rank),
        Fintype.card_fin] at hh
      change r ∣ 2^3*3 at hh
      rcases hr.prime.dvd_mul.mp hh with h | h
      · exact (by omega : r ≠ 2) ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp
          (hr.prime.dvd_of_dvd_pow h))
      · exact (Nat.not_dvd_of_pos_of_lt (by decide) hr3) h
  let x₀ : φ.ker := ⟨x,hxφ⟩
  have hx₀ : orderOf x₀ = r := (Subgroup.orderOf_coe x₀).symm.trans hx
  let ι := S.subtype.comp φ.ker.subtype
  have hfix : ∀ a : φ.ker,
      PermutesSimpleOrbitGroups .E6 K σ.toRingHom (ι a) 1 := by
    intro a
    have h := hφ a.val
    have ha : φ a.val = 1 := a.property
    rwa [ha] at h
  have hx₁ : ι x₀ = 1 := by
    apply eq_one_of_forall_apply_eq (iSup_range_orbitRankOneHomFixed σ.surjective)
    intro i y hy
    let H := (orbitRankOneHomFixed .E6 K σ.toRingHom i).range
    have hMap : ∀ a : φ.ker, H.map (ι a).toMonoidHom = H := by
      intro a
      change (orbitRankOneHomFixed .E6 K σ.toRingHom i).range.map (ι a).toMonoidHom = _
      rw [range_eq_sl2RootX_sup_sl2RootY,Subgroup.map_sup,
        sl2RootX_orbitRankOneHomFixed,sl2RootY_orbitRankOneHomFixed,
        (hfix a i).1,(hfix a i).2]
      change (orbitXSubgroup .E6 K σ.toRingHom i).subgroupOf C ⊔
        (orbitYSubgroup .E6 K σ.toRingHom i).subgroupOf C = H
      rw [← sl2RootX_orbitRankOneHomFixed,← sl2RootY_orbitRankOneHomFixed,
        ← range_eq_sl2RootX_sup_sl2RootY]
    let θ := restrictMulAut ι H hMap
    have hθ : θ x₀ = 1 := by
      apply orderOf_eq_one_iff.mp
      have hh := hx₀ ▸ (orderOf_map_dvd θ x₀)
      rcases (Nat.dvd_prime hr.prime).mp hh with he | he
      · exact he
      · exact (no_primitive_prime_orbit_rank_one_aut σ i hK hGap hr
          (he ▸ orderOf_dvd_natCard (θ x₀))).elim
    have hh := congrArg (fun a : MulAut H => ((a ⟨y,hy⟩ : H) : C)) hθ
    exact hh
  have hxone : x = 1 := Subtype.ext hx₁
  rw [hxone,orderOf_one] at hx
  exact hr.prime.ne_one hx.symm

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
