import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryFactorPeriod
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenG2

/-! The actual binary primitive period excludes the even G₂ family
at the power-of-two logical widths used by the V4 argument. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open NativeBinaryGLCocycle NativePauliTransitiveCore Module
open NativeCentralFittingResidualSocle NativeSocleSimpleFactorsProduct
open CFSG.Blueprint CFSG.Timmesfeld
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- The full primitive period forces (d=3f) in the even G₂ family. -/
theorem even_g2_rank_eq_three_mul_field_of_primitive_period
    {N : Type} [Group N] [Finite N] {d f q : ℕ} (hd : 0 < d)
    (hq : IsPrimitivePrimeDivisor q (2*d)) (hm : LieModel N .G2 0 2 f)
    (hA : q ∣ Nat.card (MulAut N))
    (ρ : N →* HyperbolicLinear d) (hρ : Function.Injective ρ) :
    d = 3*f := by
  let : Finite (HyperbolicSpace d) := Module.finite_of_finite (ZMod 2)
  have hV : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  obtain ⟨hcard,hout,hbound⟩ := even_g2_binary_order_data hm hV ρ hρ
  have hf := hm.admissible.2.1
  have hqgt := primitive_prime_gt_binary_dimension hd hq
  have hqN := outer_prime_in_group hq.prime (by
    rw [hout]
    exact Nat.not_dvd_of_pos_of_lt hf (by omega)) hA
  rw [hcard] at hqN
  have hpow : ¬ q ∣ (2^f)^6 := fun h =>
    (hq.ne_two (by omega)) ((Nat.prime_dvd_prime_iff_eq hq.prime Nat.prime_two).mp
      (hq.prime.dvd_of_dvd_pow (hq.prime.dvd_of_dvd_pow h)))
  have hs : ∃ j : ℕ, (j = 1 ∨ j = 3) ∧ q ∣ (2^f)^(2*j)-1 := by
    rcases hq.prime.dvd_mul.mp hqN with h | h
    · exact ⟨3,Or.inr rfl,(hq.prime.dvd_mul.mp h).resolve_left hpow⟩
    · exact ⟨1,Or.inl rfl,h⟩
  obtain ⟨j,hj,hqj⟩ := hs
  rw [← pow_mul] at hqj
  have hper := (hq.dvd_sub_one_iff (by omega) _).mp hqj
  have hdvd : d ∣ f*j := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm f 2 j] using hper)
  have hle := Nat.le_of_dvd (Nat.mul_pos hf (by omega : 0 < j)) hdvd
  have hl := Nat.mul_le_mul_left f (show j ≤ 3 by omega)
  omega

/-- No intrinsic simple factor of the actual minimal normal group can
have the even G₂ model at a dyadic width. -/
theorem no_even_g2_factor_of_transitive_dyadic {d : ℕ} (hd : 3 < d)
    (hpow : ∃ a : ℕ, d = 2^a)
    (Q : Subgroup (HyperbolicLinear d))
    (hTrans : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] [Group.IsPerfect N] (hmin : MinimalNormal N)
    (i : Factor N) (f : ℕ) : ¬ LieModel i.val .G2 0 2 f := by
  intro hm
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d))
    DFunLike.coe_injective
  obtain ⟨q,hq,g,hg⟩ := exists_primitive_period_element_of_transitive hd Q hTrans
  have hF := factorization_of_perfect_minimal_normal N hmin
  have hqa := primitive_period_divides_factor_aut (by omega) hq Q N hF g hg i
  let ρ := Q.subtype.comp (N.subtype.comp i.val.subtype)
  have hρ : Function.Injective ρ :=
    Q.subtype_injective.comp (N.subtype_injective.comp i.val.subtype_injective)
  have h := even_g2_rank_eq_three_mul_field_of_primitive_period (by omega) hq hm hqa ρ hρ
  obtain ⟨a,ha⟩ := hpow
  have hdvd : 3 ∣ (2:ℕ)^a := ⟨f,ha.symm.trans h⟩
  have he := Nat.prime_eq_prime_of_dvd_pow Nat.prime_three Nat.prime_two hdvd
  omega

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
