import AdditiveDichotomyRebuild.NativePauliTransitiveCorePrimitiveRank
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSymplectic
import CFSG.Timmesfeld.Orders.ExceptionalUntwisted
import CFSG.LieType.Chevalley.ExceptionalG2F4ModelSchreier
import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogG2EvenAutomorphisms

/-! The actual prime-width Pauli socle cannot have an even-field G₂ model. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module CFSG.Timmesfeld CFSG.Blueprint
open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds
open GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The concrete even G₂ order, outer group, and binary half-dimension
bound, with no primality premise on the ambient half-dimension. -/
theorem even_g2_binary_order_data
    {N V : Type} [Group N] [Finite N] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {d f : ℕ} (hmodel : LieModel N .G2 0 2 f) (hV : finrank (ZMod 2) V = 2*d)
    (ρ : N →* (V ≃ₗ[ZMod 2] V)) (hρ : Function.Injective ρ) :
    Nat.card N = (2^f)^6*((2^f)^6-1)*((2^f)^2-1) ∧
    Nat.card (Outer N) = f ∧ 3*f ≤ d := by
  have hmod := (hmodel.chevalleyExceptionalModel (by decide)).2
  have hf := hmodel.admissible.2.1
  have hf2 : 2 ≤ f := by
    have hq := hmodel.admissible.2.2.2
    by_contra h
    have : f = 1 := by omega
    subst f
    norm_num at hq
  have hcard : Nat.card N = (2^f)^6*((2^f)^6-1)*((2^f)^2-1) :=
    CFSG.Timmesfeld.ExceptionalOrders.card_of_untwistedChevalleyModel_G2 hmod
  have hout : Nat.card (Outer N) = f := by
    obtain ⟨K,hKfield,hKfin,hK,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup .G2 hmod
    let : Field K := hKfield
    let : Finite K := hKfin
    obtain ⟨-,Θ,-,hΘ,hker,-⟩ :=
      CFSG.ComponentClassification.UnbalancedCatalog.even_G2_exact_automorphism_normal_form
        hf2 K hK
    change Θ.ker = inner (adjointGroup .G2 K) at hker
    rw [Nat.card_congr (equivalence e).toEquiv]
    calc
      Nat.card (Outer (adjointGroup .G2 K)) = Nat.card (K ≃+* K) :=
        Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective Θ hΘ)).toEquiv
      _ = f := (card_ringAut_and_isCyclic Nat.prime_two K hK).1
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 6*f) (by omega) (by omega)
  let : Fact r.Prime := ⟨hr.prime⟩
  have hrN : r ∣ Nat.card N := by
    rw [hcard,← pow_mul,Nat.mul_comm f 6]
    exact (dvd_mul_of_dvd_right hr.dvd _).trans (dvd_mul_right _ _)
  have hrR : r ∣ Nat.card ρ.range := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hρ).toEquiv]
    exact hrN
  have hlarge := orderOf_two_le_finrank_of_dvd_card ρ.range (hr.ne_two (by omega)) hrR
  rw [orderOf_two_of_primitive_prime (by omega) hr,hV] at hlarge
  exact ⟨hcard,hout,by omega⟩

theorem no_even_G2_of_rank_primitive_aut
    {N V : Type} [Group N] [Finite N] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {d f q k : ℕ} (hp : d.Prime) (hd : 3 < d) (hmodel : LieModel N .G2 0 2 f)
    (hV : finrank (ZMod 2) V = 2*d)
    (hk : 0 < k) (hdk : d ∣ k) (hq : IsPrimitivePrimeDivisor q k)
    (hAut : q ∣ Nat.card (MulAut N))
    (ρ : N →* (V ≃ₗ[ZMod 2] V)) (hρ : Function.Injective ρ) : False := by
  obtain ⟨hcard,hout,hbound⟩ := even_g2_binary_order_data hmodel hV ρ hρ
  have hf := hmodel.admissible.2.1
  have hfd : f < d := by omega
  have hq2 := hq.ne_two hk
  have hqLarge := prime_gt_double_of_primitive_rank_order (hp.odd_of_ne_two (by omega)) hk hdk hq
  have hqO : ¬ q ∣ Nat.card (Outer N) := by
    rw [hout]
    exact Nat.not_dvd_of_pos_of_lt hf (by omega)
  have hqN := outer_prime_in_group hq.prime hqO hAut
  rw [hcard] at hqN
  have hnot (j : ℕ) (hj : j = 2 ∨ j = 6) : ¬ q ∣ (2^f)^j-1 := by
    intro hqj
    rw [← pow_mul] at hqj
    have hper := (hq.dvd_sub_one_iff (by omega) (f*j)).mp hqj
    have hddiv : d ∣ f*j := hdk.trans hper
    have hdivj := (hp.dvd_mul.mp hddiv).resolve_left (Nat.not_dvd_of_pos_of_lt hf hfd)
    have hdiv6 : d ∣ 2*3 := by
      rcases hj with rfl | rfl
      · exact hdivj.trans (dvd_mul_right _ _)
      · exact hdivj
    rcases hp.dvd_mul.mp hdiv6 with he | he
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) he
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) he
  have hpow : ¬ q ∣ (2^f)^6 := fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq.prime Nat.prime_two).mp
      (hq.prime.dvd_of_dvd_pow (hq.prime.dvd_of_dvd_pow h)))
  exact (hnot 6 (Or.inr rfl))
    ((hq.prime.dvd_mul.mp ((hq.prime.dvd_mul.mp hqN).resolve_right
      (hnot 2 (Or.inl rfl)))).resolve_left hpow)

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- Exclude every even-characteristic G₂ model of the actual simple
normal Pauli socle. -/
theorem actualPauli_prime_simple_socle_not_even_G2
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ σ : Equiv.Perm (Fin (d+1)), parityWirePermutation b σ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      ∀ f : ℕ, ¬ LieModel N .G2 0 2 f := by
  intro U
  obtain ⟨N,hn,hs,hnot,_,hAut⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hp hd hm
  refine ⟨N,hn,hs,hnot,?_⟩
  intro f h
  let : Finite U := Finite.of_surjective (linearPauliAction s L hN).rangeRestrict
    (linearPauliAction s L hN).rangeRestrict_surjective
  let ι := LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Additive P)
  let ρ := ι.toMonoidHom.comp (U.subtype.comp N.subtype)
  have hρ : Function.Injective ρ := ι.injective.comp (U.subtype_injective.comp N.subtype_injective)
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*d) (by omega) (by omega)
  exact no_even_G2_of_rank_primitive_aut hp hd h (physical_label_dimension s) (by omega)
    (dvd_mul_left d 2) hr (hr.dvd.trans hAut) ρ hρ

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
