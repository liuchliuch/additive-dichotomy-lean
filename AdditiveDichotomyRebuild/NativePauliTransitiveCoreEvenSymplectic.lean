import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOddPSL2
import AdditiveDichotomyRebuild.NativeCFSGSymplecticModularDegreesPrime
import CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds.Toolkit
import AdditiveDichotomyRebuild.NativePauliTransitiveCorePrimeCandidates
import CFSG.LocalAnalysis.ComponentInitial.SymplecticPerfectCoverOuterPrime
import CFSG.LocalAnalysis.ComponentInitial.BinarySymplecticSixCoverModel

/-! An even-characteristic symplectic simple normal subgroup forces the
full binary symplectic image in the actual prime-width Pauli quotient. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
open CFSG.Assembly.LowTwoRank CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag
open CFSG.ComponentClassification.OuterAutomorphisms CFSG.Timmesfeld
open CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds
open scoped BigOperators MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance primePauliSymplecticPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem two_not_dvd_binary_factor {n : ℕ} (hn : 0 < n) : ¬ 2 ∣ 2^n-1 := by
  intro h
  have he := Nat.dvd_sub (dvd_pow_self 2 hn.ne') h
  rw [Nat.sub_sub_self Nat.one_le_two_pow] at he
  exact (by decide : ¬ 2 ∣ (1:ℕ)) he

private theorem two_gcd_binary_factor {f : ℕ} (hf : 0 < f) :
    Nat.gcd 2 (2^f-1) = 1 := by
  rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_left 2 (2^f-1)) with h | h
  · exact h
  · have ht := Nat.gcd_dvd_right 2 (2^f-1)
    rw [h] at ht
    exact (two_not_dvd_binary_factor hf ht).elim

def char_two_statedSp_equiv_proj {K : Type} [Field K] [CharP K 2] (a : ℕ) :
    StatedSp a K ≃* StatedProj (StatedSp a K) := by
  let Q := (StatedScalars (Fin a ⊕ Fin a) K).subgroupOf (StatedSp a K)
  let π := QuotientGroup.mk' Q
  refine MulEquiv.ofBijective π ⟨?_,QuotientGroup.mk'_surjective _⟩
  apply (MonoidHom.ker_eq_bot_iff π).mp
  rw [QuotientGroup.ker_mk']
  exact CFSG.Open.StatedAPI.statedScalars_subgroupOf_statedSp_eq_bot

theorem orderOf_two_of_primitive_prime {q k : ℕ} (hk : 0 < k)
    (hq : IsPrimitivePrimeDivisor q k) : orderOf (2 : ZMod q) = k := by
  have hpow (n : ℕ) : q ∣ 2^n-1 ↔ (2 : ZMod q)^n = 1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    exact sub_eq_zero
  have hq1 := (hpow _).mp hq.dvd
  have hle := Nat.le_of_dvd hk (orderOf_dvd_of_pow_eq_one hq1)
  have hpos := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,hq1⟩)
  exact Nat.le_antisymm hle (Nat.le_of_dvd hpos
    ((hq.dvd_sub_one_iff hk _).mp ((hpow _).mpr (pow_orderOf_eq_one _))))

theorem outer_prime_in_group {N : Type} [Group N] [Finite N] {q : ℕ}
    (hq : q.Prime) (hout : ¬ q ∣ Nat.card (Outer N))
    (hdiv : q ∣ Nat.card (MulAut N)) : q ∣ Nat.card N := by
  let : Finite (MulAut N) := Finite.of_injective (fun g : MulAut N => (g : N → N))
    DFunLike.coe_injective
  rw [← (inner N).card_mul_index] at hdiv
  change q ∣ Nat.card (inner N) * Nat.card (Outer N) at hdiv
  exact ((hq.dvd_mul.mp hdiv).resolve_right hout).trans
    (Subgroup.card_range_dvd (MulAut.conj : N →* MulAut N))

/-- A faithful binary representation of a characteristic-two
symplectic group has half-dimension at least its rank times field degree. -/
theorem symplectic_product_rank_le_of_faithful
    {K V : Type} [Field K] [Finite K] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {a f d : ℕ} (hK : Nat.card K = 2^f) (hd : 3 < d)
    (σ : StatedSp a K →* (V ≃ₗ[ZMod 2] V)) (hσ : Function.Injective σ)
    (hV : Module.finrank (ZMod 2) V = 2*d) : a*f ≤ d := by
  by_cases hlarge : 4 ≤ a*f
  · obtain ⟨r,hr,hr2,hord,hrdiv⟩ :=
      NativeCFSGSymplecticModularDegrees.exists_dimension_prime hK hlarge
    let : Fact r.Prime := ⟨hr⟩
    have hle := orderOf_two_le_finrank_of_dvd_card σ.range hr2 (by
      rw [← Nat.card_congr (MonoidHom.ofInjective hσ).toEquiv]
      exact hrdiv)
    rw [hord,Nat.mul_assoc,hV] at hle
    omega
  · omega

/-- A primitive divisor of the symplectic group's own order forces
its rank-field product to fill the binary action. This includes rank one. -/
theorem even_symplectic_product_rank_of_order {N K V : Type} [Group N] [Finite N]
    [Field K] [Finite K] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {a f d q : ℕ} (hf : 1 ≤ f) (hK : Nat.card K = 2^f)
    (hd : 3 < d) (hq : IsPrimitivePrimeDivisor q (2*d))
    (e : N ≃* StatedSp a K) (hqN : q ∣ Nat.card N)
    (ρ : N →* (V ≃ₗ[ZMod 2] V)) (hρ : Function.Injective ρ)
    (hV : Module.finrank (ZMod 2) V = 2*d) : a*f = d := by
  have haf := symplectic_product_rank_le_of_faithful hK hd (ρ.comp e.symm.toMonoidHom)
    (hρ.comp e.symm.injective) hV
  have hqp := hq.prime
  let : Fact q.Prime := ⟨hqp⟩
  have hq2 := hq.ne_two (by omega : 0 < 2*d)
  rw [Nat.card_congr e.toEquiv,card_statedSp,hK,← pow_mul] at hqN
  have hqprod := (hqp.dvd_mul.mp hqN).resolve_left fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h))
  obtain ⟨j,hj,hqd⟩ := ((Nat.prime_iff.mp hqp).dvd_finsetProd_iff _).mp hqprod
  rw [← pow_mul] at hqd
  have hex := (hq.dvd_sub_one_iff (by omega) _).mp hqd
  have hdiv : d ∣ f*j := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm f 2 j] using hex)
  have hjpos := (Finset.mem_Icc.mp hj).1
  have hjrank := (Finset.mem_Icc.mp hj).2
  have hdj : d ≤ f*j := Nat.le_of_dvd (Nat.mul_pos hf hjpos) hdiv
  have hja : f*j ≤ a*f := by
    rw [Nat.mul_comm a f]
    exact Nat.mul_le_mul_left f hjrank
  exact le_antisymm haf (hdj.trans hja)


/-- A primitive prime period of the actual binary action forces the
symplectic rank times the field degree to equal half its dimension. -/
theorem even_symplectic_product_rank {N K V : Type} [Group N] [Finite N]
    [Field K] [Finite K] [CharP K 2] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {a f d q : ℕ}
    (ha : 2 ≤ a) (hf : 1 ≤ f) (hK : Nat.card K = 2^f)
    (hd : 3 < d) (hq : IsPrimitivePrimeDivisor q (2*d))
    (e : N ≃* StatedProj (StatedSp a K))
    (hAut : q ∣ Nat.card (MulAut N))
    (ρ : N →* (V ≃ₗ[ZMod 2] V)) (hρ : Function.Injective ρ)
    (hV : Module.finrank (ZMod 2) V = 2*d) :
    a*f = d := by
  let pi := char_two_statedSp_equiv_proj (K := K) a
  let E := e.trans pi.symm
  let σ := ρ.comp E.symm.toMonoidHom
  have hσ : Function.Injective σ := hρ.comp E.symm.injective
  have haf := symplectic_product_rank_le_of_faithful hK hd σ hσ hV
  have hfd : f < d := by
    have h₂ := Nat.mul_le_mul_right f ha
    omega
  have hqp := hq.prime
  let : Fact q.Prime := ⟨hqp⟩
  have hq2 := hq.ne_two (by omega : 0 < 2*d)
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hdiv := (ZMod.natCast_eq_zero_iff 2 q).mp hz
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hdiv)
  have hord := orderOf_two_of_primitive_prime (by omega : 0 < 2*d) hq
  have hqper := ZMod.orderOf_dvd_card_sub_one hne
  rw [hord] at hqper
  have hqsize := Nat.le_of_dvd (by have := hqp.two_le; omega : 0 < q-1) hqper
  have hout : Nat.card (Outer N) ∣ 2*f := by
    rw [Nat.card_congr (equivalence e).toEquiv]
    have h := (SymplecticHigher.outer_card_dvd Nat.prime_two hf hK ha).1
    rw [two_gcd_binary_factor hf,mul_one] at h
    exact h
  have hout' : ¬ q ∣ Nat.card (Outer N) := by
    intro hqout
    have hle := Nat.le_of_dvd (by omega : 0 < 2*f) (hqout.trans hout)
    omega
  have hqN := outer_prime_in_group hqp hout' hAut
  exact even_symplectic_product_rank_of_order hf hK hd hq E hqN ρ hρ hV

/-- Order divisibility of the actual elementary Pauli quotient leaves only
the rank-d symplectic group over the binary field. -/
theorem even_symplectic_rank_and_field {N K V : Type} [Group N] [Finite N]
    [Field K] [Finite K] [CharP K 2] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {a f d : ℕ}
    (ha : 2 ≤ a) (hf : 1 ≤ f) (hK : Nat.card K = 2^f)
    (hp : d.Prime) (hd : 3 < d)
    (e : N ≃* StatedProj (StatedSp a K))
    (hAut : 2^(2*d)-1 ∣ Nat.card (MulAut N))
    (ρ : N →* (V ≃ₗ[ZMod 2] V)) (hρ : Function.Injective ρ)
    (hV : Module.finrank (ZMod 2) V = 2*d) :
    a = d ∧ f = 1 := by
  obtain ⟨q,hq⟩ := exists_isPrimitivePrimeDivisor (k := 2*d) (by omega) (by omega)
  have hdep := even_symplectic_product_rank ha hf hK hd hq e (hq.dvd.trans hAut) ρ hρ hV
  obtain h | h := (Nat.dvd_prime hp).mp (show a ∣ d from ⟨f,hdep.symm⟩)
  · omega
  · subst a
    have hfEq : d*f = d*1 := by simpa only [mul_one] using hdep
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) hfEq⟩

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- The even symplectic candidate already yields the full action on the
original binary Pauli labels. -/
theorem actualPauli_eq_full_of_even_symplectic_socle
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2)
    (N : Subgroup (linearPauliAction s L hN).range)
    (hAut : 2^(2*d)-1 ∣ Nat.card (MulAut N))
    {a f : ℕ} (h : LieModel N .PSp a 2 f) :
    (linearPauliAction s L hN).range = bilinIsometryGroup (form s) := by
  obtain ⟨-,hf,ha,-⟩ := h.admissible
  obtain ⟨-,K,hKfield,hKfin,hK,⟨e⟩⟩ := h.statedClassicalModel_of_ne_zero (by omega)
  let : Field K := hKfield
  let : Finite K := hKfin
  let : CharP K 2 := finite_field_prime_power_characteristic Nat.prime_two hf hK
  let U := (linearPauliAction s L hN).range
  let : Finite U := Finite.of_surjective (linearPauliAction s L hN).rangeRestrict
    (linearPauliAction s L hN).rangeRestrict_surjective
  let ι := LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Additive P)
  let ρ := ι.toMonoidHom.comp (U.subtype.comp N.subtype)
  have hρ : Function.Injective ρ := ι.injective.comp
    (U.subtype_injective.comp N.subtype_injective)
  obtain ⟨haeq,hfeq⟩ := even_symplectic_rank_and_field ha hf hK hp hd e hAut ρ hρ
    (physical_label_dimension s)
  subst a
  subst f
  let : Fintype K := Fintype.ofFinite K
  let φ : K ≃+* ZMod 2 := FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_zmod,hK]
    decide)
  have eN := e.trans ((char_two_statedSp_equiv_proj d).symm.trans
    (BinarySymplecticSix.statedSpCongr φ d))
  exact actualPauli_eq_full_of_prime_candidates s L hN hperm hp hd hm
    (Or.inl ⟨N,⟨eN⟩⟩)

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
