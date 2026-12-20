import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOddPSL2
import CFSG.LieType.Ree.SuzukiOrder
import CFSG.LieType.Suzuki.SuzukiOuterCyclic

/-! The wire alternating group supplies a factor three in the order of
the actual simple socle, excluding the Suzuki models. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.ComponentClassification.OuterAutomorphisms

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem not_three_dvd_suzuki_model {N : Type} [Group N] {p f : ℕ}
    (h : SuzukiModel N p f) : ¬ 3 ∣ Nat.card N := by
  obtain ⟨rfl,a,-,K,hK,hfin,rfl,hcard,⟨e⟩⟩ := h
  let : Field K := hK
  let : Finite K := hfin
  rw [Nat.card_congr e.toEquiv,CFSG.LieType.Ree.suzuki_order hcard]
  have hq : 2^(2*a+1) % 3 = 2 := by
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  generalize 2^(2*a+1) = q at hq ⊢
  have hq2 : q^2 % 3 = 1 := by rw [Nat.pow_mod,hq]
  intro hdvd
  rcases Nat.prime_three.dvd_mul.mp hdvd with h | h
  · rcases Nat.prime_three.dvd_mul.mp h with h | h
    · have := Nat.prime_three.dvd_of_dvd_pow h
      omega
    · omega
  · omega

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- The actual simple normal Pauli socle cannot be a Suzuki group. -/
theorem actualPauli_prime_simple_socle_not_suzuki
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ (¬ IsMulCommutative N) ∧
      ∀ p f : ℕ, ¬ SuzukiModel N p f := by
  intro U
  obtain ⟨N,hn,hs,hna,hfaith,-⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hp hd hm
  refine ⟨N,hn,hs,hna,?_⟩
  intro p f h
  have hd6 : 6 ≤ d+1 := by
    by_contra ht
    have : d = 4 := by omega
    subst d
    exact (by decide : ¬ (4 : ℕ).Prime) hp
  let : N.Normal := hn
  let : Finite U := Finite.of_surjective (linearPauliAction s L hN).rangeRestrict
    (linearPauliAction s L hN).rangeRestrict_surjective
  let : IsCyclic (Outer N) :=
    (CFSG.LieType.Suzuki.Suzuki_model_and_perfect_cover_outer_cyclicity.{0} N p f h).1.1
  let : Group.IsSolvable (Outer N) := Group.isSolvable_of_comm ((inferInstance : IsMulCommutative (Outer N)).is_comm.comm)
  obtain ⟨a,ha⟩ := actualPauli_alternating_embeds_faithful_normal
    s L hN hperm (by omega) N hfaith
  have hE := Subgroup.card_subgroup_dvd_card (CFSG.SectionRank.sylowThreeAlt hd6)
  rw [CFSG.SectionRank.card_sylowThreeAlt] at hE
  exact not_three_dvd_suzuki_model h
    ((by decide : 3 ∣ 3^2).trans (hE.trans (Subgroup.card_dvd_of_injective a ha)))

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
