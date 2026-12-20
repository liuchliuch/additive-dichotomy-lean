import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOddDegreeThree
import CFSG.LieType.Ree.SmallReeBorelCosetAction
import CFSG.LieType.Ree.SmallReeModelSchreier
import CFSG.LieType.Ree.SmallReeOuterThreeKernel

/-! The small Ree groups have too small a Sylow two-subgroup, even after
adjoining their outer automorphisms, to contain the actual wire permutations. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
open CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial CFSG.Blueprint
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.LieType.Ree CFSG.LieType.Chevalley

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance smallReePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem ree_power_mod_sixteen (a : ℕ) :
    (3 : ℕ)^(2*a+1) % 16 = 3 ∨ (3 : ℕ)^(2*a+1) % 16 = 11 := by
  induction a with
  | zero => exact Or.inl rfl
  | succ a ih =>
    have h : (3 : ℕ)^(2*(a+1)+1) = 3^(2*a+1)*9 := by
      rw [show 2*(a+1)+1 = (2*a+1)+2 by omega,pow_add]
      rfl
    rw [h,Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

private theorem ree_order_not_divisible_sixteen (a : ℕ) :
    ¬ 16 ∣ (3^(2*a+1))^3 * (3^(2*a+1)-1) * ((3^(2*a+1))^3+1) := by
  let q : ℕ := 3^(2*a+1)
  have hq : 0 < q := pow_pos (by decide) _
  have hq' : q = (q-1)+1 := by omega
  have hr : q % 16 = 3 ∨ q % 16 = 11 := ree_power_mod_sixteen a
  change ¬ 16 ∣ q^3*(q-1)*(q^3+1)
  generalize q-1 = r at *
  rw [hq'] at hr ⊢
  have hm := (Nat.mod_modEq r 16).symm.add_right 1
  have hm' := ((hm.pow 3).mul (Nat.mod_modEq r 16).symm).mul ((hm.pow 3).add_right 1)
  have hmod := show (r+1)^3*r*((r+1)^3+1) % 16 =
    (r%16+1)^3*(r%16)*((r%16+1)^3+1) % 16 from hm'
  rw [Nat.dvd_iff_mod_eq_zero,hmod]
  rcases hr with hr | hr
  · rw [show r % 16 = 2 by omega]; decide
  · rw [show r % 16 = 10 by omega]; decide

/-- An actual small Ree model has no automorphism group subgroup of order
divisible by sixteen. -/
theorem not_sixteen_dvd_card_aut_smallRee {N : Type} [Group N] {p f : ℕ}
    (h : ReeTitsModel N .twistedG2 p f) : ¬ 16 ∣ Nat.card (MulAut N) := by
  obtain ⟨hfin,-,rfl,⟨a,ha,hfa⟩,hmodel⟩ := small_Ree_model_Schreier N p f h
  let : Finite N := hfin
  obtain ⟨-,a',hfa',K,hK,hKfin,hcard,he⟩ := h
  have haa : a' = a := by omega
  subst a'
  let : Field K := hK
  let : Finite K := hKfin
  let : CharP K ReeTag.G2.prime :=
    finite_field_prime_power_characteristic Nat.prime_three (by omega) hcard
  obtain ⟨e⟩ := hmodel a K hfa hcard he
  have hq : Nat.card K = 3^(2*a+1) := hcard.trans (congrArg (3^·) hfa)
  obtain ⟨w,hw,-⟩ := weyl_longest_element ReeTag.G2.tag
  obtain ⟨-,-,-,-,-,-,-,-,-,hcardG,-⟩ :=
    small_Ree_Borel_coset_Sylow_action a K hq w hw
  obtain ⟨-,-,-,-,hodd,-⟩ := small_Ree_outer_three_kernel_field_complement a ha K hq
  have hout : Odd (Nat.card (Outer N)) := by
    rw [Nat.card_congr (equivalence e).toEquiv]
    exact hodd
  have hdivN : ¬ 16 ∣ Nat.card N := by
    rw [Nat.card_congr e.toEquiv,hcardG]
    exact ree_order_not_divisible_sixteen a
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  have hAutDvd : Nat.card (MulAut N) ∣ Nat.card N * Nat.card (Outer N) := by
    rw [← (inner N).card_mul_index]
    exact Nat.mul_dvd_mul (Subgroup.card_range_dvd (MulAut.conj : N →* MulAut N)) (dvd_refl _)
  have hoddN : ¬ 2 ∣ Nat.card (Outer N) := by
    simpa only [even_iff_two_dvd] using (Nat.not_even_iff_odd.mpr hout)
  have hc : Nat.Coprime 16 (Nat.card (Outer N)) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hoddN).pow_left 4
  exact fun h16 => hdivN (hc.dvd_of_dvd_mul_right (h16.trans hAutDvd))

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- The actual simple normal Pauli socle is not a small Ree group. -/
theorem actualPauli_prime_simple_socle_not_smallRee
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ (¬ IsMulCommutative N) ∧
      ∀ p f : ℕ, ¬ LieModel N .twistedG2 0 p f := by
  intro U
  obtain ⟨N,hn,hs,hna,hfaith,-⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hp hd hm
  refine ⟨N,hn,hs,hna,?_⟩
  intro p f h
  have hd5 : 5 ≤ d := by
    by_contra ht
    have : d = 4 := by omega
    subst d
    exact (by decide : ¬ (4 : ℕ).Prime) hp
  let : N.Normal := hn
  let : Finite U := Finite.of_surjective (linearPauliAction s L hN).rangeRestrict
    (linearPauliAction s L hN).rangeRestrict_surjective
  have hwire := Subgroup.card_dvd_of_injective (wirePauliAction s L hN hperm)
    (wirePauliAction_injective s L hN hperm (by omega))
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α := Fin (d+1)),Fintype.card_fin] at hwire
  have h16 := (by decide : 16 ∣ (6 : ℕ).factorial).trans
    ((Nat.factorial_dvd_factorial (by omega : 6 ≤ d+1)).trans hwire)
  exact not_sixteen_dvd_card_aut_smallRee (h.reeTitsModel (by decide)).2
    (h16.trans (Subgroup.card_dvd_of_injective _ hfaith))

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
