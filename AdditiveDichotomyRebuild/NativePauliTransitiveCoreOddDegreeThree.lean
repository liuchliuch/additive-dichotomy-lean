import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOddPSL2
import CFSG.Adapters.LieModelUnitaryOuter
import CFSG.GH74.GLS.IVK.Proofs2.Lemma44bOrd
import CFSG.GH74.GLS.Stage2.Signalizer.Odd87P47Rank3
import CFSG.GroupTheory.WeirSylow.CrossRankLinear
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherRankOneSchreier

/-! The degree-three linear and unitary groups over odd fields are excluded
from the actual Pauli simple socle. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
open CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial CFSG.Blueprint
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open CFSG.GH74.GLS.IVK.Proofs2.Lemma44bOrd
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local instance oddDegreeThreePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem odd_psl_three_outer_solvable {N : Type} [Group N] {p f : ℕ}
    (h : LieModel N .PSL 3 p f) : Group.IsSolvable (Outer N) := by
  obtain ⟨K,hK,hfin,-,⟨e⟩⟩ :=
    CFSG.RankThree.PartOne.AUTSL.exists_projectiveSL_equiv_of_lieModel h
  let : Field K := hK
  let : Finite K := hfin
  let : Group.IsSolvable (Outer (LinearFlag.projectiveSL 3 K)) := by
    refine ⟨⟨3,?_⟩⟩
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective _),eq_bot_iff]
    rintro _ ⟨φ,hφ,rfl⟩
    rw [Subgroup.mem_bot,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
    have htop := (LinearFlag.automorphism_generation (K := K) (by decide : 3 ≤ 3)).1
    have hR := (LinearFlag.standard_outer_quotients (n := 3) (K := K)).2.2.2.2.2.2.2.2.2
    have h3 : derivedSeries (MulAut (LinearFlag.projectiveSL 3 K)) 3 ≤
        (MulAut.conj : LinearFlag.projectiveSL 3 K →* MulAut (LinearFlag.projectiveSL 3 K)).range := by
      simp only [derivedSeries_succ,derivedSeries_zero]
      rw [← htop]
      exact hR
    exact h3 hφ
  exact solvable_of_equiv e.symm

private theorem odd_psu_three_rank_le_two {N : Type} [Group N] [Finite N] {p f : ℕ}
    (hp2 : p ≠ 2) (h : LieModel N .PSU 3 p f) :
    CFSG.Open.pRank 2 (⊤ : Subgroup N) ≤ 2 := by
  obtain ⟨⟨hp,hf,-,-⟩,K,hK,hfin,hcard,⟨e⟩⟩ :=
    h.statedClassicalModel_of_ne_zero (by decide)
  let : Field K := hK
  let : Finite K := hfin
  have hodd : Odd (Nat.card K) := by rw [hcard]; exact (hp.odd_of_ne_two hp2).pow.pow
  have h2 := CFSG.Wreathed.OddLinearThreeCentralizerCore.two_ne_zero K hodd
  have hSU := CFSG.Open.StatedAPI.statedSU_le_statedSL 3 (p^f) K
  rw [CFSG.SectionRank.pRank_top_eq_of_mulEquiv (by decide : 1 < 2) e,
    CFSG.GroupTheory.WeirSylow.pRank_top_statedProj_eq (d := 3)
      (by decide : ¬ 2 ∣ (3 : ℕ)) (fun c hc =>
        CFSG.GroupTheory.WeirSylow.pow_eq_one_of_scalar_mem_statedSL (hSU hc))]
  have hr := CFSG.SectionRank.pRank_top_le_of_injective (by decide : 1 < 2)
    (Subgroup.inclusion hSU) (Subgroup.inclusion_injective hSU)
  rw [← CFSG.SectionRank.pRank_top_eq_of_mulEquiv (by decide : 1 < 2)
    (specialLinearGroupEquivStatedSL 3 K)] at hr
  exact hr.trans (pRank_two_sl3_le_two h2)

private theorem card_lie_psl_three {N : Type} [Group N] {p f : ℕ}
    (h : LieModel N .PSL 3 p f) :
    Nat.card N * Nat.gcd 3 (p^f-1) = (p^f)^3 * ((p^f)^2-1) * ((p^f)^3-1) := by
  obtain ⟨-,K,hK,hfin,hcard,⟨e⟩⟩ := h.statedClassicalModel_of_ne_zero (by decide)
  let : Field K := hK
  let : Finite K := hfin
  rw [Nat.card_congr e.toEquiv, ← hcard]
  exact card_statedProj_statedSL_three_mul

private theorem card_lie_psu_three {N : Type} [Group N] {p f : ℕ}
    (h : LieModel N .PSU 3 p f) :
    Nat.card N * Nat.gcd 3 (p^f+1) = (p^f)^3 * ((p^f)^2-1) * ((p^f)^3+1) := by
  obtain ⟨⟨hp,hf,-,-⟩,K,hK,hfin,hcard,⟨e⟩⟩ :=
    h.statedClassicalModel_of_ne_zero (by decide)
  let : Field K := hK
  let : Finite K := hfin
  have hU : UnitaryFieldData p f K := ⟨hp,hf,by rw [hcard,← pow_mul,mul_comm]⟩
  rw [Nat.card_congr e.toEquiv]
  exact card_statedProj_statedSU_three_mul hU

private theorem definingPower_dvd_of_card_mul {N p f c a b : ℕ}
    (hcop : Nat.Coprime (p^f) c) (h : N*c = (p^f)^3*a*b) :
    p^(3*f) ∣ N := by
  rw [Nat.mul_comm 3 f,pow_mul]
  refine (hcop.pow_left 3).dvd_of_dvd_mul_right ?_
  rw [h]
  exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)

private theorem card_statedSp_five :
    Nat.card (StatedSp 5 (ZMod 2)) = 2^25 * 3^6 * 5^2 * 7 * 11 * 17 * 31 := by
  rw [CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag.card_statedSp,Nat.card_zmod,
    show Finset.Icc 1 5 = {1,2,3,4,5} by decide]
  norm_num [Finset.prod_insert,Finset.prod_singleton]

private theorem degree_three_width_five_field
    {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hf : 0 < f)
    (hSp : p^(3*f) ∣ Nat.card (StatedSp 5 (ZMod 2))) : p = 3 ∧ f ≤ 2 := by
  have h3 : p^3 ∣ Nat.card (StatedSp 5 (ZMod 2)) :=
    (Nat.pow_dvd_pow p (by omega : 3 ≤ 3*f)).trans hSp
  have hdiv := (dvd_pow_self p (by decide : (3:ℕ) ≠ 0)).trans h3
  rw [card_statedSp_five] at h3 hdiv
  have hc : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 17 ∨ p = 31 := by
    simpa only [hp.dvd_mul,(Nat.prime_iff.mp hp).dvd_pow_iff_dvd (by decide : (25:ℕ) ≠ 0),
      (Nat.prime_iff.mp hp).dvd_pow_iff_dvd (by decide : (6:ℕ) ≠ 0),
      (Nat.prime_iff.mp hp).dvd_pow_iff_dvd two_ne_zero,
      Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hp Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hp (by decide : (5:ℕ).Prime),
      Nat.prime_dvd_prime_iff_eq hp (by decide : (7:ℕ).Prime),
      Nat.prime_dvd_prime_iff_eq hp (by decide : (11:ℕ).Prime),
      Nat.prime_dvd_prime_iff_eq hp (by decide : (17:ℕ).Prime),
      Nat.prime_dvd_prime_iff_eq hp (by decide : (31:ℕ).Prime),or_assoc] using hdiv
  have hp3 : p = 3 := by
    rcases hc with h | h | h | h | h | h | h
    · exact (hp2 h).elim
    · exact h
    all_goals
      subst p
      exact ((by decide : ¬ _ ∣ _) h3).elim
  subst p
  refine ⟨rfl,?_⟩
  have hv := (Nat.prime_three.pow_dvd_iff_le_factorization
    (Nat.card_pos (α := StatedSp 5 (ZMod 2))).ne').mp hSp
  have hval : (Nat.card (StatedSp 5 (ZMod 2))).factorization 3 = 6 := by
    rw [symplectic_order_three_factorization]
    have hfact : (5 : ℕ).factorial.factorization 3 = 1 := by
      rw [show (5 : ℕ).factorial = 3 * 40 by decide,
        Nat.factorization_mul (by decide : (3 : ℕ) ≠ 0) (by decide : (40 : ℕ) ≠ 0),
        Finsupp.add_apply,Nat.prime_three.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ (40 : ℕ))]
    rw [hfact]
  rw [hval] at hv
  omega

private theorem width_five_psl_three_impossible {N : Type} [Group N] {p f : ℕ}
    (hp2 : p ≠ 2) (h : LieModel N .PSL 3 p f)
    (hSp : Nat.card N ∣ Nat.card (StatedSp 5 (ZMod 2))) : False := by
  obtain ⟨hp,hf,-,-⟩ := h.admissible
  have hcop := (Nat.coprime_self_sub_right (Nat.one_le_pow _ _ hp.pos)).mpr
    (Nat.coprime_one_right (p^f))
  have hpow := definingPower_dvd_of_card_mul
    (hcop.coprime_dvd_right (Nat.gcd_dvd_right 3 (p^f-1))) (card_lie_psl_three h)
  obtain ⟨rfl,hf2⟩ := degree_three_width_five_field hp hp2 hf (hpow.trans hSp)
  have hcard := card_lie_psl_three h
  have h13 : 13 ∣ Nat.card N := by
    interval_cases f
    · norm_num at hcard
      rw [hcard]
      decide
    · norm_num at hcard
      rw [hcard]
      decide
  have hno : ¬ 13 ∣ Nat.card (StatedSp 5 (ZMod 2)) := by rw [card_statedSp_five]; decide
  exact hno (h13.trans hSp)

private theorem width_five_psu_three_impossible {N : Type} [Group N] [Finite N]
    {p f : ℕ} (hp2 : p ≠ 2) (h : LieModel N .PSU 3 p f)
    (hSp : Nat.card N ∣ Nat.card (StatedSp 5 (ZMod 2)))
    (hAut : 2^(2*5)-1 ∣ Nat.card (MulAut N)) : False := by
  obtain ⟨hp,hf,-,-⟩ := h.admissible
  have hcop := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (p^f))
  have hpow := definingPower_dvd_of_card_mul
    (hcop.coprime_dvd_right (Nat.gcd_dvd_right 3 (p^f+1))) (card_lie_psu_three h)
  obtain ⟨rfl,hf2⟩ := degree_three_width_five_field hp hp2 hf (hpow.trans hSp)
  have hcard := card_lie_psu_three h
  interval_cases f
  · have hout := h.card_outer_psu (by decide) (by decide)
    norm_num at hout hcard
    let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
      DFunLike.coe_injective
    have hAutDvd : Nat.card (MulAut N) ∣ Nat.card N * Nat.card (Outer N) := by
      rw [← (inner N).card_mul_index]
      exact Nat.mul_dvd_mul (Subgroup.card_range_dvd (MulAut.conj : N →* MulAut N)) (dvd_refl _)
    rw [hout,hcard] at hAutDvd
    exact (by decide : ¬ 31 ∣ (12096 : ℕ))
      ((by decide : 31 ∣ 2^(2*5)-1).trans (hAut.trans hAutDvd))
  · norm_num at hcard
    have h73 : 73 ∣ Nat.card N := by rw [hcard]; decide
    have hno : ¬ 73 ∣ Nat.card (StatedSp 5 (ZMod 2)) := by rw [card_statedSp_five]; decide
    exact hno (h73.trans hSp)

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- Exclude the actual odd-characteristic degree-three linear and unitary
models of the Pauli simple socle. -/
theorem actualPauli_prime_simple_socle_not_odd_degree_three
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ (¬ IsMulCommutative N) ∧
      ∀ p f : ℕ, p ≠ 2 → ¬ (LieModel N .PSL 3 p f ∨ LieModel N .PSU 3 p f) := by
  intro U
  obtain ⟨N,hn,hs,hna,hfaith,hAut⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hp hd hm
  refine ⟨N,hn,hs,hna,?_⟩
  have hd5 : 5 ≤ d := by
    by_contra h
    have : d = 4 := by omega
    subst d
    exact (by decide : ¬ (4 : ℕ).Prime) hp
  intro p f hp2 h
  let : N.Normal := hn
  let : Finite U := Finite.of_surjective (linearPauliAction s L hN).rangeRestrict
    (linearPauliAction s L hN).rangeRestrict_surjective
  by_cases hd7 : 7 ≤ d
  · obtain ⟨hout,hrank⟩ :
        Group.IsSolvable (Outer N) ∧ CFSG.Open.pRank 2 (⊤ : Subgroup N) ≤ 2 := by
      rcases h with h | h
      · exact ⟨odd_psl_three_outer_solvable h,pRank_two_le_two_of_PSL3 h.admissible.1 hp2 h⟩
      · exact ⟨(UnitaryHigher.unitary_rank_one_classical_model_schreier
          (h.statedClassicalModel_of_ne_zero (by decide))).2,odd_psu_three_rank_le_two hp2 h⟩
    let : Group.IsSolvable (Outer N) := hout
    obtain ⟨a,ha⟩ := actualPauli_alternating_embeds_faithful_normal
      s L hN hperm (by omega) N hfaith
    have hle := CFSG.SectionRank.pRank_top_le_of_injective (by decide : 1 < 2) a ha
    have h3 := three_le_two_rank_alternating (n := d+1) (by omega)
    omega
  have hd5' : d = 5 := by
    by_contra h
    have : d = 6 := by omega
    subst d
    exact (by decide : ¬ (6 : ℕ).Prime) hp
  have hSp := card_actualPauli_subgroup_dvd_statedSp s L hN N
  subst d
  rcases h with h | h
  · exact width_five_psl_three_impossible hp2 h hSp
  · exact width_five_psu_three_impossible hp2 h hSp hAut

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
