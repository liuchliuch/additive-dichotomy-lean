import AdditiveDichotomyRebuild.NativePauliTransitiveCoreAlternatingOrder
import CFSG.LocalAnalysis.ComponentInitial.BinaryNonsingularStabilizer
import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierAlternatingOutsideSix
import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierAlternatingSix

/-! The actual simple prime-width Pauli socle has no alternating model. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
open CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.BinaryStabilizer
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification.CatalogueSchreierAlternating
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem prime_dvd_group_of_aut {N : Type*} [Group N] [Finite N]
    {q : ℕ} (hq : q.Prime) (hlarge : Nat.card (Outer N) < q)
    (hdvd : q ∣ Nat.card (MulAut N)) : q ∣ Nat.card N := by
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  rw [← (inner N).card_mul_index] at hdvd
  change q ∣ Nat.card (inner N) * Nat.card (Outer N) at hdvd
  rcases hq.dvd_mul.mp hdvd with h | h
  · exact h.trans (Subgroup.card_range_dvd (MulAut.conj : N →* MulAut N))
  · exact (hlarge.not_ge (Nat.le_of_dvd Nat.card_pos h)).elim

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- On the original Pauli quotient, the simple normal socle cannot be
an alternating group of any degree. -/
theorem actualPauli_prime_simple_socle_not_alternating
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ (¬ IsMulCommutative N) ∧
      ∀ n : ℕ, ¬ Nonempty (N ≃* alternatingGroup (Fin n)) := by
  intro U
  obtain ⟨N,hn,hs,hna,_,hdiv⟩ := actualPauli_prime_simple_socle_aut_order s L hN hperm hp hd hm
  refine ⟨N,hn,hs,hna, ?_⟩
  intro n he
  obtain ⟨e⟩ := he
  let : IsSimpleGroup N := hs
  have hn5 : 5 ≤ n := by
    by_contra h
    have h4 : Nat.card (Fin n) ≤ 4 := by rw [Nat.card_fin]; omega
    let : Group.IsSolvable (alternatingGroup (Fin n)) := alternatingGroup.isSolvable h4
    have hsol := Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
    exact hna (IsMulCommutative.of_comm (IsSimpleGroup.comm_iff_isSolvable.mpr hsol))
  obtain ⟨q,hq,hq4,hqdiv⟩ := exists_large_prime_divisor_punctured_binary hp hd
  have hout : Nat.card (Outer N) ≤ 4 := by
    by_cases hsix : n = 6
    · subst n
      exact DegreeSix.outer_card_le_four_of_equiv e
    · have h := outer_card_dvd_two_of_equiv_outside_six (by omega) e
      exact (Nat.le_of_dvd (by decide : 0 < 2) h).trans (by decide)
  let : Finite U := Finite.of_surjective (linearPauliAction s L hN).rangeRestrict
    (linearPauliAction s L hN).rangeRestrict_surjective
  have hqN := prime_dvd_group_of_aut hq (by omega) (hqdiv.trans hdiv)
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hcardN : Nat.card N = n.factorial/2 := by
    rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
  have hqFact : q ∣ n.factorial := by
    rw [hcardN] at hqN
    exact hqN.trans (Nat.div_dvd_of_dvd ((Nat.prime_two.dvd_factorial).mpr (by omega)))
  have hqle : q ≤ n := (hq.dvd_factorial).mp hqFact
  have hV := physical_label_dimension s
  obtain ⟨sEquiv⟩ := nonempty_isometryGroup_mulEquiv_statedSp (form_alternating s)
    (form_nondegenerate s) hV
  let ι := (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Additive P)).toMonoidHom
  let inc := ι.comp (U.subtype.comp N.subtype)
  let ρ := inc.codRestrict (TauCeti.BilinForm.isometryGroup (form s)) (fun a =>
    TauCeti.BilinForm.mem_isometryGroup_iff.mpr (mem_bilinIsometryGroup.mp
      (linearPauliAction_range_le s L hN a.val.property)))
  have hρ : Function.Injective ρ := fun a c hc => Subtype.ext (Subtype.ext
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Additive P)).injective
      (congrArg Subtype.val hc)))
  have hNSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)) := by
    rw [← Nat.card_congr sEquiv.toEquiv]
    exact Subgroup.card_dvd_of_injective ρ hρ
  have h4 : 4 < d := by
    by_contra hn
    have : d = 4 := by omega
    subst d
    exact (by decide : ¬ (4:ℕ).Prime) hp
  rw [hcardN] at hNSp
  exact (by omega : ¬ n ≤ 4*d) (alternating_degree_le_four_half h4 hNSp (by omega))

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
