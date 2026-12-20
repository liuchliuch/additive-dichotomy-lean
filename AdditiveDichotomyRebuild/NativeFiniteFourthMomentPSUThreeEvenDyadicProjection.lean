import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeProjection
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeRootConjugacy
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentConjugateInvolutionInvariants

/-! In characteristic two the nonidentity points of the central root
have one trace, and its count is odd. The averaging projection is
nonzero in any dyadic degree. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ClassicalGroups.UnitaryFlag NativeResidualAlmostSimple Module Representation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {G K ι : Type} [Group G] [Field K] [CharP K 2] [Fintype ι] [DecidableEq ι]
variable {f : ℕ}
variable (A : AlmostSimpleData (G ⧸ Subgroup.center G)) (h : UnitaryFieldData 2 f K)
variable (e : A.simpleSubgroup ≃* hypPSU h 1 1)
variable (hc : Nat.Coprime 2 (Nat.card (socleLiftProjection A).ker))
variable (ρ : G →* Matrix.unitaryGroup ι ℂ)

/-- The actual lifted root at the base point has common fixed vectors
in every dyadic degree. -/
theorem psu_three_root_invariants_ne_bot_even_dyadic
    [Fintype (Multiplicative h.traceZero)] (hf : 2 ≤ f)
    {j : ℕ} (hd : Fintype.card ι = 2^j) :
    Representation.invariants ((MultiplicityBellForms.representation ρ).comp
      (psuThreeRepresentedRoot A h e hc (infL h))) ≠ ⊥ := by
  let C := Multiplicative h.traceZero
  have hC : Nat.card C = 2^f := h.card_traceZero
  have hC' : Fintype.card C = 2^f := by rwa [← Nat.card_eq_fintype_card]
  have h4 : 4 ≤ (2 : ℕ)^f := Nat.pow_le_pow_right (by decide : (2 : ℕ)>0) hf
  let : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (by rw [hC]; omega)
  let σ := MultiplicityBellForms.representation ρ
  let β := psuThreeRepresentedRoot A h e hc (infL h)
  apply invariants_ne_bot_of_conjugate_involutions σ β
  · intro c
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change 2 • (c.toAdd : K) = 0
    rw [nsmul_eq_mul,CharP.cast_eq_zero K 2,zero_mul]
  · intro c d hc' hd'
    exact exists_unitaryThree_root_lift_conj h A e hc c d hc' hd'
  · intro he
    rw [hC',Module.finrank_fintype_fun_eq_card,hd] at he
    have hEven : Even ((2:ℕ)^f) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    have hOdd : Odd ((2:ℕ)^f-1) := Nat.Even.sub_odd (by omega) hEven odd_one
    have hh : Nat.Coprime ((2:ℕ)^f-1) (2^j) := (Nat.coprime_two_right.mpr hOdd).pow_right _
    have heq := Nat.eq_one_of_dvd_coprimes hh (dvd_refl _) he
    omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
