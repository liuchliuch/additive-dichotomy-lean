import AdditiveDichotomyRebuild.NativeCentralFittingResidualSocle
import CFSG.FeitThompson.OddOrderTheorem
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! The actual CFSG Feit--Thompson theorem forces even order and an
actual involution inside every nontrivial normal subgroup of the source
projective residual group. No odd-order solvability or involution
certificate is supplied by the caller. -/
namespace AdditiveDichotomyRebuild.NativeCFSGOddOrder
open NativeCentralFittingResidual NativeCentralFittingResidualSocle
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {Q : Type*} [Group Q] [Finite Q]

theorem normal_nontrivial_even
    (hsol : ∀ R : Subgroup Q, R.Normal → Group.IsSolvable R → R = ⊥)
    (N : Subgroup Q) (hN : N.Normal) (hne : N ≠ ⊥) : Even (Nat.card N) := by
  rcases Nat.even_or_odd (Nat.card N) with he | ho
  · exact he
  · exact False.elim (hne (hsol N hN (CFSG.FeitThompson.isSolvable_of_odd_natCard N ho)))

theorem normal_nontrivial_contains_involution
    (hsol : ∀ R : Subgroup Q, R.Normal → Group.IsSolvable R → R = ⊥)
    (N : Subgroup Q) (hN : N.Normal) (hne : N ≠ ⊥) :
    ∃ z : Q, z ∈ N ∧ z ≠ 1 ∧ z*z = 1 ∧ orderOf z = 2 := by
  have he := normal_nontrivial_even hsol N hN hne
  have hdvd : 2 ∣ Nat.card N := by
    obtain ⟨k,hk⟩ := he
    exact ⟨k,by omega⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 hdvd
  have hzQ : orderOf (z : Q) = 2 := by simpa using hz
  refine ⟨z,z.property,?_,?_,hzQ⟩
  · intro he
    rw [he,orderOf_one] at hzQ
    omega
  · have hp := pow_orderOf_eq_one (z : Q)
    rw [hzQ,pow_two] at hp
    exact hp

variable {G : Type*} [Group G] [Fintype G]

/-- The original central-Fitting residual structure supplies the radical
condition internally, so the actual selected minimal normal subgroup has
even order. -/
theorem residual_minimal_normal_even (hR : ResidualStructure (G := G))
    (N : Subgroup (G ⧸ Subgroup.center G)) (hN : MinimalNormal N) :
    Even (Nat.card N) :=
  normal_nontrivial_even hR.2.2.2.1 N hN.1 hN.2.1

/-- The involution is an actual element of the original projective group,
inside its actual minimal normal subgroup. -/
theorem residual_minimal_normal_contains_involution (hR : ResidualStructure (G := G))
    (N : Subgroup (G ⧸ Subgroup.center G)) (hN : MinimalNormal N) :
    ∃ z : G ⧸ Subgroup.center G,
      z ∈ N ∧ z ≠ 1 ∧ z*z = 1 ∧ orderOf z = 2 :=
  normal_nontrivial_contains_involution hR.2.2.2.1 N hN.1 hN.2.1

end
end AdditiveDichotomyRebuild.NativeCFSGOddOrder
