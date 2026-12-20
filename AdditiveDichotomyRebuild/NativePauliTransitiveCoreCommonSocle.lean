import AdditiveDichotomyRebuild.NativePauliTransitiveCoreActualSocle
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! The candidate exclusions can be applied to the same actual simple
normal subgroup even when their statements choose it existentially. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem simple_subgroup_normal_subgroups {G : Type*} [Group G]
    (N : Subgroup G) [IsSimpleGroup N]
    (A : Subgroup G) (hA : A.Normal) (hAN : A ≤ N) :
    A = ⊥ ∨ A = N := by
  let : A.Normal := hA
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (A.subgroupOf N) with h | h
  · left
    rw [← Subgroup.map_subgroupOf_eq_of_le hAN,h,Subgroup.map_bot]
  · right
    rw [← Subgroup.map_subgroupOf_eq_of_le hAN,h,Subgroup.map_top,Subgroup.range_subtype]

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- Every simple normal subgroup of the actual prime-width Pauli quotient
is its unique minimal nontrivial normal subgroup. -/
theorem actualPauli_normal_simple_eq
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ σ : Equiv.Perm (Fin (d+1)), parityWirePermutation b σ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2)
    (A B : Subgroup (linearPauliAction s L hN).range)
    (hA : A.Normal) (hB : B.Normal) (hSA : IsSimpleGroup A) (hSB : IsSimpleGroup B) :
    A = B := by
  obtain ⟨N,-,-,-,-,huniq,-,-⟩ := actualPauli_prime_socle s L hN hperm hp hd hm
  let : IsSimpleGroup A := hSA
  let : IsSimpleGroup B := hSB
  have hAn := (Subgroup.nontrivial_iff_ne_bot A).mp inferInstance
  have hBn := (Subgroup.nontrivial_iff_ne_bot B).mp inferInstance
  exact (huniq A hA hAn (simple_subgroup_normal_subgroups A)).trans
    (huniq B hB hBn (simple_subgroup_normal_subgroups B)).symm

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
