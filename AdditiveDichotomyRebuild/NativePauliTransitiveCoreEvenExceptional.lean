import AdditiveDichotomyRebuild.NativePauliTransitiveCoreCommonSocle
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenG2
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenE
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSuzuki
import CFSG.Blueprint.LieModelAPI

/-! Combine the G₂, E-type, and Suzuki exclusions on the same actual
simple normal subgroup. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
open CFSG.Blueprint CFSG.Open
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

variable
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ σ : Equiv.Perm (Fin (d+1)), parityWirePermutation b σ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2)

include hperm hp hd hm

/-- The G₂, E₆, E₇, E₈, and Suzuki models are excluded for any simple
normal subgroup of the actual prime-width Pauli quotient. -/
theorem actualPauli_normal_simple_not_even_G2_E_Suzuki
    (N : Subgroup (linearPauliAction s L hN).range) (hn : N.Normal) (hs : IsSimpleGroup N)
    {t : StatedLieTag} {f : ℕ}
    (ht : t = .G2 ∨ t = .E6 ∨ t = .E7 ∨ t = .E8 ∨ t = .twistedB2) :
    ¬ LieModel N t 0 2 f := by
  have same (A : Subgroup (linearPauliAction s L hN).range) (ha : A.Normal) (hsa : IsSimpleGroup A) :
      A = N := actualPauli_normal_simple_eq s L hN hperm hp hd hm A N ha hn hsa hs
  rcases ht with rfl | ht
  · obtain ⟨A,ha,hsa,_,hmodel⟩ :=
      actualPauli_prime_simple_socle_not_even_G2 s L hN hperm hp hd hm
    have he := same A ha hsa
    exact he ▸ hmodel f
  have hCases : (t = .E6 ∨ t = .E7 ∨ t = .E8) ∨ t = .twistedB2 := by
    rcases ht with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr h
  rcases hCases with hE | rfl
  · obtain ⟨A,ha,hsa,_,hmodel⟩ :=
      actualPauli_prime_simple_socle_not_even_E s L hN hperm hp hd hm
    have he := same A ha hsa
    exact he ▸ hmodel t f hE
  · obtain ⟨A,ha,hsa,_,hSuzuki⟩ :=
      actualPauli_prime_simple_socle_not_suzuki s L hN hperm hp hd hm
    have he := same A ha hsa
    have hNotSuzuki : ¬ SuzukiModel N 2 f := he ▸ hSuzuki 2 f
    exact fun h => hNotSuzuki h.suzukiModel.2

/-- Choose the simple normal subgroup once for the combined exclusions. -/
theorem actualPauli_prime_simple_socle_not_even_G2_E_Suzuki :
    ∃ N : Subgroup (linearPauliAction s L hN).range,
      N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      ∀ t f, t = .G2 ∨ t = .E6 ∨ t = .E7 ∨ t = .E8 ∨ t = .twistedB2 →
        ¬ LieModel N t 0 2 f := by
  obtain ⟨N,hn,hs,hnot,-⟩ :=
    actualPauli_prime_simple_socle_not_even_G2 s L hN hperm hp hd hm
  exact ⟨N,hn,hs,hnot,fun _ _ ht =>
    actualPauli_normal_simple_not_even_G2_E_Suzuki s L hN hperm hp hd hm N hn hs ht⟩

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
