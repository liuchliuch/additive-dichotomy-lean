import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOddClassical
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOddTwistedExceptional
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSmallRee

/-! The original transitive prime-width Pauli quotient has no odd-field
Lie-type simple normal subgroup beyond a fixed width. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
open CFSG.Blueprint CFSG.Open

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- An odd-characteristic catalogue model cannot describe the actual
simple normal Pauli socle at sufficiently large prime width. -/
theorem actualPauli_normal_simple_not_odd_socle
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hp : d.Prime) (hlarge : 994 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2)
    (N : Subgroup (linearPauliAction s L hN).range) (hn : N.Normal) (hs : IsSimpleGroup N)
    {t : StatedLieTag} {n p f : ℕ} (hp2 : p ≠ 2) : ¬ LieModel N t n p f := by
  intro h
  classical
  by_cases ht : t ∈ classicalTags
  · exact actualPauli_normal_simple_not_odd_classical s L hN hperm hp (by omega) hm N hn hs ht hp2 h
  let : N.Normal := hn
  obtain ⟨A,hA,hSA,_,hfaith,_⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hp (by omega) hm
  have he := actualPauli_normal_simple_eq s L hN hperm hp (by omega) hm A N hA hn hSA hs
  subst A
  rcases h with ⟨ht',_⟩ | ⟨rfl,ht',h⟩ | ⟨rfl,ht',h⟩ | ⟨rfl,rfl,h⟩
  · exact ht ht'
  · simp only [chevalleyExceptionalTags,Finset.mem_insert,Finset.mem_singleton] at ht'
    cases t with
    | G2 | F4 | E6 | E7 | E8 =>
      exact actualPauli_normal_no_odd_ordinary_exceptional s L hN hperm (by omega) N hfaith
        (by simp) hp2 h
    | twistedE6 =>
      exact actualPauli_normal_no_odd_diagram_exceptional s L hN hperm (by omega) N hfaith
        hp2 (Or.inl h)
    | trialityD4 =>
      exact actualPauli_normal_no_odd_diagram_exceptional s L hN hperm (by omega) N hfaith
        hp2 (Or.inr h)
    | _ => simp at ht'
  · simp only [reeTitsTags,Finset.mem_insert,Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl
    · obtain ⟨B,hB,hSB,_,hNo⟩ :=
        actualPauli_prime_simple_socle_not_smallRee s L hN hperm hp (by omega) hm
      have he := actualPauli_normal_simple_eq s L hN hperm hp (by omega) hm B N hB hn hSB hs
      have hExcluded : ∀ p f, ¬ LieModel N .twistedG2 0 p f := he ▸ hNo
      exact hExcluded p f (.inr (.inr (.inl ⟨rfl,by decide,h⟩)))
    · exact hp2 h.1.2.2.2.1
    · exact hp2 h.1.2.2.2.1
  · exact hp2 h.1

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
