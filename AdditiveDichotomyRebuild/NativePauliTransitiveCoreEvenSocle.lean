import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenClassical
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenExceptional
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenF4
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenTwistedE6
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenTriality
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreLargeRee
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSporadic

/-! Even-field socle recognition for the actual prime-width Pauli action. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
open CFSG.Blueprint CFSG.Open CFSG.LocalAnalysis.ComponentInitial
open NativeFiniteFourthMomentAlmostSimple (titsProjectiveOrderBound)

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

/-- Every even-field exceptional candidate for the actual simple normal
Pauli socle is excluded at prime width, apart from the fixed Tits model. -/
theorem actualPauli_normal_simple_not_even_exceptional
    (N : Subgroup (linearPauliAction s L hN).range) (hn : N.Normal) (hs : IsSimpleGroup N)
    {t : StatedLieTag} {n f : ℕ} (ht : t ∉ classicalTags) (ht' : t ≠ .Tits) :
    ¬ LieModel N t n 2 f := by
  intro h
  have hn₀ : n = 0 := by
    rcases h with ⟨htClassical,_⟩ | ⟨hn₀,_,_⟩ | ⟨hn₀,_,_⟩ | ⟨hn₀,_,_⟩
    · exact (ht htClassical).elim
    all_goals exact hn₀
  subst n
  have recover (property : Subgroup (linearPauliAction s L hN).range → Prop)
      (hex : ∃ A : Subgroup (linearPauliAction s L hN).range,
        A.Normal ∧ IsSimpleGroup A ∧ ¬ IsMulCommutative A ∧ property A) :
      property N := by
    obtain ⟨A,hA,hSA,_,hprop⟩ := hex
    have he := actualPauli_normal_simple_eq s L hN hperm hp hd hm A N hA hn hSA hs
    exact he ▸ hprop
  cases t with
  | PSL | PSU | PSp | POmegaOdd | POmegaPlus | POmegaMinus => exact ht (by decide)
  | G2 | E6 | E7 | E8 | twistedB2 =>
    exact actualPauli_normal_simple_not_even_G2_E_Suzuki s L hN hperm hp hd hm N hn hs
      (by simp) h
  | F4 =>
    exact recover (fun A => ∀ g, ¬ LieModel A .F4 0 2 g)
      (actualPauli_prime_simple_socle_not_even_F4 s L hN hperm hp hd hm) f h
  | twistedE6 =>
    exact recover (fun A => ∀ g, ¬ LieModel A .twistedE6 0 2 g)
      (actualPauli_prime_simple_socle_not_even_twisted_E6 s L hN hperm hp hd hm) f h
  | trialityD4 =>
    exact recover (fun A => ∀ g, ¬ LieModel A .trialityD4 0 2 g)
      (actualPauli_prime_simple_socle_not_even_triality s L hN hperm hp hd hm) f h
  | twistedF4 =>
    exact recover (fun A => ∀ m p g, ¬ LieModel A .twistedF4 m p g)
      (actualPauli_prime_simple_socle_not_largeRee s L hN hperm hp hd hm) 0 2 f h
  | twistedG2 =>
    have hp3 : (2 : ℕ) = 3 := h.admissible.2.2.2.1
    contradiction
  | Tits => exact ht' rfl

/-- Beyond the fixed Tits order cutoff, an even-field simple normal socle
forces the full symplectic group on the original Pauli labels. -/
theorem actualPauli_eq_full_of_even_socle
    (hlarge : titsProjectiveOrderBound < d)
    (N : Subgroup (linearPauliAction s L hN).range) (hn : N.Normal) (hs : IsSimpleGroup N)
    {t : StatedLieTag} {n f : ℕ} (h : LieModel N t n 2 f) :
    (linearPauliAction s L hN).range = bilinIsometryGroup (form s) := by
  classical
  by_cases ht : t ∈ classicalTags
  · exact actualPauli_eq_full_of_even_classical_socle s L hN hperm hp hd hm N hn hs ht h
  by_cases ht' : t = .Tits
  · subst t
    let : Finite (linearPauliAction s L hN).range := Finite.of_surjective
      (linearPauliAction s L hN).rangeRestrict (linearPauliAction s L hN).rangeRestrict_surjective
    obtain ⟨A,hA,hSA,_,_,hAut⟩ := actualPauli_prime_simple_socle_aut_order s L hN hperm hp hd hm
    have he := actualPauli_normal_simple_eq s L hN hperm hp hd hm A N hA hn hSA hs
    subst N
    exact (no_tits_of_autOrder_divisor hlarge hAut h).elim
  exact (actualPauli_normal_simple_not_even_exceptional s L hN hperm hp hd hm N hn hs ht ht' h).elim

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
