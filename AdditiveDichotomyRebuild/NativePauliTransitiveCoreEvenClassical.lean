import AdditiveDichotomyRebuild.NativePauliTransitiveCoreCommonSocle
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenLinearExclusion
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenUnitary
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenOrthogonal

namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
open CFSG.Blueprint CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.ComponentInitial
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- An even-field classical candidate on a literal simple normal subgroup
forces the full symplectic group on the original Pauli labels. -/
theorem actualPauli_eq_full_of_even_classical_socle
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hd : d.Prime) (hd' : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2)
    (N : Subgroup (linearPauliAction s L hN).range) (hNormal : N.Normal) (hSimple : IsSimpleGroup N)
    {t : StatedLieTag} (ht : t ∈ classicalTags) {n f : ℕ} (hModel : LieModel N t n 2 f) :
    (linearPauliAction s L hN).range = bilinIsometryGroup (form s) := by
  obtain ⟨M,hM,hS,_,_,hAut⟩ := actualPauli_prime_simple_socle_aut_order s L hN hperm hd hd' hm
  have hNM := actualPauli_normal_simple_eq s L hN hperm hd hd' hm N M hNormal hM hSimple hS
  subst M
  have hSp := card_actualPauli_subgroup_dvd_statedSp s L hN N
  simp only [classicalTags,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso
    obtain ⟨A,hA,hSA,_,hno⟩ := actualPauli_prime_simple_socle_no_even_linear s L hN hperm hd hd' hm
    have hNA := actualPauli_normal_simple_eq s L hN hperm hd hd' hm N A hNormal hA hSimple hSA
    subst A
    exact hno n f hModel
  · obtain ⟨-,hf,hn,hs⟩ := hModel.admissible
    exact (no_even_unitary_of_prime_binary_divisors hd hd' hn hf hModel
      (fun h => hs (Prod.ext h.1 h.2)) hSp hAut).elim
  · exact actualPauli_eq_full_of_even_symplectic_socle s L hN hperm hd hd' hm N hAut hModel
  · have hneq : (2:ℕ) ≠ 2 := hModel.admissible.2.2.2
    exact (hneq rfl).elim
  · exact (no_even_orthogonal_of_prime_binary_divisors hd hd' (Or.inl hModel) hSp hAut).elim
  · exact (no_even_orthogonal_of_prime_binary_divisors hd hd' (Or.inr hModel) hSp hAut).elim

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
