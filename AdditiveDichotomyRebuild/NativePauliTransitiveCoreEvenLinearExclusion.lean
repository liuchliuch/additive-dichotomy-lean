import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSingerOrder
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreAbsoluteSL2Actual
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSymplectic

namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativeParityPrimeCore
open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open scoped MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)]
  {d : ℕ} {b : Bit}

/-- Combine the degree-two and higher-degree exclusions on the actual
simple subgroup of the original transitive Pauli action. -/
theorem actualPauli_prime_simple_socle_no_even_linear
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hd : d.Prime) (hd' : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      ∀ m f : ℕ, ¬ LieModel N .PSL m 2 f := by
  intro U
  obtain ⟨N,hNorm,hS,hNotComm,hlarge⟩ :=
    actualPauli_prime_simple_socle_not_even_linear s L hN hperm hd hd' hm
  refine ⟨N,hNorm,hS,hNotComm,fun m f h => ?_⟩
  have hdim : 2 ≤ m := h.admissible.2.2.1
  by_cases h3 : 3 ≤ m
  · exact hlarge m f h3 h
  have hm2 : m = 2 := by omega
  subst m
  have hf : 1 ≤ f := h.admissible.2.1
  obtain ⟨K,hKfield,hKfinite,hK,⟨e⟩⟩ := LinearCover.exists_mulEquiv_projectiveSL_of_lieModel h
  let : Field K := hKfield
  let : Finite K := hKfinite
  let : Fintype K := Fintype.ofFinite K
  let : CharP K 2 := finite_field_prime_power_characteristic Nat.prime_two hf hK
  let : IsSimpleGroup N := hS
  have hne : N ≠ ⊥ := (Subgroup.nontrivial_iff_ne_bot N).mp inferInstance
  have hmin : ∀ B : Subgroup U, B.Normal → B ≤ N → B = ⊥ ∨ B = N := by
    intro B hB hBN
    have hB' : (B.subgroupOf N).Normal :=
      ⟨fun x hx n => hB.conj_mem x.val hx n.val⟩
    rcases hB'.eq_bot_or_eq_top with hb | ht
    · left
      rwa [Subgroup.subgroupOf_eq_bot,disjoint_iff,inf_eq_left.mpr hBN] at hb
    · right
      exact le_antisymm hBN (Subgroup.subgroupOf_eq_top.mp ht)
  exact actualPauli_no_minimal_normal_SL2 s L hN hperm hd hd' hm N hNorm hne hmin
    K hf (Nat.card_eq_fintype_card.symm.trans hK) (e.trans (LinearCover.projectiveSLTwoEquivSL K))

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
