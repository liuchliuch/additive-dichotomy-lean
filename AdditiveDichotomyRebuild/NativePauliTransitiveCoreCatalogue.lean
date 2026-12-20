import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSocle
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOddSocle
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreAlternatingSocle

/-! Recognition of the full binary symplectic quotient from the actual
simple socle's Axiom Math catalogue model. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativeParityPrimeCore
open NativeFiniteFourthMomentAlmostSimple (sporadicProjectiveOrderBound titsProjectiveOrderBound)
open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial CFSG.Assembly.LowTwoRank

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem catalogue_lie_model {N : Type} [Group N]
    (h : CFSG.Milestones.ClassicalRep N ∨ ExceptionalRep N) :
    ∃ (t : StatedLieTag) (n p f : ℕ), LieModel N t n p f := by
  rcases h with ⟨t,n,p,f,h⟩ | ⟨t,p,f,ht,h⟩ | ⟨t,p,f,ht,h⟩ | ⟨p,f,h⟩
  · have htSet := CFSG.Milestones.statedClassicalModel_tag_mem N t n p f h
    have ht : t ∈ classicalTags := by
      cases t <;> simp [classicalTags] at htSet ⊢
    exact ⟨t,n,p,f,Or.inl ⟨ht,h⟩⟩
  · exact ⟨t,0,p,f,Or.inr (Or.inl ⟨rfl,ht,h⟩)⟩
  · exact ⟨t,0,p,f,Or.inr (Or.inr (Or.inl ⟨rfl,ht,h⟩))⟩
  · exact ⟨.twistedB2,0,p,f,Or.inr (Or.inr (Or.inr ⟨rfl,rfl,h⟩))⟩

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p = 1)] [FiniteDimensional (ZMod 2) (Additive P)]
  {d : ℕ} {b : Bit}

theorem actualPauli_eq_full_of_catalogue
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hd : d.Prime) (hodd : 994 < d)
    (hsporadic : sporadicProjectiveOrderBound < d) (htits : titsProjectiveOrderBound < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2)
    (N : Subgroup (linearPauliAction s L hN).range)
    (hNormal : N.Normal) (hSimple : IsSimpleGroup N) (hcat : Catalog N) :
    (linearPauliAction s L hN).range = bilinIsometryGroup (form s) := by
  have h3 : 3 < d := by omega
  let U := (linearPauliAction s L hN).range
  let : Finite U := Finite.of_surjective (linearPauliAction s L hN).rangeRestrict
    (linearPauliAction s L hN).rangeRestrict_surjective
  obtain ⟨R,hR,hSR,hNoncomm,_,hAut⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hd h3 hm
  have hNR := actualPauli_normal_simple_eq s L hN hperm hd h3 hm N R hNormal hR hSimple hSR
  subst R
  have hLie : (∃ (t : StatedLieTag) (n p f : ℕ), LieModel N t n p f) →
      (linearPauliAction s L hN).range = bilinIsometryGroup (form s) := by
    rintro ⟨t,n,p,f,hl⟩
    by_cases hp : p = 2
    · subst p
      exact actualPauli_eq_full_of_even_socle s L hN hperm hd h3 hm htits N hNormal hSimple hl
    · exact (actualPauli_normal_simple_not_odd_socle s L hN hperm hd hodd hm N hNormal hSimple hp hl).elim
  rcases hcat with ⟨p,_,⟨e⟩⟩ | ⟨n,_,e⟩ | h | h | h
  · refine (hNoncomm (IsMulCommutative.of_comm ?_)).elim
    intro x y
    apply e.injective
    rw [map_mul, map_mul]
    exact mul_comm (e x) (e y)
  · obtain ⟨A,hA,hSA,_,hNo⟩ :=
      actualPauli_prime_simple_socle_not_alternating s L hN hperm hd h3 hm
    have hNA := actualPauli_normal_simple_eq s L hN hperm hd h3 hm N A hNormal hA hSimple hSA
    subst A
    exact (hNo n e).elim
  · exact hLie (catalogue_lie_model (Or.inl h))
  · exact hLie (catalogue_lie_model (Or.inr h))
  · exact (no_sporadic_of_autOrder_divisor hsporadic hAut h).elim

/-- A catalogue theorem at the universe of the actual quotient supplies
its unique simple normal subgroup's model. -/
theorem actualPauli_eq_full_of_simple_group_catalogue
    {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
    [Fact (∀ p : P, p*p = 1)] [FiniteDimensional (ZMod 2) (Additive P)]
    {d : ℕ} {b : Bit}
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hd : d.Prime) (hodd : 994 < d)
    (hsporadic : sporadicProjectiveOrderBound < d) (htits : titsProjectiveOrderBound < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    (linearPauliAction s L hN).range = bilinIsometryGroup (form s) := by
  let U := (linearPauliAction s L hN).range
  let : Finite U := Finite.of_surjective (linearPauliAction s L hN).rangeRestrict
    (linearPauliAction s L hN).rangeRestrict_surjective
  obtain ⟨N,hNormal,hSimple,_,_⟩ := actualPauli_prime_simple_socle s L hN hperm hd (by omega) hm
  let : IsSimpleGroup N := hSimple
  exact actualPauli_eq_full_of_catalogue s L hN hperm hd hodd hsporadic htits hm N hNormal hSimple (classify N)

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
