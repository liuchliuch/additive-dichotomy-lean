import AdditiveDichotomyRebuild.NativeParityPrimeCoreActual
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreCatalogue

/-! Recognition of the full binary symplectic quotient in the original
one-axis sector from the actual simple normal subgroup's catalogue entry. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear NativeParityOrthogonalGraph
open NativeBinaryGLCocycle NativeParitySubdirect NativeParityPrimeCore NativePauliTransitiveCore
open NativeParitySymplecticRefinements QuadraticMap
open CFSG.Blueprint CFSG.Assembly.LowTwoRank
open NativeFiniteFourthMomentAlmostSimple (sporadicProjectiveOrderBound titsProjectiveOrderBound)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {d : ℕ} {e : Bit}

local instance catalogueBinaryLabel : Fact (∀ p : Label d, p * p = 1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd
    (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

theorem canonical_labelQuotient_eq_symplectic_of_catalogue
    (G : GateLibrary) [Fintype (widthGroup G (d+1))] (hd : d.Prime) (hodd : 994 < d)
    (hsporadic : sporadicProjectiveOrderBound < d) (htits : titsProjectiveOrderBound < d)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (s : System (Label d) (parityLabels (d+1) e))
    (hn : ∀ g, project (parityWidthRepresentation G (d+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hpair : ∀ x y : HyperbolicSpace d,
      binaryValue s (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) =
        polar (hyperbolicForm d) x y)
    (hm : FiniteMoment.fourthMoment (fun g => (paritySectorUnitary G (d+1) e hP g).val) = 2) :
    let σ := paritySectorUnitary G (d+1) e hP
    let L := σ.range
    let hN := paritySectorUnitary_range_normalizes G hP s hn
    let Q := (linearPauliAction s L hN).range
    (∃ N : Subgroup Q, N.Normal ∧ IsSimpleGroup N ∧ Catalog N) →
      canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn =
        hyperbolicSymplectic d := by
  dsimp only
  let σ := paritySectorUnitary G (d+1) e hP
  let L := σ.range
  let hN := paritySectorUnitary_range_normalizes G hP s hn
  let _ : Fintype L := Fintype.ofSurjective σ.rangeRestrict σ.rangeRestrict_surjective
  have hm' := (paritySectorUnitary_range_fourthMoment (e := e) G hP).trans hm
  have hperm := parityWirePermutation_mem_sectorUnitary_range (e := e) G hP
  rintro ⟨N,hNnormal,hNsimple,hcat⟩
  have hfull := actualPauli_eq_full_of_catalogue s L hN hperm hd hodd hsporadic htits hm'
    N hNnormal hNsimple hcat
  exact canonical_labelQuotient_eq_symplectic_of_ordinary_range G hP s hn hpair hN hfull

/-- The original parity quotient follows from the catalogue theorem on
finite simple groups, with the actual socle obtained from the fourth moment. -/
theorem canonical_labelQuotient_eq_symplectic_of_simple_group_catalogue
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (G : GateLibrary) [Fintype (widthGroup G (d+1))] (hd : d.Prime) (hodd : 994 < d)
    (hsporadic : sporadicProjectiveOrderBound < d) (htits : titsProjectiveOrderBound < d)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (s : System (Label d) (parityLabels (d+1) e))
    (hn : ∀ g, project (parityWidthRepresentation G (d+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hpair : ∀ x y : HyperbolicSpace d,
      binaryValue s (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) =
        polar (hyperbolicForm d) x y)
    (hm : FiniteMoment.fourthMoment (fun g => (paritySectorUnitary G (d+1) e hP g).val) = 2) :
    canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn = hyperbolicSymplectic d := by
  let σ := paritySectorUnitary G (d+1) e hP
  let L := σ.range
  let hN := paritySectorUnitary_range_normalizes G hP s hn
  let _ : Fintype L := Fintype.ofSurjective σ.rangeRestrict σ.rangeRestrict_surjective
  have hm' := (paritySectorUnitary_range_fourthMoment (e := e) G hP).trans hm
  have hperm := parityWirePermutation_mem_sectorUnitary_range (e := e) G hP
  have hfull := actualPauli_eq_full_of_simple_group_catalogue classify s L hN hperm hd hodd hsporadic htits hm'
  exact canonical_labelQuotient_eq_symplectic_of_ordinary_range G hP s hn hpair hN hfull

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
