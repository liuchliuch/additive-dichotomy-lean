import AdditiveDichotomyRebuild.NativeParityPrimeCoreActual
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSocle
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreCommonSocle

/-! A recognized even-characteristic symplectic simple socle forces the
full canonical symplectic quotient on the original parity sector. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear NativeParityOrthogonalGraph
open NativeBinaryGLCocycle NativeParitySubdirect NativeParityPrimeCore NativePauliTransitiveCore
open NativeParitySymplecticRefinements QuadraticMap
open CFSG.Blueprint CFSG.Assembly.LowTwoRank
open NativeFiniteFourthMomentAlmostSimple (titsProjectiveOrderBound)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {d : ℕ} {e : Bit}

local instance literalEvenSymplecticBinaryLabel : Fact (∀ p : Label d, p * p = 1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd
    (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

/-- The recognized model belongs to the actual simple normal subgroup.
Its automorphism order divisibility follows from the actual fourth
moment and uniqueness of the simple normal subgroup. -/
theorem canonical_labelQuotient_eq_symplectic_of_even_symplectic_socle
    (G : GateLibrary) [Fintype (widthGroup G (d+1))] (hd : d.Prime) (hd' : 3 < d)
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
    (∃ N : Subgroup Q, N.Normal ∧ IsSimpleGroup N ∧ ∃ a f, LieModel N .PSp a 2 f) →
      canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn =
        hyperbolicSymplectic d := by
  dsimp only
  let σ := paritySectorUnitary G (d+1) e hP
  let L := σ.range
  let hN := paritySectorUnitary_range_normalizes G hP s hn
  let _ : Fintype L := Fintype.ofSurjective σ.rangeRestrict σ.rangeRestrict_surjective
  have hm' := (paritySectorUnitary_range_fourthMoment (e := e) G hP).trans hm
  have hperm := parityWirePermutation_mem_sectorUnitary_range (e := e) G hP
  rintro ⟨N,hNnormal,hNsimple,a,f,hmodel⟩
  obtain ⟨S,hSnormal,hSsimple,_,_,hAut⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hd hd' hm'
  have heq := actualPauli_normal_simple_eq s L hN hperm hd hd' hm'
    N S hNnormal hSnormal hNsimple hSsimple
  subst S
  have hfull := actualPauli_eq_full_of_even_symplectic_socle s L hN hperm hd hd' hm'
    N hAut hmodel
  exact canonical_labelQuotient_eq_symplectic_of_ordinary_range G hP s hn hpair hN hfull

/-- Any recognized even-characteristic classical model of the actual
simple normal subgroup gives the original full symplectic quotient. -/
theorem canonical_labelQuotient_eq_symplectic_of_even_classical_socle
    (G : GateLibrary) [Fintype (widthGroup G (d+1))] (hd : d.Prime) (hd' : 3 < d)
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
    (∃ N : Subgroup Q, N.Normal ∧ IsSimpleGroup N ∧
        ∃ (a f : ℕ) (t : StatedLieTag), t ∈ classicalTags ∧ LieModel N t a 2 f) →
      canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn =
        hyperbolicSymplectic d := by
  dsimp only
  let σ := paritySectorUnitary G (d+1) e hP
  let L := σ.range
  let hN := paritySectorUnitary_range_normalizes G hP s hn
  let _ : Fintype L := Fintype.ofSurjective σ.rangeRestrict σ.rangeRestrict_surjective
  have hm' := (paritySectorUnitary_range_fourthMoment (e := e) G hP).trans hm
  have hperm := parityWirePermutation_mem_sectorUnitary_range (e := e) G hP
  rintro ⟨N,hNnormal,hNsimple,a,f,t,ht,hmodel⟩
  have hfull := actualPauli_eq_full_of_even_classical_socle s L hN hperm hd hd' hm'
    N hNnormal hNsimple ht hmodel
  exact canonical_labelQuotient_eq_symplectic_of_ordinary_range G hP s hn hpair hN hfull

/-- At sufficiently large prime width an actual even-characteristic
Lie model for the simple normal subgroup gives the full original quotient. -/
theorem canonical_labelQuotient_eq_symplectic_of_even_socle
    (G : GateLibrary) [Fintype (widthGroup G (d+1))] (hd : d.Prime) (hd' : 3 < d)
    (hlarge : titsProjectiveOrderBound < d)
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
    (∃ N : Subgroup Q, N.Normal ∧ IsSimpleGroup N ∧ EvenLieType N) →
      canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn =
        hyperbolicSymplectic d := by
  dsimp only
  let σ := paritySectorUnitary G (d+1) e hP
  let L := σ.range
  let hN := paritySectorUnitary_range_normalizes G hP s hn
  let _ : Fintype L := Fintype.ofSurjective σ.rangeRestrict σ.rangeRestrict_surjective
  have hm' := (paritySectorUnitary_range_fourthMoment (e := e) G hP).trans hm
  have hperm := parityWirePermutation_mem_sectorUnitary_range (e := e) G hP
  rintro ⟨N,hNnormal,hNsimple,t,a,f,_,hmodel⟩
  have hfull := actualPauli_eq_full_of_even_socle s L hN hperm hd hd' hm' hlarge
    N hNnormal hNsimple hmodel
  exact canonical_labelQuotient_eq_symplectic_of_ordinary_range G hP s hn hpair hN hfull

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
