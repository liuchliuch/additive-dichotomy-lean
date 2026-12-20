import AdditiveDichotomyRebuild.NativePauliRankThreeCoreCanonicalSimple
import AdditiveDichotomyRebuild.NativePauliRankThreeCorePrimeConjugationKernel
import CFSG.LocalAnalysis.ComponentInitial.KProperPumpUpStatement
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! The binary core needed for mixed-sector separation follows from the
actual simple subgroup and the size of its centralizer. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open GateSemantics ProjectiveTower NativePauliEvenToUnary
open NativeParitySectorWireAction NativeParityTranspositionTrace NativeParitySubdirect
open NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.Blueprint CFSG.ClassicalGroups.Orthogonal
open CFSG.ComponentClassification.OuterAutomorphisms (inner Outer)
open CFSG.LocalAnalysis.ComponentInitial (SchreierFor)

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- When the actual centralizer has order dividing three, passing to the
outer action loses only a solvable subgroup of the quotient. -/
theorem quotient_solvable_of_conjugation_kernel_card_dvd_three
    {Q : Type*} [Group Q] (N : Subgroup Q) [N.Normal]
    (hC : Nat.card (MulAut.conjNormal (H := N)).ker ∣ 3)
    [Group.IsSolvable (Outer N)] :
    Group.IsSolvable (Q ⧸ N) := by
  let c : Q →* MulAut N := MulAut.conjNormal
  letI : Group.IsSolvable c.ker := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hC with h | h
    · letI : Subsingleton c.ker := (Nat.card_eq_one_iff_unique.mp h).1
      infer_instance
    · letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      letI : IsCyclic c.ker := isCyclic_of_prime_card h
      infer_instance
  let f : Q →* Outer N := (QuotientGroup.mk' (inner N)).comp c
  have hN : N ≤ f.ker := by
    intro q hq
    change QuotientGroup.mk' (inner N) (c q) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨⟨q,hq⟩,MulAut.conjNormal_val.symm⟩
  let f' : Q ⧸ N →* Outer N := QuotientGroup.lift N f hN
  let k : c.ker →* Q ⧸ N := (QuotientGroup.mk' N).comp c.ker.subtype
  apply Group.isSolvable_of_ker_le_range k f'
  intro y hy
  obtain ⟨q,rfl⟩ := QuotientGroup.mk'_surjective N y
  change f' (QuotientGroup.mk' N q) = 1 at hy
  have hq : QuotientGroup.mk' (inner N) (c q) = 1 := by
    change f q = 1
    exact (QuotientGroup.lift_mk' N hN q).symm.trans hy
  obtain ⟨t,ht⟩ := (QuotientGroup.eq_one_iff _).mp hq
  have ht' : c t.val = c q := MulAut.conjNormal_val.trans ht
  have hct : q * t.val⁻¹ ∈ c.ker := by
    change c (q * t.val⁻¹) = 1
    rw [map_mul,map_inv,ht',mul_inv_cancel]
  refine ⟨⟨q * t.val⁻¹,hct⟩,?_⟩
  change QuotientGroup.mk' N (q * t.val⁻¹) = QuotientGroup.mk' N q
  have ht₁ : QuotientGroup.mk' N t.val = 1 := (QuotientGroup.eq_one_iff _).mpr t.property
  rw [map_mul,map_inv,ht₁,inv_one,mul_one]

/-- The literal prime-rank parity quotient has a simple core for
subdirect-product separation, for either form sign. -/
theorem canonical_prime_rank_three_hasSimpleCore_of_schreier
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (schreier : SchreierFor Catalog)
    (G : GateLibrary) {k : ℕ} (hp : (k+1).Prime) (hk : 4 ≤ k)
    {ε : Bool} {e : Bit} [Fintype (widthGroup G (k+2))]
    (hP : ∀ g : widthGroup G (k+2), PreservesPhysicalParity (g.val.val : QubitMatrix (k+2)))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) (parityLabels (k+2) e))
    (hn : ∀ g, project (parityWidthRepresentation G (k+2) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn ≤
      TauCeti.QuadraticMap.orthogonalGroup A)
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue
      (parityWidthRepresentation G (k+2) e hP)) = 3) :
    HasSimpleCore (canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn) := by
  let u := parityWidthRepresentation G (k+2) e hP
  let Q := canonicalLabelQuotient s u hn
  letI : Finite Q := Finite.of_surjective (canonicalLabelProjection s u hn)
    (canonicalLabelProjection_surjective s u hn)
  obtain ⟨N,hN,hSimple,hNC,hI⟩ :=
    canonical_rank_three_actual_simple_normal_irreducible G hp hk hP A hA s hn hO hm
  letI : N.Normal := hN.1
  letI : IsSimpleGroup N := hSimple
  have hNoncomm : ∃ a b : N, a * b ≠ b * a := by
    by_contra! h
    exact hNC (IsMulCommutative.of_comm h)
  letI : Group.IsSolvable (Outer N) := schreier N hNoncomm (classify N)
  have hC := (canonical_conjugation_kernel_card_dvd_three (by omega) G hP s hn N hI).1
  exact ⟨N,hN.1,hSimple,hNC,quotient_solvable_of_conjugation_kernel_card_dvd_three N hC⟩

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
