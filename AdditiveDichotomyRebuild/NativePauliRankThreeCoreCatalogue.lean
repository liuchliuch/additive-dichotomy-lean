import AdditiveDichotomyRebuild.NativePauliRankThreeCoreAlternatingNonsplit
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreEvenLinear
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreEvenSymplectic
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreEvenOrthogonal
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreEvenExceptionalAll
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreActualSUNatural

/-! Conditional classification from a catalogue model of the actual
prime-width simple normal subgroup. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open GateSemantics ProjectiveTower NativePauliEvenToUnary
open NativeParitySectorWireAction NativeParityTranspositionTrace NativeParitySubdirect
open NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.ClassicalGroups.Orthogonal CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open NativeFiniteFourthMomentAlmostSimple (sporadicProjectiveOrderBound titsProjectiveOrderBound)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Convert the two noncyclic Lie catalogues to their uniform tagged model. -/
theorem lie_model_of_catalogue_classical_or_exceptional {N : Type} [Group N]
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

/-- If the actual normal simple subgroup has a catalogue model, ambient
conjugation is faithful, the original physical sector has one of the
two remaining literal cores. A surviving unitary core has minus sign. -/
theorem canonical_physical_rank_three_omega_or_unitary_of_catalogue
    (G : GateLibrary) {k : ℕ} (hp : (k+1).Prime) {ε : Bool} {e : Bit}
    [Fintype (widthGroup G (k+2))]
    (hodd : 994 < k+1)
    (hlarge : max sporadicProjectiveOrderBound titsProjectiveOrderBound < k+1)
    (hP : ∀ g : widthGroup G (k+2), PreservesPhysicalParity (g.val.val : QubitMatrix (k+2)))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) (parityLabels (k+2) e))
    (hn : ∀ g, project (parityWidthRepresentation G (k+2) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn ≤
      TauCeti.QuadraticMap.orthogonalGroup A)
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue
      (parityWidthRepresentation G (k+2) e hP)) = 3)
    (N : Subgroup (canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn))
    [N.Normal] [IsSimpleGroup N]
    (hNA : ¬ IsMulCommutative N)
    (hfaith : Function.Injective (MulAut.conjNormal (H := N)))
    (hcat : Catalog N) :
    let Q := canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn
    elementaryGroup A ≤ Q ∨ (ε = false ∧
      ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 2),
        Nat.card F = 4 ∧ NaturalUnitaryCore F (k+1) Q) := by
  let u := parityWidthRepresentation G (k+2) e hP
  let Q := canonicalLabelQuotient s u hn
  have hU (g : widthGroup G (k+2)) :
      FiniteFormExtension.IsUnitaryMatrix (u g : Mat (parityLabels (k+2) e)) := by
    change FiniteFormExtension.IsUnitaryMatrix
      (parityWidthRepresentation G (k+2) e hP g : Mat (parityLabels (k+2) e))
    rw [← paritySectorUnitary_toUnits G hP g]
    let U := paritySectorUnitary G (k+2) e hP g
    change FiniteFormExtension.IsUnitaryMatrix U.val
    exact ⟨Matrix.mem_unitaryGroup_iff'.mp U.property,Matrix.mem_unitaryGroup_iff.mp U.property⟩
  have hk : 4 ≤ k := by omega
  have hTits : titsProjectiveOrderBound < k+1 := (max_lt_iff.mp hlarge).2
  have hLie (hc : CFSG.Milestones.ClassicalRep N ∨ ExceptionalRep N) :
      elementaryGroup A ≤ Q ∨ (ε = false ∧
        ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 2),
          Nat.card F = 4 ∧ NaturalUnitaryCore F (k+1) Q) := by
    obtain ⟨t,n,p,f,h⟩ := lie_model_of_catalogue_classical_or_exceptional hc
    by_cases hp2 : p = 2
    swap
    · exact (canonical_rank_three_no_odd_socle G hodd hP A hA s hn hO N hfaith hp2 h).elim
    subst p
    by_cases ht : t ∈ classicalTags
    swap
    · exact (canonical_physical_rank_three_no_even_exceptional G hk hp hTits
        hP A hA s hn hO hm N hfaith ht h).elim
    have orth (b : Bool) (ho : LieModel N (if b then .POmegaPlus else .POmegaMinus) n 2 f) :
        elementaryGroup A ≤ Q := by
      have hE := (canonical_rank_three_even_orthogonal_is_literal_omega
        hk hp A hA s u hn hO hU hm N hNA hfaith ho).2.2.2
      exact hE ▸ Subgroup.map_subtype_le N
    cases t with
    | PSL => exact (canonical_physical_rank_three_no_even_linear G hk hp hP A hA s hn hO hm N hfaith h).elim
    | PSU => exact Or.inr (canonical_rank_three_natural_unitary_of_actual_model
        (by omega) hp A hA s u hn hO hU hm N hfaith h)
    | PSp => exact (canonical_rank_three_no_even_symplectic_socle hk hp A hA s u hn hO hU hm N hfaith h).elim
    | POmegaOdd => exact (h.admissible.2.2.2 rfl).elim
    | POmegaPlus => exact Or.inl (orth true h)
    | POmegaMinus => exact Or.inl (orth false h)
    | _ => simp [classicalTags] at ht
  rcases hcat with ⟨p,_,⟨j⟩⟩ | ⟨m,hm5,h⟩ | h | h | h
  · exact (hNA (IsMulCommutative.of_comm fun a b => j.injective (by
      rw [map_mul,map_mul,mul_comm]))).elim
  · obtain ⟨b⟩ := h
    obtain ⟨q,hq,hqLarge,hqSign⟩ :
        ∃ q : ℕ, q.Prime ∧ 4*(k+1) < q ∧
          q ∣ if ε then 2^(k+1)-1 else 2^(k+1)+1 := by
      cases ε
      · exact exists_large_prime_divisor_prime_binary_plus hp (by omega)
      · exact exists_large_prime_divisor_prime_mersenne hp (by omega)
    exact (canonical_rank_three_no_alternating_of_sign_prime
      hk hp hq hqLarge hqSign A hA s u hn hO hU hm N hfaith hm5 b).elim
  · exact hLie (Or.inl h)
  · exact hLie (Or.inr h)
  · exact ((canonical_rank_three_no_fixed_socles hk hp A hA s u hn hO hU hm N hfaith hlarge).1 h).elim

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
