import AdditiveDichotomyRebuild.NativeDihedralSectorDegreeExact
import AdditiveDichotomyRebuild.NativePhysicalWireAlternatingFaithful
import AdditiveDichotomyRebuild.NativeFiniteLocalMomentWireAlternating

/-! The literal projective images of both D3 multiplicity actions contain
alternating groups acting on the original wires. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower TensorSquareReduction
open NativeUnaryBootstrapAssembly FiniteTowerPreparation FiniteCharacterMultiplicity
open NativeBulkMultiplicityRigidity
open NativeFiniteLocalMomentDegreesWithPairing NativePhysicalWireAlternatingFaithful
open NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open NativeExtraspecialPauliFrameProjective NativeParityOrthogonalGraph
open Representation MultiplicityDeficitBounds Matrix
open scoped MonoidAlgebra

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem six_mul_width_succ_lt_power {n : ℕ} (hn : 6 ≤ n) :
    6 * (n+1) < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
      rw [pow_succ]
      omega

/-- The physical width group contains all wire permutations. Evaluation
of a multiplicity intertwiner gives its literal invariant physical slice. -/
theorem preparedDihedralLocal_wireAlternating
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {n : ℕ} (hn : 6 ≤ n) (hwire : wireAlternatingCutoff ≤ n) (he : Even n) (i : Fin 3)
    {d : ℕ} (A : widthGroup (preparedLibrary G) n →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralLocalAction G hf hm e n i)
      (MultiplicityBellForms.representation A)) :
    BigWireAlternating (sectorImage (matrixUnitHom A)) := by
  let J := preparedLibrary G
  let hfJ := preparedFinite G hf
  let hmJ := preparedNonmonomial G hm
  let heJ := preparedLibrary_hasExactUnaryCharacters G
  let τ := nativeDihedralGaugeType J hfJ hmJ heJ e i
  let σ := physicalRepresentation (characterLift J hfJ hmJ) n
  letI : τ.IsIrreducible := dihedralGaugeType_irreducible
    (nativeDihedralProjectiveEquiv J hfJ hmJ heJ e) i
  letI : Nontrivial (dihedralType i).V :=
    IsSimpleModule.nontrivial ℂ[D3Perm] (dihedralType i).ρ.asModule
  obtain ⟨v,hv⟩ := exists_ne (0 : (dihedralType i).V)
  let j : (Fin d→ℂ) →ₗ[ℂ] State n :=
    (evaluation τ σ v).comp E.toLinearEquiv.symm.toLinearMap
  have hj : Function.Injective j :=
    (evaluation_injective τ σ hv).comp E.toLinearEquiv.symm.injective
  let W := widthGroupWirePermutation J n
  let u := matrixUnitHom A
  have hEquiv (p : Equiv.Perm (Fin n)) (x : Fin d→ℂ) :
      j ((u (W p)).val *ᵥ x) = applyMatrix (physicalPermutation p) (j x) := by
    have h := congrArg (fun T => T x) (E.symm.toIntertwiningMap.isIntertwining' (W p))
    change E.symm ((u (W p)).val *ᵥ x) =
      preparedDihedralLocalAction G hf hm e n i (W p) (E.symm x) at h
    change (E.symm ((u (W p)).val *ᵥ x)) v = _
    rw [h] <;> rfl
  obtain ⟨_,hd⟩ := preparedDihedralLocal_odd_degree_bound G hf hm e (by omega) he i A E
  have hwidth := six_mul_width_succ_lt_power hn
  have hdim : n+1 < Fintype.card (Fin d) := by simpa only [Fintype.card_fin] using (show n+1 < d by omega)
  have hW := projective_physical_alternating_injective (by omega : 5 ≤ n) u W j hj hEquiv hdim
  let a := W.comp (alternatingGroup (Fin n)).subtype
  exact bigWireAlternating_of_injective_wire hwire (projectiveWireAlternatingInRange u a)
    (projectiveWireAlternatingInRange_injective u a hW)

/-- Paired sectors use the same actual permutations at the doubled
width after the physical tensor-coordinate identification. -/
theorem preparedDihedralPaired_wireAlternating
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {k : ℕ} (hk : 6 ≤ k+k) (hwire : wireAlternatingCutoff ≤ k+k) (i : Fin 3)
    {d : ℕ} (A : widthGroup (preparedLibrary G) (k+k) →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralPairedAction G hf hm e k i)
      (MultiplicityBellForms.representation A)) :
    BigWireAlternating (sectorImage (matrixUnitHom A)) := by
  let J := preparedLibrary G
  let hfJ := preparedFinite G hf
  let hmJ := preparedNonmonomial G hm
  let heJ := preparedLibrary_hasExactUnaryCharacters G
  let τ := nativeDihedralGaugeType J hfJ hmJ heJ e i
  let P := pairedMultiplicityEquiv J hfJ hmJ heJ τ k
  exact preparedDihedralLocal_wireAlternating G hf hm e hk hwire ⟨k,rfl⟩ i A (P.symm.trans E)

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
