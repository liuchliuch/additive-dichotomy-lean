import AdditiveDichotomyRebuild.ClosedMatrixWordLogBasis
import AdditiveDichotomyRebuild.PerfectBracketCoordinates
import AdditiveDichotomyRebuild.PositiveInvariantLieDecomposition

namespace AdditiveDichotomyRebuild.NativeWordBracketCoordinates
open GateSemantics PositiveWordSubstitution NativeLocalMatrixLog NativeRestrictedWordNet
  ClosedMatrixFlowLie ClosedMatrixWordLogBasis PositiveInvariantLieDecomposition
open scoped BigOperators Matrix Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- A literal bracket of the principal logs of two evaluated original words. -/
def wordLogBracket {G : GateLibrary} {n : ℕ} (u v : SignedWord G n) : QubitMatrix n :=
  matrixLog (evaluateSigned u) * matrixLog (evaluateSigned v) -
    matrixLog (evaluateSigned v) * matrixLog (evaluateSigned u)

/-- Actual word logs first give a basis; perfection then selects a basis from
the finite family of all brackets of those basis vectors. Both original words
and the exact bracket basis are preprocessing conclusions. -/
theorem exists_signed_word_bracket_basis (G : GateLibrary) (n : ℕ)
    (H : Submonoid (QubitMatrix n)) (hclosed : IsClosed (H : Set (QubitMatrix n)))
    (hunitary : (H : Set (QubitMatrix n)) ⊆ unitary (QubitMatrix n))
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (hperfect : derived (matrixFlowLieSubalgebra H hclosed) = ⊤)
    (hdense : (H : Set (QubitMatrix n)) ⊆ closure (restrictedValues G n H)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∃ d N : ℕ, ∃ u v : Fin d → SignedWord G n,
        ∃ b : Module.Basis (Fin d) ℝ (matrixFlowLieSubalgebra H hclosed).toSubmodule,
          ∀ i, evaluateSigned (u i) ∈ H ∧ evaluateSigned (v i) ∈ H ∧
            ‖evaluateSigned (u i) - 1‖ < ε ∧ ‖evaluateSigned (v i) - 1‖ < ε ∧
            (u i).length ≤ N ∧ (v i).length ≤ N ∧
            (b i : QubitMatrix n) = wordLogBracket (u i) (v i) := by
  let L := matrixFlowLieSubalgebra H hclosed
  obtain ⟨ε,hε,hhalf,_,d,N,w,b,hw⟩ := exists_signed_word_log_basis G n H hclosed hunitary hstar hdense
  let B : L →ₗ[ℝ] L →ₗ[ℝ] L := (LieAlgebra.ad ℝ L).toLinearMap
  have hspan : Submodule.span ℝ (Set.range (fun p : L × L => B p.1 p.2)) = ⊤ := by
    change Submodule.span ℝ (Set.range (fun p : L × L => ⁅p.1,p.2⁆)) = ⊤
    rw [← derived_span, hperfect]
    rfl
  have hbrackets := PerfectBracketCoordinates.basisBracket_span_eq_top b B hspan
  obtain ⟨m,e,j,he⟩ := exists_fin_basis_in_range
    (PerfectBracketCoordinates.basisBracketFamily b B) hbrackets
  refine ⟨ε,hε,hhalf,m,N,(fun i => w (j i).1),(fun i => w (j i).2),e,?_⟩
  intro i
  refine ⟨(hw (j i).1).1,(hw (j i).2).1,(hw (j i).1).2.1,(hw (j i).2).2.1,
    (hw (j i).1).2.2.1,(hw (j i).2).2.2.1,?_⟩
  have hi := congrArg (fun X : L => (X : QubitMatrix n)) (he i)
  change (e i : QubitMatrix n) =
    (b (j i).1 : QubitMatrix n) * (b (j i).2 : QubitMatrix n) -
      (b (j i).2 : QubitMatrix n) * (b (j i).1 : QubitMatrix n) at hi
  rw [(hw (j i).1).2.2.2, (hw (j i).2).2.2.2] at hi
  exact hi

end
end AdditiveDichotomyRebuild.NativeWordBracketCoordinates
