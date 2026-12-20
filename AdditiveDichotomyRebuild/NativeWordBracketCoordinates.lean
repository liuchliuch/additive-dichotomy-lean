import AdditiveDichotomyRebuild.NativeWordBracketCoordinatesBasis
import AdditiveDichotomyRebuild.NativeWordBracketCoordinatesGram

/-! Actual original-word bracket bases with explicit inverse-Gram coordinates.
All finite preprocessing data are selected from the group and restricted native
word density. The coordinate formula is a finite real matrix inverse and sum;
no abstract right inverse or coordinate oracle is an input. -/
namespace AdditiveDichotomyRebuild.NativeWordBracketCoordinates
open GateSemantics PositiveWordSubstitution NativeLocalMatrixLog NativeRestrictedWordNet
  ClosedMatrixFlowLie PositiveInvariantLieDecomposition
open scoped BigOperators Matrix Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Finite original words select a genuine basis of actual log brackets.
The displayed real trace Gram matrix is nonsingular, its literal inverse gives
exact coordinates, and the fixed explicit coordinate bound controls every
coefficient in the physical L2 operator norm. -/
theorem exists_native_word_bracket_coordinates (G : GateLibrary) (n : ℕ)
    (H : Submonoid (QubitMatrix n)) (hclosed : IsClosed (H : Set (QubitMatrix n)))
    (hunitary : (H : Set (QubitMatrix n)) ⊆ unitary (QubitMatrix n))
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (hperfect : derived (matrixFlowLieSubalgebra H hclosed) = ⊤)
    (hdense : (H : Set (QubitMatrix n)) ⊆ closure (restrictedValues G n H)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∃ d N : ℕ, ∃ u v : Fin d → SignedWord G n,
        ∃ b : Module.Basis (Fin d) ℝ (matrixFlowLieSubalgebra H hclosed).toSubmodule,
          (∀ i, evaluateSigned (u i) ∈ H ∧ evaluateSigned (v i) ∈ H ∧
            ‖evaluateSigned (u i) - 1‖ < ε ∧ ‖evaluateSigned (v i) - 1‖ < ε ∧
            (u i).length ≤ N ∧ (v i).length ≤ N ∧
            (b i : QubitMatrix n) = wordLogBracket (u i) (v i)) ∧
          (traceGram (fun i => wordLogBracket (u i) (v i))).det ≠ 0 ∧
          0 < gramCoordinateBound (fun i => wordLogBracket (u i) (v i)) ∧
          (∀ X ∈ matrixFlowLieSubalgebra H hclosed,
            (∑ j, gramCoordinate (fun i => wordLogBracket (u i) (v i)) X j •
              wordLogBracket (u j) (v j)) = X) ∧
          (∀ (X : QubitMatrix n) (j : Fin d),
            |gramCoordinate (fun i => wordLogBracket (u i) (v i)) X j| ≤
              gramCoordinateBound (fun i => wordLogBracket (u i) (v i)) * ‖X‖) := by
  obtain ⟨ε,hε,hhalf,d,N,u,v,b,hwords⟩ :=
    exists_signed_word_bracket_basis G n H hclosed hunitary hstar hperfect hdense
  have heq : (fun i => (b i : QubitMatrix n)) = fun i => wordLogBracket (u i) (v i) := by
    funext i
    exact (hwords i).2.2.2.2.2.2
  refine ⟨ε,hε,hhalf,d,N,u,v,b,hwords,?_,gramCoordinateBound_pos _,?_,gramCoordinate_bound _⟩
  · rw [← heq]
    exact traceGram_basis_det_ne_zero _ b
  · intro X hX
    have h := gramCoordinate_basis_reconstruct _ b ⟨X,hX⟩
    rw [heq] at h
    simpa only [show ∀ i, (b i : QubitMatrix n) = wordLogBracket (u i) (v i) from
      fun i => (hwords i).2.2.2.2.2.2] using! h

/-- The formula exposed for numerical evaluation is literally an inverse real
Gram matrix multiplied by the finite vector of real trace pairings. -/
theorem gramCoordinate_explicit {G : GateLibrary} {n d : ℕ}
    (u v : Fin d → SignedWord G n) (X : QubitMatrix n) (j : Fin d) :
    gramCoordinate (fun i => wordLogBracket (u i) (v i)) X j =
      ∑ k, (traceGram (fun i => wordLogBracket (u i) (v i)))⁻¹ j k *
        (Matrix.trace ((wordLogBracket (u k) (v k))ᴴ * X)).re := rfl

end
end AdditiveDichotomyRebuild.NativeWordBracketCoordinates
