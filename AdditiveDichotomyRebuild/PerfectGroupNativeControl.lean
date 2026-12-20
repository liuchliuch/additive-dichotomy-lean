import AdditiveDichotomyRebuild.PerfectNativeWordApproximation
import AdditiveDichotomyRebuild.PolynomialSignedNativeControl

/-! Actual positive native clean controls from a perfect closed matrix group
with dense restricted native words. The polynomial family is derived from
the proved finite net, local chart and commutator recursion. Classical
encoded compilation and efficient specifications remain separate. -/
namespace AdditiveDichotomyRebuild.PerfectGroupNativeControl

open GateSemantics PositiveInvariantLieDecomposition ClosedMatrixFlowLie
  NativeRestrictedWordNet NativeLocalMatrixLog PositiveWordSubstitution
  PolynomialSignedNativeControl SignedWordCommutatorStability
  NativePolynomialCleanControl
open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section

variable {G : GateLibrary} {n : ℕ}

theorem polynomial_signed_flow_of_perfect_group
    (H : Submonoid (QubitMatrix n))
    (hclosed : IsClosed (H : Set (QubitMatrix n)))
    (hunitary : (H : Set (QubitMatrix n)) ⊆ unitary (QubitMatrix n))
    (hstar : ∀ U ∈ H, U.conjTranspose ∈ H)
    (hperfect : derived (matrixFlowLieSubalgebra H hclosed) = ⊤)
    (hdense : (H : Set (QubitMatrix n)) ⊆ closure (restrictedValues G n H))
    (X : QubitMatrix n) (hX : X ∈ matrixFlowLieSubalgebra H hclosed) :
    PolynomialSignedFlow G (matrixOperator X) := by
  obtain ⟨C,d,_,happrox⟩ :=
    PerfectNativeWordApproximation.exists_polynomial_signed_word_approximation
      (G := G) H hclosed hunitary hstar hperfect hdense
  intro T _hT
  refine ⟨C,d,?_⟩
  intro t _ht k _hk
  have hflow := ((mem_matrixFlowLieSubalgebra H hclosed X).mp hX).2 t
  obtain ⟨w,_,he,hl⟩ := happrox (NormedSpace.exp (t • X)) hflow k
  refine ⟨w,?_,hl⟩
  have hexp : matrixOperator (NormedSpace.exp (t • X)) =
      NormedSpace.exp (t • matrixOperator X) := by
    rw [matrixOperator_exp, matrixOperator_real_smul]
  change ‖matrixOperator (evaluateSigned w) - NormedSpace.exp (t • matrixOperator X)‖ ≤ _
  rw [← hexp, ← map_sub]
  exact he

/-- Every actual flow generator of the perfect group has positive original
native circuit approximants with polynomial gate and auxiliary budgets.
All formal inverses have been removed by the fixed-library construction. -/
theorem polynomial_native_flow_of_perfect_group
    (H : Submonoid (QubitMatrix n))
    (hclosed : IsClosed (H : Set (QubitMatrix n)))
    (hunitary : (H : Set (QubitMatrix n)) ⊆ unitary (QubitMatrix n))
    (hstar : ∀ U ∈ H, U.conjTranspose ∈ H)
    (hperfect : derived (matrixFlowLieSubalgebra H hclosed) = ⊤)
    (hdense : (H : Set (QubitMatrix n)) ⊆ closure (restrictedValues G n H))
    (X : QubitMatrix n) (hX : X ∈ matrixFlowLieSubalgebra H hclosed) :
    PolynomialNativeCleanGenerator G (matrixOperator X) := by
  apply polynomial_native_of_signed
  · change star (matrixOperator X) = -matrixOperator X
    rw [← matrixOperator_star, ((mem_matrixFlowLieSubalgebra H hclosed X).mp hX).1]
    exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)).map_neg X
  · exact polynomial_signed_flow_of_perfect_group H hclosed hunitary hstar hperfect hdense X hX

end
end AdditiveDichotomyRebuild.PerfectGroupNativeControl
