import AdditiveDichotomyRebuild.ClosedMatrixWordLogBasisSpan

/-! Finite bases selected from principal logarithms of actual evaluated original
signed words in a dense closed unitary subgroup. This is mathematical finite
preprocessing; no computational complexity claim is made. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixWordLogBasis

noncomputable section
open GateSemantics PositiveWordSubstitution NativeLocalMatrixLog NativeRestrictedWordNet
  ClosedMatrixFlowLie ClosedMatrixSubgroupLog
open scoped Matrix Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing

/-- A finite-dimensional spanning family contains an actual finite basis, with
a selected original family index for each basis vector. -/
theorem exists_fin_basis_in_range {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (v : W → V)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ d : ℕ, ∃ b : Module.Basis (Fin d) ℝ V, ∃ w : Fin d → W,
      ∀ i, b i = v (w i) := by
  classical
  let J : Set V := (linearIndepOn_empty ℝ (id : V → V)).extend (Set.empty_subset (Set.range v))
  let b0 : Module.Basis J ℝ V := Module.Basis.ofSpan hspan.ge
  let : Fintype J := FiniteDimensional.fintypeBasisIndex b0
  let b : Module.Basis (Fin (Fintype.card J)) ℝ V := b0.reindex (Fintype.equivFin J)
  have hb0 : Set.range b0 ⊆ Set.range v := Module.Basis.ofSpan_subset hspan.ge
  have hi (i : Fin (Fintype.card J)) : ∃ j : W, v j = b i := by
    apply hb0
    exact ⟨(Fintype.equivFin J).symm i, (b0.reindex_apply (Fintype.equivFin J) i).symm⟩
  choose w hw using hi
  exact ⟨Fintype.card J, b, w, fun i => (hw i).symm⟩

/-- A local chart radius and a finite basis made of actual small original-word
principal logarithms are selected internally from restricted-word density.
Each basis vector has its original signed word, subgroup membership, smallness
certificate, and a common finite word-length bound. -/
theorem exists_signed_word_log_basis (G : GateLibrary) (n : ℕ)
    (H : Submonoid (QubitMatrix n)) (hclosed : IsClosed (H : Set (QubitMatrix n)))
    (hunitary : (H : Set (QubitMatrix n)) ⊆ unitary (QubitMatrix n))
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (hdense : (H : Set (QubitMatrix n)) ⊆ closure (restrictedValues G n H)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      Submodule.span ℝ (smallWordLogs G n H ε) =
        (matrixFlowLieSubalgebra H hclosed).toSubmodule ∧
      ∃ d N : ℕ, ∃ w : Fin d → SignedWord G n,
        ∃ b : Module.Basis (Fin d) ℝ (matrixFlowLieSubalgebra H hclosed).toSubmodule,
          ∀ i, evaluateSigned (w i) ∈ H ∧ ‖evaluateSigned (w i) - 1‖ < ε ∧
            (w i).length ≤ N ∧ (b i : QubitMatrix n) = matrixLog (evaluateSigned (w i)) := by
  classical
  obtain ⟨ε, hε, hhalf, hlocal⟩ := exists_local_log_mem H hclosed hunitary hstar
  have hspan := wordLogVectors_span_top G n H hclosed hunitary hdense ε hε hhalf hlocal
  obtain ⟨d, b, w, hw⟩ := exists_fin_basis_in_range
    (wordLogVector G n H hclosed ε hlocal) hspan
  refine ⟨ε, hε, hhalf,
    wordLog_span_eq_flow G n H hclosed hunitary hdense ε hε hhalf hlocal,
    d, Finset.univ.sup (fun i : Fin d => (w i).val.length),
    (fun i => (w i).val), b, ?_⟩
  intro i
  refine ⟨(w i).property.1, (w i).property.2,
    Finset.le_sup (f := fun j : Fin d => (w j).val.length) (Finset.mem_univ i), ?_⟩
  exact congrArg (fun X : (matrixFlowLieSubalgebra H hclosed).toSubmodule =>
    (X : QubitMatrix n)) (hw i)

end
end AdditiveDichotomyRebuild.ClosedMatrixWordLogBasis
