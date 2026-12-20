import AdditiveDichotomyRebuild.ClosedMatrixWordLogBasisCoordinates
import AdditiveDichotomyRebuild.NativeRestrictedWordNet

/-! Dense evaluated signed words give a spanning family of actual principal logs
in the flow Lie algebra. Both the word restriction and the small radius are real
matrix conditions. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixWordLogBasis

noncomputable section
open Filter GateSemantics PositiveWordSubstitution NativeLocalMatrixLog
  NativeRestrictedWordNet ClosedMatrixFlowLie
open scoped Topology Matrix Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing

/-- Original signed words whose evaluated matrices are small elements of `H`. -/
def SmallWord (G : GateLibrary) (n : ℕ) (H : Submonoid (QubitMatrix n)) (ε : ℝ) :=
  {w : SignedWord G n // evaluateSigned w ∈ H ∧ ‖evaluateSigned w - 1‖ < ε}

def smallWordLogs (G : GateLibrary) (n : ℕ) (H : Submonoid (QubitMatrix n)) (ε : ℝ) :
    Set (QubitMatrix n) :=
  Set.range (fun w : SmallWord G n H ε => matrixLog (evaluateSigned w.val))

/-- A small group logarithm is in the closed real span of actual small word
logarithms. The words approximating the group element come from the given
restricted-word density, not an arbitrary matrix family. -/
theorem groupLog_mem_wordLog_span (G : GateLibrary) (n : ℕ)
    (H : Submonoid (QubitMatrix n))
    (hunitary : (H : Set (QubitMatrix n)) ⊆ unitary (QubitMatrix n))
    (hdense : (H : Set (QubitMatrix n)) ⊆ closure (restrictedValues G n H))
    (ε : ℝ) (hhalf : ε ≤ 1 / 2)
    (U : QubitMatrix n) (hU : U ∈ H) (hsmall : ‖U - 1‖ < ε) :
    matrixLog U ∈ Submodule.span ℝ (smallWordLogs G n H ε) := by
  let O : Set (QubitMatrix n) := {V | ‖V - 1‖ < ε}
  have hopen : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  have hcl : U ∈ closure (O ∩ restrictedValues G n H) :=
    hopen.inter_closure ⟨hsmall, hdense hU⟩
  obtain ⟨V, hV, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  have hdom (j : ℕ) : V j ∈ {W : QubitMatrix n |
      W ∈ unitary (QubitMatrix n) ∧ ‖W - 1‖ < 1 / 2} := by
    obtain ⟨w, hw⟩ := (hV j).2
    refine ⟨?_, ((hV j).1 : ‖V j - 1‖ < ε).trans_le hhalf⟩
    rw [← hw]
    exact hunitary w.property
  have hloglim : Tendsto (fun j => matrixLog (V j)) atTop (𝓝 (matrixLog U)) :=
    (continuousOn_matrixLog_half U ⟨hunitary hU, hsmall.trans_le hhalf⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hdom⟩)
  apply (Submodule.span ℝ (smallWordLogs G n H ε)).closed_of_finiteDimensional.mem_of_tendsto hloglim
  apply Eventually.of_forall
  intro j
  apply Submodule.subset_span
  obtain ⟨w, hw⟩ := (hV j).2
  refine ⟨⟨w.val, w.property, ?_⟩, ?_⟩
  · simpa only [hw, O, Set.mem_ofPred_eq] using (hV j).1
  · exact congrArg matrixLog hw

/-- The real span of small actual word logs is exactly the actual flow Lie
algebra. The local-chart premise is instantiated internally in the final basis
selection theorem. -/
theorem wordLog_span_eq_flow (G : GateLibrary) (n : ℕ)
    (H : Submonoid (QubitMatrix n)) (hclosed : IsClosed (H : Set (QubitMatrix n)))
    (hunitary : (H : Set (QubitMatrix n)) ⊆ unitary (QubitMatrix n))
    (hdense : (H : Set (QubitMatrix n)) ⊆ closure (restrictedValues G n H))
    (ε : ℝ) (hε : 0 < ε) (hhalf : ε ≤ 1 / 2)
    (hlocal : ∀ U ∈ H, ‖U - 1‖ < ε → matrixLog U ∈ matrixFlowLieSubalgebra H hclosed) :
    Submodule.span ℝ (smallWordLogs G n H ε) =
      (matrixFlowLieSubalgebra H hclosed).toSubmodule := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro X ⟨w, rfl⟩
    exact hlocal _ w.property.1 w.property.2
  · intro X hX
    have hflow := (mem_matrixFlowLieSubalgebra H hclosed X).mp hX
    obtain ⟨d, hd, hexp⟩ := exists_small_log_exp (ι := Bits n) ε hε
    obtain ⟨c, hc, hcx⟩ := exists_pos_mul_lt hd ‖X‖
    have hnorm : ‖c • X‖ < d := by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_comm] using hcx
    have hskew : (c • X)ᴴ = -(c • X) := by
      simp only [Matrix.conjTranspose_smul, star_trivial, hflow.1, smul_neg]
    obtain ⟨hsmall, he⟩ := hexp (c • X) hskew hnorm
    have hm := groupLog_mem_wordLog_span G n H hunitary hdense ε hhalf
      (NormedSpace.exp (c • X)) (hflow.2 c) hsmall
    rw [he] at hm
    have hs := (Submodule.span ℝ (smallWordLogs G n H ε)).smul_mem c⁻¹ hm
    simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using hs

/-- Actual word logs as vectors in the exact flow Lie algebra. -/
def wordLogVector (G : GateLibrary) (n : ℕ)
    (H : Submonoid (QubitMatrix n)) (hclosed : IsClosed (H : Set (QubitMatrix n)))
    (ε : ℝ)
    (hlocal : ∀ U ∈ H, ‖U - 1‖ < ε → matrixLog U ∈ matrixFlowLieSubalgebra H hclosed)
    (w : SmallWord G n H ε) : (matrixFlowLieSubalgebra H hclosed).toSubmodule :=
  ⟨matrixLog (evaluateSigned w.val), hlocal _ w.property.1 w.property.2⟩

theorem wordLogVectors_span_top (G : GateLibrary) (n : ℕ)
    (H : Submonoid (QubitMatrix n)) (hclosed : IsClosed (H : Set (QubitMatrix n)))
    (hunitary : (H : Set (QubitMatrix n)) ⊆ unitary (QubitMatrix n))
    (hdense : (H : Set (QubitMatrix n)) ⊆ closure (restrictedValues G n H))
    (ε : ℝ) (hε : 0 < ε) (hhalf : ε ≤ 1 / 2)
    (hlocal : ∀ U ∈ H, ‖U - 1‖ < ε → matrixLog U ∈ matrixFlowLieSubalgebra H hclosed) :
    Submodule.span ℝ (Set.range (wordLogVector G n H hclosed ε hlocal)) = ⊤ := by
  apply (Submodule.span_range_subtype_eq_top_iff
    (matrixFlowLieSubalgebra H hclosed).toSubmodule
    (fun w : SmallWord G n H ε => hlocal _ w.property.1 w.property.2)).mpr
  exact wordLog_span_eq_flow G n H hclosed hunitary hdense ε hε hhalf hlocal

end
end AdditiveDichotomyRebuild.ClosedMatrixWordLogBasis
