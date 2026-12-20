import AdditiveDichotomyRebuild.NativeWordCoordinateComputation

/-! Coordinate computation for the original native library.  The bracket
basis, inverse Gram matrix and precision constants are all obtained from
`G,n`; none is a numerical or Lie theoretic oracle supplied to the program. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveCoordinateComputation
open GateSemantics ComputationalBitModel PositiveWordSubstitution NativeLocalMatrixLog
open NativeWordBracketCoordinates NativeEffectiveWordBracketPreprocessing
open NativeWordCoordinateComputation BinaryFixedComplexMatrix
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

def nativeCoordinateProgram (G : GateLibrary) (n : ℕ) : Binary → Binary :=
  coordinateProgram (nativePreprocessing G n)

theorem bitPolyTime_nativeCoordinateProgram (G : GateLibrary) (n : ℕ) :
    BitPolyTime (nativeCoordinateProgram G n) := bitPolyTime_coordinateProgram _

theorem nativeCoordinateProgram_correct (G : GateLibrary) (n : ℕ) (bits : Binary) :
    let p := nativePreprocessing G n
    ∃ C : Data p.size, nativeCoordinateProgram G n bits = (matrixCodec p.size).put C ∧
      ∀ (i j : Fin p.size), j.val = 0 →
        ‖matrixValue C (commonClock p bits).length i j -
          (gramCoordinate (fun k => wordLogBracket (p.left k) (p.right k))
            (originalX (n := n) bits) i : ℂ)‖ ≤
              (2 : ℝ)^(-((accuracyClock bits).length : ℤ)) :=
  coordinateProgram_correct (nativePreprocessing G n) bits

variable {G : GateLibrary} {n : ℕ} {H : Submonoid (QubitMatrix n)}
  {hclosed : IsClosed (H : Set (QubitMatrix n))}

/-- Read the real coefficient from the first column.  Defining its zero
column using the row also covers a zero dimensional flow Lie algebra. -/
def approximateCoefficient (p : Preprocessing G n H hclosed) (bits : Binary)
    (i : Fin p.size) : ℝ :=
  (matrixValue (coordinateData p bits) (commonClock p bits).length i
    ⟨0, Nat.zero_lt_of_lt i.isLt⟩).re

theorem approximateCoefficient_error (p : Preprocessing G n H hclosed) (bits : Binary)
    (i : Fin p.size) :
    |approximateCoefficient p bits i -
      gramCoordinate (fun k => wordLogBracket (p.left k) (p.right k))
        (originalX (n := n) bits) i| ≤ (2 : ℝ)^(-((accuracyClock bits).length : ℤ)) := by
  obtain ⟨C, hC, herr⟩ := coordinateProgram_correct p bits
  have hC' : C = coordinateData p bits := by
    apply (matrixCodec p.size).put_injective
    exact hC.symm.trans (coordinateProgram_encoded p bits)
  subst C
  have h := herr i ⟨0, Nat.zero_lt_of_lt i.isLt⟩ rfl
  have hreal := (Complex.abs_re_le_norm _).trans h
  simpa only [Complex.sub_re, Complex.ofReal_re, approximateCoefficient] using hreal

/-- The numerical coefficients reconstruct the original parsed tangent
matrix with an explicit error, using the actual native word brackets. -/
theorem approximate_reconstruction_error (p : Preprocessing G n H hclosed) (bits : Binary)
    (hX : originalX (n := n) bits ∈ ClosedMatrixFlowLie.matrixFlowLieSubalgebra H hclosed) :
    operatorNorm ((∑ i, approximateCoefficient p bits i •
        wordLogBracket (p.left i) (p.right i)) - originalX (n := n) bits) ≤
      (∑ i, operatorNorm (wordLogBracket (p.left i) (p.right i))) *
        (2 : ℝ)^(-((accuracyClock bits).length : ℤ)) := by
  rw [← reconstruct p _ hX, ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  calc
    operatorNorm (∑ i, (approximateCoefficient p bits i -
        gramCoordinate (fun k => wordLogBracket (p.left k) (p.right k))
          (originalX (n := n) bits) i) • wordLogBracket (p.left i) (p.right i)) ≤
      ∑ i, operatorNorm ((approximateCoefficient p bits i -
        gramCoordinate (fun k => wordLogBracket (p.left k) (p.right k))
          (originalX (n := n) bits) i) • wordLogBracket (p.left i) (p.right i)) := by
      simpa only [operatorNorm_eq] using (norm_sum_le Finset.univ
        (fun i => (approximateCoefficient p bits i -
          gramCoordinate (fun k => wordLogBracket (p.left k) (p.right k))
            (originalX (n := n) bits) i) • wordLogBracket (p.left i) (p.right i)))
    _ ≤ ∑ i, (2 : ℝ)^(-((accuracyClock bits).length : ℤ)) *
        operatorNorm (wordLogBracket (p.left i) (p.right i)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [operatorNorm_eq, norm_smul, Real.norm_eq_abs, ← operatorNorm_eq]
      exact mul_le_mul_of_nonneg_right (approximateCoefficient_error p bits i) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

end
end AdditiveDichotomyRebuild.NativeEffectiveCoordinateComputation
