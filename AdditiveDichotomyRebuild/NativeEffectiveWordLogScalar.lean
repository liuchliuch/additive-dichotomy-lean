import AdditiveDichotomyRebuild.NativeEffectiveScalarArithmetic
import AdditiveDichotomyRebuild.NativeWordLogNumerators

/-! Extract actual scalar programs for the physical matrix coordinates
of a fixed signed word's logarithm. The matrix program's working
precision is rounded to the scalar program's output exponent. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveCleanControl

open GateSemantics ComputationalBitModel NativeLocalMatrixLog PositiveWordSubstitution
open NativeWordLogComputation BinaryFixedComplexMatrix BinaryFiniteAlgebraicMatrixLog
open BinaryDyadicFixedPrecision BinaryIntegerArithmetic
open BinaryIntegerPolynomial (partsValue_integerCodec_put)
open BinaryNaturalDivision (bitPolyTime_const)
open FixedMatrixLogPrecision (δ δ_eq_zpow coefficientExponent)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private def coordinate (imag : Bool) (z : ℂ) : ℝ := if imag then z.im else z.re

private def selectNumerator (imag : Bool) : Binary → Binary :=
  RationalToDyadic.normalizedNumerator ∘ if imag then afterInteger else id

private theorem bitPolyTime_selectNumerator (imag : Bool) : BitPolyTime (selectNumerator imag) := by
  cases imag
  · exact RationalToDyadic.bitPolyTime_normalizedNumerator.comp bitPolyTime_id
  · exact RationalToDyadic.bitPolyTime_normalizedNumerator.comp bitPolyTime_afterInteger

private theorem selectNumerator_encoded (imag : Bool) (z : BinaryComplexFixedPrecision.Numerator) :
    selectNumerator imag (BinaryComplexFixedPrecision.pairCodec.put z) =
      integerCodec.put (if imag then z.2 else z.1) := by
  rcases z with ⟨a,b⟩
  have h := integerCodec_get_parts _ _ _ (integerCodec.get_put a (integerCodec.put b))
  change selectNumerator imag (integerCodec.put a ++ integerCodec.put b) =
    integerCodec.put (if imag then b else a)
  cases imag
  · change RationalToDyadic.normalizedNumerator (integerCodec.put a ++ integerCodec.put b) = _
    rw [RationalToDyadic.normalizedNumerator_formula,h.1]
    rfl
  · change RationalToDyadic.normalizedNumerator (afterInteger (integerCodec.put a ++ integerCodec.put b)) = _
    rw [RationalToDyadic.normalizedNumerator_formula,h.2,partsValue_integerCodec_put]
    rfl

private def indexedEntry {n : ℕ} (i j : Bits n) : Binary → Binary :=
  entryOutput (Fintype.card (Bits n)) (Fintype.equivFin (Bits n) i) (Fintype.equivFin (Bits n) j)

private def entryNumerator {G : GateLibrary} {n : ℕ} (w : SignedWord G n) (imag : Bool)
    (i j : Bits n) : Binary → Binary :=
  selectNumerator imag ∘ indexedEntry i j ∘ wordLogAlgorithm w ∘ padPrecision 1

private theorem bitPolyTime_entryNumerator {G : GateLibrary} {n : ℕ} (w : SignedWord G n)
    (imag : Bool) (i j : Bits n) : BitPolyTime (entryNumerator w imag i j) :=
  (bitPolyTime_selectNumerator imag).comp ((bitPolyTime_entryOutput _ _ _).comp
    ((bitPolyTime_wordLogAlgorithm w).comp (bitPolyTime_padPrecision 1)))

private def scalarEntryOutput {G : GateLibrary} {n : ℕ} (w : SignedWord G n)
    (imag : Bool) (i j : Bits n) : Binary → Binary :=
  truncateOutput ∘ fun bits => entryNumerator w imag i j bits ++ block (bits++bits)

private theorem bitPolyTime_scalarEntryOutput {G : GateLibrary} {n : ℕ} (w : SignedWord G n)
    (imag : Bool) (i j : Bits n) : BitPolyTime (scalarEntryOutput w imag i j) :=
  bitPolyTime_truncateOutput.comp ((bitPolyTime_entryNumerator w imag i j).append
    (BinaryCodecMachine.bitPolyTime_block.comp
      (bitPolyTime_id.append bitPolyTime_id)))

private def scalarGuard (n : ℕ) : ℕ := coefficientExponent (Fintype.card (Bits n))+15

attribute [local irreducible] wordLogAlgorithm wordLogData

private def wordLogScalar {G : GateLibrary} {n : ℕ} (w : SignedWord G n)
    (hnear : operatorNorm (evaluateSigned w-1) ≤ 1/2) (imag : Bool) (i j : Bits n) :
    ScalarProgram (coordinate imag (matrixLog (evaluateSigned w) i j)) where
  guard := scalarGuard n
  output := scalarEntryOutput w imag i j
  bitPolyTime := bitPolyTime_scalarEntryOutput w imag i j
  correct := by
    intro bits
    let source := padPrecision 1 bits
    let L := bits.length
    let p := L+scalarGuard n
    let jpair := wordLogData w source (Fintype.equivFin (Bits n) i) (Fintype.equivFin (Bits n) j)
    let z := if imag then jpair.2 else jpair.1
    obtain ⟨hc,he⟩ := wordLogData_correct w hnear source
    let exactLog := matrixLog (evaluateSigned w)
    let X := unindexedValue (Bits n) (wordLogData w source) (wordPrecisionClock n source).length
    have hb : ‖X i j-exactLog i j‖ ≤ δ (L+1) := by
      have h := entry_norm_le_operator_norm (X-exactLog) j i
      change ‖(X-exactLog) i j‖ ≤ operatorNorm (X-exactLog) at h
      simpa only [X,exactLog,source,padPrecision_length,Matrix.sub_apply,← δ_eq_zpow,L] using h.trans he
    have hp : (wordPrecisionClock n source).length = p+(L+L) := by
      simp only [source,p,L,padPrecision_length,wordPrecisionClock_length,scalarGuard]
      omega
    have hentry : coordinate imag (X i j) = fixedValue z (p+(L+L)) := by
      rw [show X i j = BinaryComplexFixedPrecision.value jpair (wordPrecisionClock n source).length from rfl, hp]
      cases imag <;> simp [coordinate,z,BinaryComplexFixedPrecision.value_re,
        BinaryComplexFixedPrecision.value_im]
    have hraw : |fixedValue z (p+(L+L))-coordinate imag (exactLog i j)| ≤ δ (L+1) := by
      rw [← hentry]
      cases imag
      · simpa [coordinate] using (Complex.abs_re_le_norm (X i j-exactLog i j)).trans hb
      · simpa [coordinate] using (Complex.abs_im_le_norm (X i j-exactLog i j)).trans hb
    refine ⟨truncateValue z (L+L), ?_, ?_⟩
    · have hencoded : entryNumerator w imag i j bits = integerCodec.put z := by
        simp only [entryNumerator,Function.comp_apply]
        have hsource : padPrecision 1 bits = source := rfl
        rw [hsource,hc]
        simp only [indexedEntry,entryOutput_formula,rawMatrix_put,selectNumerator_encoded,z,jpair]
      simp only [scalarEntryOutput,Function.comp_apply,hencoded,truncateOutput_on_encoded,List.length_append,L]
    · have hr := (fixedValue_truncate_error z p (L+L)).le
      have hδ : δ p ≤ δ (L+1) := by
        apply delta_antitone
        simp only [p,scalarGuard]
        omega
      calc
        _ ≤ δ (L+1) + δ (L+1) :=
          (abs_sub_le _ _ _).trans (add_le_add (hr.trans hδ) hraw)
        _ = _ := by rw [delta_succ]; ring

def wordLogScalarRe {G : GateLibrary} {n : ℕ} (w : SignedWord G n)
    (hnear : operatorNorm (evaluateSigned w-1) ≤ 1/2) (i j : Bits n) :
    ScalarProgram (matrixLog (evaluateSigned w) i j).re := wordLogScalar w hnear false i j

def wordLogScalarIm {G : GateLibrary} {n : ℕ} (w : SignedWord G n)
    (hnear : operatorNorm (evaluateSigned w-1) ≤ 1/2) (i j : Bits n) :
    ScalarProgram (matrixLog (evaluateSigned w) i j).im := wordLogScalar w hnear true i j

end
end AdditiveDichotomyRebuild.NativeEffectiveCleanControl
