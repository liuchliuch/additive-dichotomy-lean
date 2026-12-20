import AdditiveDichotomyRebuild.PositiveNativeWordCodecDispatch
import AdditiveDichotomyRebuild.NativeWordCoordinateComputationError
import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixPowersSize

/-! Physical size bounds for native word outputs and bounded fixed-point
matrix requests. These are used to show the recursive machine's cap never
clips a valid request or a valid correction. -/
namespace AdditiveDichotomyRebuild.NativeCompilerSize
open GateSemantics PositiveWordSubstitution PositiveNativeWordCodec
open ComputationalBitModel Computability BinaryFramedListFold
open BinaryFixedComplexMatrix BinaryComplexFixedPrecision
open NativeLocalMatrixLog BinaryFiniteAlgebraicMatrixLog
open AdditiveDichotomyReconstruction.AlgebraicBisectionBits (fits)
open BinaryNaturalPower (pack)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

def letterSize (G : GateLibrary) (n : ℕ) : ℕ :=
  (signedAlphabet G n).foldr (fun a m => max (block (signedApplicationPayload a)).length m) 0

theorem letter_length_le {G : GateLibrary} {n : ℕ} (a : SignedApplication G n) :
    (block (signedApplicationPayload a)).length ≤ letterSize G n := by
  have h : a ∈ signedAlphabet G n := mem_signedAlphabet G n a
  unfold letterSize
  generalize signedAlphabet G n = xs at h ⊢
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem itemStream_length_le {G : GateLibrary} {n : ℕ} (w : SignedWord G n) :
    (stream (w.map signedApplicationPayload)).length ≤ w.length * letterSize G n := by
  induction w with
  | nil => simp [stream]
  | cons a w ih =>
    rw [List.map_cons, stream_cons, List.length_append, List.length_cons, Nat.add_mul]
    simpa only [Nat.one_mul, Nat.add_comm] using Nat.add_le_add (letter_length_le a) ih

theorem encodedWord_length_le {G : GateLibrary} {n : ℕ} (w : SignedWord G n) :
    (encodeSignedWord w).length ≤ (letterSize G n+2)*w.length+2 := by
  have hn : (encodeNat w.length).length ≤ w.length := by
    apply BinaryNaturalPower.canonical_length_le _ (BinaryAdditionMachine.canonical_encodeNat _)
    rw [BinaryAdditionMachine.valueBits_encodeNat]
    exact Nat.lt_two_pow_self
  rw [encodeSignedWord_eq, List.length_append]
  change (block (encodeNat w.length)).length+_ ≤ _
  rw [length_block]
  have hw := itemStream_length_le w
  nlinarith

private theorem fits_of_fixedValue {m : ℕ} {z : ℤ}
    (h : |BinaryDyadicFixedPrecision.fixedValue z m| ≤ 2) : fits (m+2) z := by
  have hp : (0:ℝ)<2^m := by positivity
  unfold BinaryDyadicFixedPrecision.fixedValue at h
  rw [abs_div, abs_of_pos hp] at h
  have hb := (div_le_iff₀ hp).1 h
  have hreal : |(z:ℝ)| < (2:ℝ)^(m+2) := by
    rw [pow_add]
    norm_num
    linarith
  rcases abs_lt.mp hreal with ⟨hl,hr⟩
  unfold fits
  exact ⟨le_of_lt (by exact_mod_cast hl), by exact_mod_cast hr⟩

theorem matrixFits_of_operatorNorm {d m : ℕ} (A : Data d)
    (h : operatorNorm (matrixValue A m) ≤ 2) : matrixFits (m+2) A := by
  intro i j
  have he := (NativeWordCoordinateComputation.norm_matrix_entry_le (matrixValue A m) i j).trans h
  refine ⟨fits_of_fixedValue ?_, fits_of_fixedValue ?_⟩
  · simpa only [matrixValue, value_re] using ((Complex.abs_re_le_norm _).trans he)
  · simpa only [matrixValue, value_im] using ((Complex.abs_im_le_norm _).trans he)

theorem matrixCodec_length_of_operatorNorm {d m : ℕ} (A : Data d)
    (h : operatorNorm (matrixValue A m) ≤ 2) :
    ((matrixCodec d).put A).length ≤ d*d*(4*m+20) := by
  have hlen := matrixCodec_length_of_fits (matrixFits_of_operatorNorm A h)
  simpa only [show 4*(m+2)+12 = 4*m+20 by omega] using hlen

theorem packedMatrix_length_of_operatorNorm {d : ℕ} (clock : Binary) (A : Data d)
    (h : operatorNorm (matrixValue A clock.length) ≤ 2) :
    (pack clock ((matrixCodec d).put A)).length ≤
      (8*d*d+2)*clock.length+40*d*d+4 := by
  have hlen := matrixCodec_length_of_operatorNorm A h
  simp only [pack, List.length_append, length_block]
  nlinarith

end
end AdditiveDichotomyRebuild.NativeCompilerSize
