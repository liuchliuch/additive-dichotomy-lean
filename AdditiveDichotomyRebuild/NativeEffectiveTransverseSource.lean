import AdditiveDichotomyRebuild.NativeEffectiveTransverseEntries
import AdditiveDichotomyRebuild.NativeEffectiveCleanControlSource
import AdditiveDichotomyRebuild.NativeEffectiveWordLogScalar

/-! Keep the numerical entries of the actual nonscalar word-log source.
This makes them available to any subsequent fixed transverse recipe. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveTransverse

open GateSemantics ProjectiveTower NativeLocalMatrixLog NativeEffectiveCleanControl
open NativeInfiniteWordLogControl EncodedNativeLieControls PositiveWordSubstitution
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def wordLogPrograms {G : GateLibrary} {n : ℕ} (w : SignedWord G n)
    (hnear : operatorNorm (evaluateSigned w-1) ≤ 1/2) :
    MatrixPrograms (matrixLog (evaluateSigned w)) :=
  fun y x => ⟨wordLogScalarRe w hnear y x,wordLogScalarIm w hnear y x⟩

def wordHermitianPrograms {G : GateLibrary} {n : ℕ} (w : SignedWord G n)
    (hnear : operatorNorm (evaluateSigned w-1) ≤ 1/2) :
    MatrixPrograms ((-Complex.I) • matrixLog (evaluateSigned w)) :=
  matrixPrograms_smul EntryProgram.imaginaryUnit.neg (wordLogPrograms w hnear)

theorem exists_word_generator_with_programs (G : GateLibrary)
    (hM : ¬ SatisfiesMonomialCondition G)
    (hinf : ∃ n, ¬ Finite (projectiveWidthGroup G n)) :
    ∃ (n : ℕ) (A : QubitMatrix n),
      A.conjTranspose = A ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      (¬ ∃ c : ℂ, A = c • (1 : QubitMatrix n)) ∧ Generator G (skewOperator A) ∧
      Nonempty (MatrixPrograms A) := by
  obtain ⟨n,w,A,hnear,hmem,hA,hHerm,htrace,hne,hnonscalar,_⟩ :=
    exists_word_log_polynomial_native_control_mem G hM hinf
  have hsmall : operatorNorm (evaluateSigned w-1) ≤ 1/2 := by
    simpa only [operatorNorm_eq] using hnear.le
  have he : Complex.I • A = matrixLog (evaluateSigned w) := by
    rw [hA,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  refine ⟨n,A,hHerm,htrace,hne,hnonscalar,?_,?_⟩
  · change Generator G (matrixOperator (Complex.I • A))
    rw [he]
    exact wordGenerator w hsmall hmem
  · rw [hA]
    exact ⟨wordHermitianPrograms w hsmall⟩

end
end AdditiveDichotomyRebuild.NativeEffectiveTransverse
