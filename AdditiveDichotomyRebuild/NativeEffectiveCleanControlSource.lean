import AdditiveDichotomyRebuild.NativeEffectiveCleanControlSum

/-! The original infinite and nonmonomial hypotheses yield a concrete
effective nonscalar Hermitian control at some fixed native width. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveCleanControl

open GateSemantics ProjectiveTower NativeLocalMatrixLog
open NativeInfiniteWordLogControl EncodedNativeLieControls
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem exists_word_generator (G : GateLibrary)
    (hM : ¬ SatisfiesMonomialCondition G)
    (hinf : ∃ n, ¬ Finite (projectiveWidthGroup G n)) :
    ∃ (n : ℕ) (A : QubitMatrix n),
      A.conjTranspose = A ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
        (¬ ∃ c : ℂ, A = c • (1 : QubitMatrix n)) ∧ Generator G (skewOperator A) := by
  obtain ⟨n,w,A,hnear,hmem,hA,hHerm,htrace,hne,hnonscalar,_⟩ :=
    exists_word_log_polynomial_native_control_mem G hM hinf
  have he : Complex.I • A = matrixLog (PositiveWordSubstitution.evaluateSigned w) := by
    rw [hA,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  refine ⟨n,A,hHerm,htrace,hne,hnonscalar,?_⟩
  change Generator G (matrixOperator (Complex.I • A))
  rw [he]
  exact wordGenerator w (by simpa only [operatorNorm_eq] using hnear.le) hmem

end
end AdditiveDichotomyRebuild.NativeEffectiveCleanControl
