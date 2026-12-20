import AdditiveDichotomyRebuild.ProjectiveNearIdentity
import AdditiveDichotomyRebuild.NativeLocalMatrixLogCoordinates

/-!
# Explicit nonscalar local logarithms of original signed native words

Infinitude is projective, the word contains only original native gates and
formal inverses, and its logarithm is the actual convergent principal one.
This does not assert that the entire logarithm flow lies in the closure or
that a positive-word polynomial compiler has yet been constructed.
-/
namespace AdditiveDichotomyRebuild.NativeLogWordWitness
open GateSemantics ProjectiveTower PositiveWordSubstitution ProjectiveNearIdentity
open NativeLocalMatrixLog Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem signed_native_log_near_zero (G : GateLibrary) (n : ℕ)
    (hinf : ¬ Finite (projectiveWidthGroup G n)) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : SignedWord G n,
      operatorNorm (evaluateSigned w - 1) < ε ∧
      NormedSpace.exp (matrixLog (evaluateSigned w)) = evaluateSigned w ∧
      (matrixLog (evaluateSigned w)).conjTranspose = -matrixLog (evaluateSigned w) ∧
      operatorNorm (matrixLog (evaluateSigned w)) ≤ (3/2)*ε ∧
      (¬∃ z : ℂ, matrixLog (evaluateSigned w) = z • (1 : QubitMatrix n)) := by
  let r : ℝ := min (1/4) ε
  have hr : 0 < r := lt_min (by norm_num) hε
  have hc : Continuous (fun U : QubitMatrix n => operatorNorm (U-1)) := by
    simp only [operatorNorm_eq]
    fun_prop
  have hca : ContinuousAt (fun U : QubitMatrix n => operatorNorm (U-1)) (1 : QubitMatrix n) :=
    hc.continuousAt
  have ht : Set.Iio r ∈ 𝓝 (operatorNorm ((1 : QubitMatrix n)-1)) := by
    simpa [operatorNorm] using Iio_mem_nhds hr
  have hneigh : {U : QubitMatrix n | operatorNorm (U-1) < r} ∈ 𝓝 (1 : QubitMatrix n) :=
    hca.preimage_mem_nhds ht
  obtain ⟨w, hnear, hn⟩ := signed_native_word_near_identity G n hinf _ hneigh
  have he : operatorNorm (evaluateSigned w-1) < ε := hnear.trans_le (min_le_right _ _)
  have hhalf : operatorNorm (evaluateSigned w-1) ≤ 1/2 :=
    (hnear.le.trans (min_le_left _ _)).trans (by norm_num)
  have hu := evaluateSigned_isUnitary w
  obtain ⟨hexp,hstar,hbound,_⟩ := matrix_local_log_chart (evaluateSigned w) hu.1 hu.2 hhalf
  exact ⟨w,he,hexp,hstar,hbound.trans (by linarith),
    matrixLog_nonscalar _ hu.1 hu.2 (lt_of_le_of_lt hhalf (by norm_num)) hn⟩

/-- A specified Hermitian matrix is obtained from the same actual word.
The exponential equality is at time one; no unjustified whole-flow
membership or runtime conclusion is inferred from that equality. -/
theorem signed_native_hermitian_log (G : GateLibrary) (n : ℕ)
    (hinf : ¬ Finite (projectiveWidthGroup G n)) :
    ∃ (w : SignedWord G n) (A : QubitMatrix n),
      A = (-Complex.I) • matrixLog (evaluateSigned w) ∧
      A.conjTranspose=A ∧
      (¬∃ z : ℂ, A = z • (1 : QubitMatrix n)) ∧
      NormedSpace.exp (Complex.I • A) = evaluateSigned w := by
  obtain ⟨w,_,he,hs,_,hn⟩ := signed_native_log_near_zero G n hinf 1 (by norm_num)
  let A := (-Complex.I) • matrixLog (evaluateSigned w)
  have hcancel : Complex.I • A = matrixLog (evaluateSigned w) := by
    dsimp [A]
    rw [smul_smul]
    norm_num [Complex.I_mul_I]
  refine ⟨w,A,rfl,?_,?_,by rwa [hcancel]⟩
  · simp only [A, Matrix.conjTranspose_smul, hs, star_neg, Complex.star_def,
      Complex.conj_I, neg_neg]
    module
  · rintro ⟨z,hz⟩
    apply hn
    refine ⟨Complex.I*z, ?_⟩
    rw [← hcancel,hz,smul_smul]

end
end AdditiveDichotomyRebuild.NativeLogWordWitness
