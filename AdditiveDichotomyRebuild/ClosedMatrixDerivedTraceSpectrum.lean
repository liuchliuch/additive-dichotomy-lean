import AdditiveDichotomyRebuild.ClosedMatrixDerivedTraceProjection
import AdditiveDichotomyRebuild.SkewHermitianLieDecomposition

/-! Canonical spectral projections of an actual Hermitian matrix, grouped by
its distinct eigenvalues. Their invariance follows from commutation with the
original matrix, so no block decomposition is supplied as a hypothesis. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixDerivedTrace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators Matrix Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- The exact unitary eigenbasis coordinate change from the spectral theorem. -/
def eigenFrame {A : Mat} (hA : A.IsHermitian) : Mat ≃⋆ₐ[ℂ] Mat :=
  Unitary.conjStarAlgAut ℂ Mat (star hA.eigenvectorUnitary)

theorem eigenFrame_matrix {A : Mat} (hA : A.IsHermitian) :
    eigenFrame hA A = Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) :=
  hA.conjStarAlgAut_star_eigenvectorUnitary

/-- The literal coordinate projector onto all entries of a specified weight. -/
def weightDiagonal (v : ι → ℝ) (c : ℝ) : Mat := by
  classical
  exact Matrix.diagonal (fun i => if v i = c then 1 else 0)

@[simp] theorem weightDiagonal_idempotent (v : ι → ℝ) (c : ℝ) :
    weightDiagonal v c * weightDiagonal v c = weightDiagonal v c := by
  classical
  ext i j
  simp only [weightDiagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp

omit [Fintype ι] in
@[simp] theorem weightDiagonal_selfAdjoint (v : ι → ℝ) (c : ℝ) :
    (weightDiagonal v c)ᴴ = weightDiagonal v c := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hv : v i = c <;> simp [weightDiagonal, hv]
  · simp [weightDiagonal, Matrix.conjTranspose_apply, hij, Ne.symm hij]

/-- Canonical whole-matrix spectral projector for a real eigenvalue. -/
def eigenProjection {A : Mat} (hA : A.IsHermitian) (c : ℝ) : Mat :=
  (eigenFrame hA).symm (weightDiagonal hA.eigenvalues c)

theorem eigenProjection_idempotent {A : Mat} (hA : A.IsHermitian) (c : ℝ) :
    eigenProjection hA c * eigenProjection hA c = eigenProjection hA c := by
  rw [eigenProjection, ← map_mul, weightDiagonal_idempotent]

theorem eigenProjection_selfAdjoint {A : Mat} (hA : A.IsHermitian) (c : ℝ) :
    (eigenProjection hA c)ᴴ = eigenProjection hA c := by
  change star ((eigenFrame hA).symm _) = _
  rw [← map_star]
  exact congrArg (eigenFrame hA).symm (weightDiagonal_selfAdjoint hA.eigenvalues c)

theorem entry_zero_of_commute_diagonal (v : ι → ℝ) (U : Mat)
    (hU : Commute U (Matrix.diagonal (fun i => (v i : ℂ))))
    (i j : ι) (hne : v i ≠ v j) : U i j = 0 := by
  have he := congrArg (fun M : Mat => M i j) hU.eq
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  have hn : (v j : ℂ) - (v i : ℂ) ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast Ne.symm hne)
  have hz : U i j * ((v j : ℂ) - (v i : ℂ)) = 0 := by
    linear_combination he
  exact (mul_eq_zero.mp hz).resolve_right hn

theorem commute_weightDiagonal (v : ι → ℝ) (U : Mat)
    (hU : Commute U (Matrix.diagonal (fun i => (v i : ℂ)))) (c : ℝ) :
    Commute U (weightDiagonal v c) := by
  classical
  change U * weightDiagonal v c = weightDiagonal v c * U
  ext i j
  simp only [weightDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : v i = c <;> by_cases hj : v j = c
  · simp [hi, hj]
  · have hz := entry_zero_of_commute_diagonal v U hU i j (by grind)
    simp [hi, hj, hz]
  · have hz := entry_zero_of_commute_diagonal v U hU i j (by grind)
    simp [hi, hj, hz]
  · simp [hi, hj]

/-- Every matrix commuting with A preserves all canonical weight blocks. -/
theorem commute_eigenProjection {A : Mat} (hA : A.IsHermitian)
    (U : Mat) (hU : Commute U A) (c : ℝ) : Commute U (eigenProjection hA c) := by
  have hd : Commute (eigenFrame hA U) (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) := by
    rw [← eigenFrame_matrix hA]
    exact hU.map (eigenFrame hA)
  have hp := (commute_weightDiagonal hA.eigenvalues _ hd c).map (eigenFrame hA).symm
  change U * eigenProjection hA c = eigenProjection hA c * U
  simpa only [StarAlgEquiv.symm_apply_apply, eigenProjection] using hp.eq

/-- The original Hermitian matrix is the real-weighted sum of its internally
constructed spectral projections, indexed by distinct eigenvalues. -/
theorem eigenProjection_decomposition {A : Mat} (hA : A.IsHermitian) :
    A = ∑ c ∈ Finset.univ.image hA.eigenvalues, (c : ℂ) • eigenProjection hA c := by
  classical
  apply (eigenFrame hA).injective
  change eigenFrame hA A = eigenFrame hA (∑ c ∈ Finset.univ.image hA.eigenvalues,
    (c : ℂ) • eigenProjection hA c)
  rw [eigenFrame_matrix, map_sum]
  simp only [map_smul, eigenProjection, StarAlgEquiv.apply_symm_apply]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, weightDiagonal, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst j
    simp [Finset.mem_image, eq_comm]
  · simp [hij]

theorem trace_mul_eq_zero_of_eigenProjection_traces {A : Mat} (hA : A.IsHermitian) (X : Mat)
    (htrace : ∀ c ∈ Finset.univ.image hA.eigenvalues,
      Matrix.trace (eigenProjection hA c * X) = 0) : Matrix.trace (A * X) = 0 := by
  classical
  rw [eigenProjection_decomposition hA, Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro c hc
  rw [smul_mul_assoc, Matrix.trace_smul, htrace c hc, smul_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- Multiplying a skew-Hermitian matrix by i yields a Hermitian one. -/
theorem imaginary_smul_isHermitian (Z : Mat) (hZ : Zᴴ = -Z) :
    (Complex.I • Z).IsHermitian := by
  change (Complex.I • Z)ᴴ = Complex.I • Z
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, hZ, neg_smul_neg]

/-- Vanishing traces on the internally selected weight blocks annihilate the
literal real Hilbert--Schmidt pairing with a skew-Hermitian matrix. -/
theorem hsForm_zero_of_weight_traces (Z X : Mat) (hZ : Zᴴ = -Z)
    (htrace : ∀ c ∈ Finset.univ.image (imaginary_smul_isHermitian Z hZ).eigenvalues,
      Matrix.trace (eigenProjection (imaginary_smul_isHermitian Z hZ) c * X) = 0) :
    SkewHermitianLieDecomposition.hsForm Z X = 0 := by
  have he := trace_mul_eq_zero_of_eigenProjection_traces (imaginary_smul_isHermitian Z hZ) X htrace
  rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul] at he
  have hz : Matrix.trace (Z * X) = 0 := (mul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  simp only [SkewHermitianLieDecomposition.hsForm_apply, hZ, neg_mul, Matrix.trace_neg, hz,
    neg_zero, Complex.zero_re]

end
end AdditiveDichotomyRebuild.ClosedMatrixDerivedTrace
