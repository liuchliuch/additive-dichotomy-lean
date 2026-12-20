import AdditiveDichotomyRebuild.NativeLocalMatrixLogCoordinates
import AdditiveDichotomyRebuild.NativeDeterminantNormalization
import AdditiveDichotomyRebuild.CollectiveAlgebraicFrame
import AdditiveDichotomyRebuild.ClosedMatrixCommutatorDeterminant

/-! Projective finite-dimensional unitary exponentials. The finite spectrum
allows the principal complex logarithm in continuous functional calculus.
Removing its scalar trace changes the exponential by a unit-modulus
phase. Determinant one implies that this phase of an algebraic matrix is
algebraic, so it is admissible as a fixed target of the native compiler. -/
namespace AdditiveDichotomyRebuild.ProjectiveTracelessExponential

open GateSemantics NativeLocalMatrixLog NativeDeterminantNormalization
open CollectiveConservation ClosedMatrixCommutatorClosure ClosedMatrixFlowLie
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

theorem matrixSpectrum_finite (U : Mat) : (spectrum ℂ U).Finite := by
  apply (Polynomial.finite_setOfPred_isRoot U.charpoly_monic.ne_zero).subset
  exact fun _ hz => Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz

theorem exp_matrixLog_of_unitary (U : Mat) (hU : IsUnitary U) :
    NormedSpace.exp (matrixLog U) = U := by
  have hu : U ∈ unitary Mat := matrix_unitary U hU.1 hU.2
  let _ := isStarNormal_of_mem_unitary hu
  have hc := (matrixSpectrum_finite U).continuousOn Complex.log
  rw [matrixLog, principalLog, ← CFC.complex_exp_eq_normedSpace_exp,
    ← cfc_comp Complex.exp Complex.log U (hg := Complex.continuous_exp.continuousOn) (hf := hc)]
  calc
    cfc (Complex.exp ∘ Complex.log) U = cfc (id : ℂ → ℂ) U := by
      apply cfc_congr
      intro z hz
      have hn : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary hu hz
      have hne : z ≠ 0 := by
        intro h
        simp [h] at hn
      exact Complex.exp_log hne
    _ = U := cfc_id ℂ U

private theorem exp_scalar_matrix (c : ℂ) :
    NormedSpace.exp (c • (1 : Mat)) = Complex.exp c • (1 : Mat) := by
  let : NormedAlgebra ℚ Mat := .restrictScalars ℚ ℂ _
  have h := NormedSpace.map_exp (algebraMap ℂ Mat) (continuous_algebraMap ℂ Mat) c
  simpa only [Algebra.algebraMap_eq_smul_one, ← Complex.exp_eq_exp_ℂ] using h.symm

/-- Every finite-dimensional unitary matrix has a traceless skew logarithm
after a single unit-modulus phase correction. The construction uses the
finite spectrum and hence includes matrices with the eigenvalue `-1`. -/
theorem exists_projective_traceless_exponential (U : Mat) (hU : IsUnitary U) :
    ∃ (z : ℂ) (X : Mat), ‖z‖ = 1 ∧ Xᴴ = -X ∧ Matrix.trace X = 0 ∧
      NormedSpace.exp X = z • U := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · let : IsEmpty ι := hι
    exact ⟨1,0,norm_one,Subsingleton.elim _ _,Matrix.trace_zero _ _,Subsingleton.elim _ _⟩
  · let : Nonempty ι := hι
    let : NormedAlgebra ℚ Mat := .restrictScalars ℚ ℂ _
    let L := matrixLog U
    let mean := -(Matrix.trace L / (Fintype.card ι : ℂ))
    let X := mean • (1 : Mat) + L
    have hL : Lᴴ = -L := star_principalLog U (matrix_unitary U hU.1 hU.2)
    have htraceStar : star (Matrix.trace L) = -Matrix.trace L := by
      rw [← Matrix.trace_conjTranspose, hL, Matrix.trace_neg]
    have hstar : star mean = -mean := by
      simp only [mean, star_neg, star_div₀, htraceStar, star_natCast, neg_div]
    have hre : mean.re = 0 := by
      have h := congrArg Complex.re hstar
      simp only [Complex.star_def,Complex.conj_re,Complex.neg_re] at h
      linarith
    have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    refine ⟨Complex.exp mean,X,?_,?_,?_,?_⟩
    · rw [Complex.norm_exp,hre,Real.exp_zero]
    · simp only [X,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
        hstar,hL,neg_smul,neg_add_rev,add_comm]
    · simp only [X,mean,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,
        neg_mul,div_mul_cancel₀ _ hd,neg_add_cancel]
    · have hcomm : Commute (mean • (1 : Mat)) L := by
        change (mean • (1 : Mat)) * L = L * (mean • (1 : Mat))
        simpa only [Algebra.algebraMap_eq_smul_one] using Algebra.commutes mean L
      change NormedSpace.exp (mean • (1 : Mat) + L) = Complex.exp mean • U
      rw [NormedSpace.exp_add_of_commute hcomm,exp_scalar_matrix,
        show NormedSpace.exp L = U from exp_matrixLog_of_unitary U hU,
        smul_mul_assoc,one_mul]

theorem phase_algebraic_of_det_one [Nonempty ι] (U : Mat) (hAlg : AlgebraicMatrix U)
    {z : ℂ} (hdet : Matrix.det (z • U) = 1) : IsAlgebraic ℚ z := by
  have hprod : z^Fintype.card ι * U.det = 1 := by simpa only [Matrix.det_smul] using hdet
  have hne : U.det ≠ 0 := by
    intro h
    simp [h] at hprod
  have hp : z^Fintype.card ι = U.det⁻¹ := by
    calc
      _ = (z^Fintype.card ι * U.det)*U.det⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hne,mul_one]
      _ = _ := by rw [hprod,one_mul]
  apply IsAlgebraic.of_pow (n := Fintype.card ι) Fintype.card_pos
  rw [hp]
  exact (matrix_det_algebraic U hAlg).inv

theorem algebraic_projective_matrix_of_det_one [Nonempty ι] (U : Mat) (hAlg : AlgebraicMatrix U)
    {z : ℂ} (hdet : Matrix.det (z • U) = 1) : AlgebraicMatrix (z • U) := by
  have hz := phase_algebraic_of_det_one U hAlg hdet
  intro i j
  exact hz.mul (hAlg i j)

/-- If the actual commutator flow contains all traceless skew directions
at this width, every algebraic unitary has an algebraic representative
in the actual commutator closure. -/
theorem exists_algebraic_phase_mem_commutatorClosure [Nonempty ι] (H : Submonoid Mat)
    (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hFlow : ∀ X : Mat, Xᴴ = -X → Matrix.trace X = 0 →
      X ∈ matrixFlowLieSubalgebra (commutatorClosure H) (commutatorClosure_closed H))
    (U : Mat) (hU : IsUnitary U) (hAlg : AlgebraicMatrix U) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ IsAlgebraic ℚ z ∧ AlgebraicMatrix (z • U) ∧
      z • U ∈ commutatorClosure H := by
  obtain ⟨z,X,hz,hXskew,hXtrace,hXexp⟩ := exists_projective_traceless_exponential U hU
  obtain ⟨_,hExpMem⟩ :=
    (mem_matrixFlowLieSubalgebra (commutatorClosure H) (commutatorClosure_closed H) X).mp
      (hFlow X hXskew hXtrace)
  have hmem : z • U ∈ commutatorClosure H := by
    simpa only [one_smul,hXexp] using hExpMem 1
  have hdet := commutatorClosure_det_one H hunitary hmem
  exact ⟨z,hz,phase_algebraic_of_det_one U hAlg hdet,
    algebraic_projective_matrix_of_det_one U hAlg hdet,hmem⟩

end
end AdditiveDichotomyRebuild.ProjectiveTracelessExponential
