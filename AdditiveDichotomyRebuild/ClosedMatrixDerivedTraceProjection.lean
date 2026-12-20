import AdditiveDichotomyRebuild.ClosedMatrixFlowLieCoordinates

/-! Determinant characters of actual spectral projection blocks.  The block
map is represented in the original full matrix coordinates by I-P+PU. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixDerivedTrace

noncomputable section
open scoped Matrix Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- Act by U on the P block and by the identity on its complement. -/
def blockLift (P U : Mat) : Mat := 1 - P + P * U

@[simp] theorem blockLift_one (P : Mat) : blockLift P 1 = 1 := by
  simp [blockLift]

theorem blockLift_mul (P U V : Mat) (hP : P * P = P) (hU : Commute U P) :
    blockLift P (U * V) = blockLift P U * blockLift P V := by
  have hPUP : P * U * P = P * U := by
    rw [mul_assoc, hU.eq, ← mul_assoc, hP]
  symm
  calc
    blockLift P U * blockLift P V =
      (1 - P + P * (U * V)) + (P * P - P) + (P - P * P) * V +
        (P * U - P * U * P) + (P * U * P - P * U) * V := by
          unfold blockLift
          noncomm_ring
    _ = blockLift P (U * V) := by rw [hP, hPUP]; simp [blockLift]

omit [DecidableEq ι] in
theorem commute_star_of_selfAdjoint (P U : Mat) (hP : Pᴴ = P) (hU : Commute U P) :
    Commute Uᴴ P := by
  change Uᴴ * P = P * Uᴴ
  have he := congrArg Matrix.conjTranspose hU.eq
  simpa only [Matrix.conjTranspose_mul, hP] using he.symm

theorem blockLift_commutator_det (P U V : Mat) (hP : P * P = P) (hPs : Pᴴ = P)
    (hU : U ∈ unitary Mat) (hV : V ∈ unitary Mat)
    (hcU : Commute U P) (hcV : Commute V P) :
    Matrix.det (blockLift P (U * V * Uᴴ * Vᴴ)) = 1 := by
  have hcUs := commute_star_of_selfAdjoint P U hPs hcU
  have hcUV := hcU.mul_left hcV
  have hcUVU := hcUV.mul_left hcUs
  rw [blockLift_mul P _ _ hP hcUVU, blockLift_mul P _ _ hP hcUV,
    blockLift_mul P _ _ hP hcU, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
  have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have hVV : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV
  have hUd : Matrix.det (blockLift P U) * Matrix.det (blockLift P Uᴴ) = 1 := by
    rw [← Matrix.det_mul, ← blockLift_mul P U Uᴴ hP hcU,
      hUU, blockLift_one, Matrix.det_one]
  have hVd : Matrix.det (blockLift P V) * Matrix.det (blockLift P Vᴴ) = 1 := by
    rw [← Matrix.det_mul, ← blockLift_mul P V Vᴴ hP hcV,
      hVV, blockLift_one, Matrix.det_one]
  calc
    _ = (Matrix.det (blockLift P U) * Matrix.det (blockLift P Uᴴ)) *
      (Matrix.det (blockLift P V) * Matrix.det (blockLift P Vᴴ)) := by ring
    _ = 1 := by rw [hUd, hVd, mul_one]

/-- A genuine closed matrix submonoid cut out by a block determinant character. -/
def blockDetKernel (P : Mat) (hP : P * P = P) : Submonoid Mat where
  carrier := {U | Commute U P ∧ Matrix.det (blockLift P U) = 1}
  one_mem' := ⟨Commute.one_left P, by simp⟩
  mul_mem' hU hV := ⟨hU.1.mul_left hV.1, by
    rw [blockLift_mul P _ _ hP hU.1, Matrix.det_mul, hU.2, hV.2, mul_one]⟩

theorem blockDetKernel_closed (P : Mat) (hP : P * P = P) :
    IsClosed (blockDetKernel P hP : Set Mat) := by
  change IsClosed ({U : Mat | U * P = P * U} ∩
    {U : Mat | Matrix.det (1 - P + P * U) = 1})
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- The derivative of the actual block-compressed exponential at time zero. -/
theorem hasDerivAt_blockLift_exp (P X : Mat) :
    HasDerivAt (fun t : ℝ => blockLift P (NormedSpace.exp (t • X))) (P * X) 0 := by
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  exact (hd.const_mul P).const_add (1 - P)

end
end AdditiveDichotomyRebuild.ClosedMatrixDerivedTrace
