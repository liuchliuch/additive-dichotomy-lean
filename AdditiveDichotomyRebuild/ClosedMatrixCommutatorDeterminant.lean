import AdditiveDichotomyRebuild.ClosedMatrixCommutatorClosure

/-! Determinant one on the actual closed commutator subgroup. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixCommutatorClosure
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

theorem commutatorClosure_det_one (H : Submonoid Mat)
    (hunitary : (H : Set Mat) ⊆ unitary Mat) {U : Mat}
    (hU : U ∈ commutatorClosure H) : U.det = 1 := by
  let K : Submonoid Mat :=
    { carrier := {A | A.det = 1}
      one_mem' := Matrix.det_one
      mul_mem' := by
        intro A B ha hb
        change (A*B).det = 1
        change A.det = 1 at ha
        change B.det = 1 at hb
        rw [Matrix.det_mul, ha, hb, mul_one] }
  have hc : IsClosed (K : Set Mat) :=
    isClosed_eq (continuous_id.matrix_det) continuous_const
  have hgen : commutatorGenerators H ⊆ K := by
    rintro _ ⟨A,ha,B,hb,rfl⟩
    have ad := congrArg Matrix.det (Unitary.mem_iff.mp (hunitary (identityMatrices_le H ha))).2
    have bd := congrArg Matrix.det (Unitary.mem_iff.mp (hunitary (identityMatrices_le H hb))).2
    simp only [Matrix.det_mul, Matrix.det_one] at ad bd
    change A.det * Aᴴ.det = 1 at ad
    change B.det * Bᴴ.det = 1 at bd
    change (A*B*Aᴴ*Bᴴ).det = 1
    simp only [Matrix.det_mul]
    calc
      _ = (A.det*(Aᴴ).det)*(B.det*(Bᴴ).det) := by ring
      _ = _ := by rw [ad,bd,mul_one]
  have hK : commutatorClosure H ≤ K :=
    closure_minimal (Submonoid.closure_le.mpr hgen) hc
  exact hK hU

end
end AdditiveDichotomyRebuild.ClosedMatrixCommutatorClosure
