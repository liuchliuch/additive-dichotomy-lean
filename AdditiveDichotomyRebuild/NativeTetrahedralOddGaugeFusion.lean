import AdditiveDichotomyRebuild.NativeTetrahedralOddGaugeCubic
import AdditiveDichotomyRebuild.NativeTetrahedralSingletBending

/-! The physical spinor subrepresentation in three gauge factors is
obtained by inserting a singlet on the last two factors. The first
factor is rephased to the gauge used at the tripled odd width. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics Matrix PauliSamplingCoordinates
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped Matrix Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Literal inclusion of the ambient gauge bit in the three local
gauge bits. The last pair is a singlet. -/
def tetrahedralSpinorInsert : Matrix ((Bit × Bit) × Bit) Bit ℂ :=
  singletInsert * pauliY

private theorem tetrahedralSpinorInsert_intertwines_scalar (U V : UnaryMatrix)
    (h : U.det • (U*pauliY) = pauliY*V) :
    (U ⊗ₖ U ⊗ₖ U) * tetrahedralSpinorInsert = tetrahedralSpinorInsert * V := by
  rw [tetrahedralSpinorInsert,←Matrix.mul_assoc,singletInsert_covariance,Matrix.smul_mul,
    Matrix.mul_assoc,←Matrix.mul_smul,h,←Matrix.mul_assoc]

theorem tetrahedralSpinorInsert_X :
    (pauliX ⊗ₖ pauliX ⊗ₖ pauliX) * tetrahedralSpinorInsert =
      tetrahedralSpinorInsert * pauliX := by
  apply tetrahedralSpinorInsert_intertwines_scalar
  ext x y
  fin_cases x <;> fin_cases y <;>
    norm_num [pauliX,pauliY,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]

theorem tetrahedralSpinorInsert_Z :
    (pauliZ ⊗ₖ pauliZ ⊗ₖ pauliZ) * tetrahedralSpinorInsert =
      tetrahedralSpinorInsert * pauliZ := by
  apply tetrahedralSpinorInsert_intertwines_scalar
  ext x y
  fin_cases x <;> fin_cases y <;>
    norm_num [pauliZ,pauliY,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]

theorem tetrahedralSpinorInsert_cubic {k : ℕ} (hk : Odd k) :
    (oddGaugeCubic k ⊗ₖ oddGaugeCubic k ⊗ₖ oddGaugeCubic k) * tetrahedralSpinorInsert =
      tetrahedralSpinorInsert * oddGaugeCubic (3*k) := by
  apply tetrahedralSpinorInsert_intertwines_scalar
  rw [oddGaugeCubic_det,one_smul,oddGaugeCubic_triple hk,
    ←Matrix.mul_assoc,←Matrix.mul_assoc,show pauliY*pauliY=1 from unaryPauli_square 2,one_mul]

theorem tetrahedralSpinorInsert_entry (a b c x : Bit) :
    tetrahedralSpinorInsert ((a,b),c) x = pauliY a x * singlet b c := by
  rw [tetrahedralSpinorInsert,Matrix.mul_apply]
  simp only [singletInsert,ite_mul,zero_mul]
  rw [Finset.sum_eq_single a]
  · simp [mul_comm]
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

/-- The literal first gauge column survives in the even parity
coordinate, so the spinor map is nonzero on that component. -/
theorem tetrahedralSpinorInsert_zero_column_nonzero :
    tetrahedralSpinorInsert ((1,0),1) 0 ≠ 0 := by
  rw [tetrahedralSpinorInsert_entry]
  simpa [pauliY,singlet] using Complex.I_ne_zero

end
end AdditiveDichotomyRebuild.NativeTetrahedral
