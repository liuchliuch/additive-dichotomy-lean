import AdditiveDichotomyRebuild.NativeAlgebraicCliffordEntriesDescent
import AdditiveDichotomyRebuild.NativeDeterminantNormalization
import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyNormalizer

/-! Actual Clifford matrices with algebraic determinant have algebraic
entries.  The finite Pauli images give algebraic intertwining equations;
descent and the proved Pauli commutant show that the matrix is a scalar
multiple of an algebraic matrix.  Its determinant then forces that scalar
to be algebraic, including on the empty register. -/
namespace AdditiveDichotomyRebuild.NativeAlgebraicCliffordEntries
open GateSemantics CollectiveConservation PauliNormalForm
open NativeAlgebraicCliffordEntriesDescent NativeDeterminantNormalization
open LocalAdjointProductRigidity GlobalCommonDiagonal
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- The original generated Pauli subgroup has algebraic matrix entries.
This uses its proved exact fourth-root normal form. -/
theorem pauli_entries_algebraic {n : ℕ} {u : (QubitMatrix n)ˣ}
    (hu : u ∈ pauliSubgroup n) : AlgebraicMatrix (u : QubitMatrix n) := by
  classical
  obtain ⟨c, a, b, hc, he⟩ := (mem_pauliSubgroup_iff u).mp hu
  have hca : IsAlgebraic ℚ c := IsAlgebraic.of_pow (n := 4) (by decide)
    (by rw [hc]; exact isAlgebraic_one)
  rw [he]
  intro y x
  dsimp only [normalMatrix]
  split_ifs
  · apply hca.mul
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    simpa only [pow_two, character_mul_self] using
      (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))
  · exact isAlgebraic_zero

/-- A Clifford matrix is proportional to an actual nonzero algebraic matrix.
The scalar is constructed from the full physical Pauli commutant. -/
theorem actual_isClifford_algebraic_ray {n : ℕ} (C : QubitMatrix n)
    (hC : IsCliffordUnitary C) :
    ∃ B : QubitMatrix n, B ≠ 0 ∧ AlgebraicMatrix B ∧ ∃ c : ℂ, c ≠ 0 ∧ B = c • C := by
  rcases hC with ⟨hU, hN⟩
  let P : pauliSubgroup n → QubitMatrix n := fun p => p.val
  let Q : pauliSubgroup n → QubitMatrix n := fun p => C * P p * C.conjTranspose
  have hP : ∀ p, AlgebraicMatrix (P p) := fun p => pauli_entries_algebraic p.property
  have hQ : ∀ p, AlgebraicMatrix (Q p) := by
    intro p
    have hp := (Subgroup.mem_normalizer_iff.mp hN p.val).mp p.property
    exact pauli_entries_algebraic hp
  have hCne : C ≠ 0 := (toMatrixUnit C hU).ne_zero
  obtain ⟨B, hBne, hBa, hB⟩ := matrix_intertwiner_descent P Q hP hQ C hCne (by
    intro p
    dsimp only [Q]
    rw [mul_assoc, mul_assoc, hU.1, mul_one])
  have hR (p : pauliSubgroup n) :
      (C.conjTranspose * B) * P p = P p * (C.conjTranspose * B) := by
    calc
      _ = C.conjTranspose * (B * P p) := mul_assoc _ _ _
      _ = C.conjTranspose * (Q p * B) := by rw [hB p]
      _ = (C.conjTranspose * C) * P p * C.conjTranspose * B := by
        dsimp only [Q]
        noncomm_ring
      _ = _ := by rw [hU.1]; simp only [one_mul, mul_assoc]
  obtain ⟨c, hc⟩ := centralizer_of_local_axes_scalar (C.conjTranspose * B)
    (by
      intro i
      simpa only [NativeFiniteTowerCliffordAssemblyNormalizer.siteOperator_pauliX,
        P, xPauliUnit]
        using hR ⟨xPauliUnit i, xPauliUnit_mem i⟩)
    (by
      intro i
      simpa only [siteOperator_pauliZ, P, zPauliUnit]
        using hR ⟨zPauliUnit i, zPauliUnit_mem i⟩)
  have he : B = c • C := by
    calc
      B = C * (C.conjTranspose * B) := by rw [← mul_assoc, hU.2, one_mul]
      _ = c • C := by rw [hc, mul_smul_comm, mul_one]
  refine ⟨B, hBne, hBa, c, ?_, he⟩
  intro hz
  apply hBne
  simp [he, hz]

/-- The determinant premise is enough to fix the otherwise arbitrary
Clifford scalar phase.  No algebraic-phase certificate is required. -/
theorem actual_isClifford_entries_algebraic {n : ℕ} (C : QubitMatrix n)
    (hC : IsCliffordUnitary C) (hdet : IsAlgebraic ℚ C.det) : AlgebraicMatrix C := by
  obtain ⟨B, hBne, hBa, c, hcn, he⟩ := actual_isClifford_algebraic_ray C hC
  have hdetne : C.det ≠ 0 := by
    intro hz
    have hn := unitary_det_norm hC.choose
    simp [hz] at hn
  have hpower : c ^ Fintype.card (Bits n) = B.det / C.det := by
    apply (eq_div_iff hdetne).mpr
    rw [he, Matrix.det_smul]
  have hca : IsAlgebraic ℚ c := IsAlgebraic.of_pow Fintype.card_pos (by
    rw [hpower, div_eq_mul_inv]
    exact (matrix_det_algebraic B hBa).mul hdet.inv)
  have hback : C = c⁻¹ • B := by rw [he, smul_smul, inv_mul_cancel₀ hcn, one_smul]
  rw [hback]
  intro y x
  exact hca.inv.mul (hBa y x)

end
end AdditiveDichotomyRebuild.NativeAlgebraicCliffordEntries
