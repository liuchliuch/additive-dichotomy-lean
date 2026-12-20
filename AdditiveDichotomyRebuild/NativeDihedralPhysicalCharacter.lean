import AdditiveDichotomyRebuild.NativeDihedralGaugeCompleteness

/-! The three projective order cases of the actual determinant-one
dihedral gauge character in even physical width. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics FiniteCharacterAsymptotics FiniteCharacterMultiplicity
noncomputable section

private theorem unary_square_trace_det (A : UnaryMatrix) :
    A ^ 2 = Matrix.trace A • A - A.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;>
    ring

private theorem coefficient_eq_zero_of_scalar {A : UnaryMatrix} (hn : ¬ ∃ z : ℂ, A = z • 1)
    {c z : ℂ} (h : c • A = z • 1) : c = 0 := by
  by_contra hc
  exact hn ⟨c⁻¹ * z, by
    calc
      A = c⁻¹ • (c • A) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = (c⁻¹ * z) • 1 := by rw [h, smul_smul]⟩

private theorem trace_eq_zero_of_projective_square {A : UnaryMatrix} (hd : A.det = 1)
    (hn : ¬ ∃ z : ℂ, A = z • 1) {z : ℂ} (h : A ^ 2 = z • 1) :
    Matrix.trace A = 0 := by
  apply coefficient_eq_zero_of_scalar hn (z := z + 1)
  rw [add_smul, one_smul]
  have hsq := unary_square_trace_det A
  rw [hd, one_smul, h] at hsq
  exact (eq_sub_iff_add_eq.mp hsq).symm

private theorem trace_sq_eq_one_of_projective_cube {A : UnaryMatrix} (hd : A.det = 1)
    (hn : ¬ ∃ z : ℂ, A = z • 1) {z : ℂ} (h : A ^ 3 = z • 1) :
    Matrix.trace A ^ 2 = 1 := by
  let t := Matrix.trace A
  have hsq : A ^ 2 = t • A - 1 := by rw [unary_square_trace_det, hd, one_smul]
  have hcb : A ^ 3 = (t ^ 2 - 1) • A - t • 1 := by
    calc
      A ^ 3 = (t • A - 1) * A := by rw [pow_succ, hsq]
      _ = t • (A ^ 2) - A := by rw [sub_mul, one_mul, smul_mul_assoc, pow_two]
      _ = (t ^ 2 - 1) • A - t • 1 := by
        rw [hsq, smul_sub, sub_smul, smul_smul, one_smul, pow_two]
        abel
  rw [h] at hcb
  have hz : (t ^ 2 - 1) • A = (z + t) • 1 := by
    rw [add_smul]
    exact (eq_sub_iff_add_eq.mp hcb).symm
  exact sub_eq_zero.mp (coefficient_eq_zero_of_scalar hn hz)

private theorem matrix_pow' (a : U2) (p : ℕ) : matrix (a ^ p) = matrix a ^ p := by
  induction p with
  | zero => simp
  | succ p hp => rw [pow_succ, matrix_mul, hp, pow_succ]

variable {L : Subgroup U2} [Fintype L]
variable (hdet : ∀ a : L, (matrix a.val).det = 1)
variable {n : ℕ} (a : L)

include hdet

omit [Fintype L] in
/-- On the scalar fibre, the physical character is the full dimension. -/
theorem physical_character_of_scalar (he : Even n) (ha : projectiveMap L a = 1) :
    (physicalRepresentation L n).character a = (2 : ℂ) ^ n := by
  rw [physicalRepresentation_character]
  have hs : a ∈ scalarKernel L := ha
  have ht : Matrix.trace (matrix a.val) = (2 : ℂ) * scalarCoefficient a := by
    rw [scalar_matrix hs]
    simp [Matrix.trace]
  rw [ht, mul_pow, scalar_coefficient_even_pow hdet hs he, mul_one]

omit [Fintype L] in
/-- Every nonidentity projective involution has trace zero in positive width. -/
theorem physical_character_of_projective_two (hn : 0 < n)
    (ha : projectiveMap L a ≠ 1) (h2 : (projectiveMap L a) ^ 2 = 1) :
    (physicalRepresentation L n).character a = 0 := by
  rw [physicalRepresentation_character]
  have hns : ¬ ∃ z : ℂ, matrix a.val = z • 1 := fun h => ha ((mem_scalarKernel_iff L a).mpr h)
  have hk : a ^ 2 ∈ scalarKernel L := by
    change projectiveMap L (a ^ 2) = 1
    rwa [map_pow]
  obtain ⟨z, hz⟩ := (mem_scalarKernel_iff L (a ^ 2)).mp hk
  change matrix (a.val ^ 2) = z • 1 at hz
  rw [matrix_pow'] at hz
  rw [trace_eq_zero_of_projective_square (hdet a) hns hz, zero_pow hn.ne']

omit [Fintype L] in
/-- Every nonidentity projective element of order three has character
one in even width. -/
theorem physical_character_of_projective_three (he : Even n)
    (ha : projectiveMap L a ≠ 1) (h3 : (projectiveMap L a) ^ 3 = 1) :
    (physicalRepresentation L n).character a = 1 := by
  rw [physicalRepresentation_character]
  have hns : ¬ ∃ z : ℂ, matrix a.val = z • 1 := fun h => ha ((mem_scalarKernel_iff L a).mpr h)
  have hk : a ^ 3 ∈ scalarKernel L := by
    change projectiveMap L (a ^ 3) = 1
    rwa [map_pow]
  obtain ⟨z, hz⟩ := (mem_scalarKernel_iff L (a ^ 3)).mp hk
  change matrix (a.val ^ 3) = z • 1 at hz
  rw [matrix_pow'] at hz
  have ht := trace_sq_eq_one_of_projective_cube (hdet a) hns hz
  have hmul : n = 2 * (n / 2) := by obtain ⟨i, hi⟩ := he; omega
  rw [hmul, pow_mul, ht, one_pow]

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
