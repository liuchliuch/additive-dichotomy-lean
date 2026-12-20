import AdditiveDichotomyRebuild.FiniteMoment

/-!
# Covariant bilinear forms and invariant tensor matrices

For invertible matrices A and B and a nonzero scalar c, the tensor
equation `A B Aᵀ = c B` is equivalent to the covariant form equation
`Aᵀ C A = c C` of `FiniteMoment` with `C = B⁻¹`. Passing between the
two conventions inverts the form matrix and preserves the multiplier.
-/

namespace AdditiveDichotomyRebuild.FormConventionBridge

/-- Pure group algebra for the inverse-form bridge, with actual centrality
rather than a hidden assumption on a matrix convention. -/
theorem congruence_inverse {G : Type*} [Group G]
    (a t b c : G) (hc : ∀ g : G, c * g = g * c)
    (h : t * b * a = c * b) :
    a * b⁻¹ * t = c * b⁻¹ := by
  calc
    a * b⁻¹ * t = b⁻¹ * t⁻¹ * (t * b * a) * b⁻¹ * t := by group
    _ = b⁻¹ * t⁻¹ * (c * b) * b⁻¹ * t := by rw [h]
    _ = b⁻¹ * (t⁻¹ * (c * t)) := by group
    _ = b⁻¹ * (t⁻¹ * (t * c)) := by rw [hc t]
    _ = b⁻¹ * c := by group
    _ = c * b⁻¹ := (hc b⁻¹).symm

theorem congruence_inverse_iff {G : Type*} [Group G]
    (a t b c : G) (hc : ∀ g : G, c * g = g * c) :
    t * b * a = c * b ↔ a * b⁻¹ * t = c * b⁻¹ := by
  constructor
  · exact congruence_inverse a t b c hc
  · intro h
    have h' := congruence_inverse t a b⁻¹ c hc h
    simpa only [inv_inv] using h'

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev SquareMatrix := Matrix ι ι ℂ

/-- Transpose of an invertible matrix, with its actual inverse supplied. -/
def transposeUnit (A : (SquareMatrix (ι := ι))ˣ) : (SquareMatrix (ι := ι))ˣ where
  val := (A : SquareMatrix (ι := ι)).transpose
  inv := ((A⁻¹ : (SquareMatrix (ι := ι))ˣ) : SquareMatrix (ι := ι)).transpose
  val_inv := by
    rw [← Matrix.transpose_mul]
    simp
  inv_val := by
    rw [← Matrix.transpose_mul]
    simp

@[simp] theorem transposeUnit_val (A : (SquareMatrix (ι := ι))ˣ) :
    (transposeUnit A : SquareMatrix (ι := ι)) = (A : SquareMatrix (ι := ι)).transpose := rfl

def scalarMatrixUnit (c : ℂˣ) : (SquareMatrix (ι := ι))ˣ where
  val := (c : ℂ) • (1 : SquareMatrix (ι := ι))
  inv := ((c⁻¹ : ℂˣ) : ℂ) • (1 : SquareMatrix (ι := ι))
  val_inv := by simp [smul_mul_assoc, mul_smul_comm, smul_smul]
  inv_val := by simp [smul_mul_assoc, mul_smul_comm, smul_smul]

@[simp] theorem scalarMatrixUnit_val (c : ℂˣ) :
    (scalarMatrixUnit (ι := ι) c : SquareMatrix (ι := ι)) = (c : ℂ) • (1 : SquareMatrix (ι := ι)) := rfl

theorem scalarMatrixUnit_commute (c : ℂˣ) (A : (SquareMatrix (ι := ι))ˣ) :
    scalarMatrixUnit c * A = A * scalarMatrixUnit c := by
  apply Units.ext
  change ((c : ℂ) • (1 : SquareMatrix (ι := ι))) * (A : SquareMatrix (ι := ι)) =
    (A : SquareMatrix (ι := ι)) * ((c : ℂ) • (1 : SquareMatrix (ι := ι)))
  simp [smul_mul_assoc, mul_smul_comm]

/-- The two literal matrix equations correspond by inverse form matrix.
Both the left and right sides use the same scalar `c`. -/
theorem covariant_iff_tensor_inverse
    (A B : (SquareMatrix (ι := ι))ˣ) (c : ℂˣ) :
    (A : SquareMatrix (ι := ι)).transpose * (B : SquareMatrix (ι := ι)) * (A : SquareMatrix (ι := ι)) =
        (c : ℂ) • (B : SquareMatrix (ι := ι)) ↔
    (A : SquareMatrix (ι := ι)) * ((B⁻¹ : (SquareMatrix (ι := ι))ˣ) : SquareMatrix (ι := ι)) *
        (A : SquareMatrix (ι := ι)).transpose =
        (c : ℂ) • ((B⁻¹ : (SquareMatrix (ι := ι))ˣ) : SquareMatrix (ι := ι)) := by
  have h := congruence_inverse_iff A (transposeUnit A) B (scalarMatrixUnit c)
    (fun g => scalarMatrixUnit_commute c g)
  constructor
  · intro hform
    have hu : transposeUnit A * B * A = scalarMatrixUnit c * B := by
      apply Units.ext
      simpa only [Units.val_mul, transposeUnit_val, scalarMatrixUnit_val,
        smul_mul_assoc, one_mul] using hform
    have hv := congrArg (fun u : (SquareMatrix (ι := ι))ˣ => (u : SquareMatrix (ι := ι))) (h.mp hu)
    simpa only [Units.val_mul, transposeUnit_val, scalarMatrixUnit_val,
      smul_mul_assoc, one_mul] using hv
  · intro htensor
    have hu : A * B⁻¹ * transposeUnit A = scalarMatrixUnit c * B⁻¹ := by
      apply Units.ext
      simpa only [Units.val_mul, transposeUnit_val, scalarMatrixUnit_val,
        smul_mul_assoc, one_mul] using htensor
    have hv := congrArg (fun u : (SquareMatrix (ι := ι))ˣ => (u : SquareMatrix (ι := ι))) (h.mpr hu)
    simpa only [Units.val_mul, transposeUnit_val, scalarMatrixUnit_val,
      smul_mul_assoc, one_mul] using hv

/-- Tensor-form convention used for the vectorized invariant in the paper. -/
def PreservesTensorMatrixUpToScalar (B A : SquareMatrix (ι := ι)) (c : ℂ) : Prop :=
  c ≠ 0 ∧ A * B * A.transpose = c • B

/-- Explicit adapter to the existing covariant-form predicate. -/
theorem preservesBilinearFormUpToScalar_iff_tensor_inverse
    (A B : (SquareMatrix (ι := ι))ˣ) (c : ℂˣ) :
    FiniteMoment.PreservesBilinearFormUpToScalar (B : SquareMatrix (ι := ι))
      (A : SquareMatrix (ι := ι)) (c : ℂ) ↔
    PreservesTensorMatrixUpToScalar
      ((B⁻¹ : (SquareMatrix (ι := ι))ˣ) : SquareMatrix (ι := ι))
      (A : SquareMatrix (ι := ι)) (c : ℂ) := by
  exact and_congr Iff.rfl (covariant_iff_tensor_inverse A B c)


@[simp] theorem transposeUnit_inv (B : (SquareMatrix (ι := ι))ˣ) :
    transposeUnit B⁻¹ = (transposeUnit B)⁻¹ := by
  apply Units.ext
  rfl

@[simp] theorem scalarMatrixUnit_inv (s : ℂˣ) :
    (scalarMatrixUnit (ι := ι) s)⁻¹ = scalarMatrixUnit s⁻¹ := by
  apply Units.ext
  rfl

/-- Inverting a transpose-scaling equation inverts that scaling factor.
This is distinct from the congruence multiplier, which the preceding
form-convention bridge preserves. For symmetric/skew types s = ±1. -/
theorem transpose_inverse_scalar
    (B : (SquareMatrix (ι := ι))ˣ) (s : ℂˣ)
    (hB : (B : SquareMatrix (ι := ι)).transpose = (s : ℂ) • (B : SquareMatrix (ι := ι))) :
    ((B⁻¹ : (SquareMatrix (ι := ι))ˣ) : SquareMatrix (ι := ι)).transpose =
      ((s⁻¹ : ℂˣ) : ℂ) • ((B⁻¹ : (SquareMatrix (ι := ι))ˣ) : SquareMatrix (ι := ι)) := by
  have hu : transposeUnit B = scalarMatrixUnit s * B := by
    apply Units.ext
    simpa only [transposeUnit_val, Units.val_mul, scalarMatrixUnit_val,
      smul_mul_assoc, one_mul] using hB
  have hv : transposeUnit B⁻¹ = scalarMatrixUnit s⁻¹ * B⁻¹ := by
    rw [transposeUnit_inv, hu, mul_inv_rev, scalarMatrixUnit_inv]
    exact (scalarMatrixUnit_commute s⁻¹ B⁻¹).symm
  have hm := congrArg (fun u : (SquareMatrix (ι := ι))ˣ => (u : SquareMatrix (ι := ι))) hv
  simpa only [transposeUnit_val, Units.val_mul, scalarMatrixUnit_val,
    smul_mul_assoc, one_mul] using hm

/-- The inverse-form adapter preserves symmetric type. -/
theorem symmetric_inverse (B : (SquareMatrix (ι := ι))ˣ)
    (hB : FiniteMoment.IsSymmetricForm (B : SquareMatrix (ι := ι))) :
    FiniteMoment.IsSymmetricForm
      ((B⁻¹ : (SquareMatrix (ι := ι))ˣ) : SquareMatrix (ι := ι)) := by
  change (B : SquareMatrix (ι := ι)).transpose = (B : SquareMatrix (ι := ι)) at hB
  have hs : (B : SquareMatrix (ι := ι)).transpose = ((1 : ℂˣ) : ℂ) • (B : SquareMatrix (ι := ι)) := by
    simpa using hB
  have h := transpose_inverse_scalar B 1 hs
  change ((B⁻¹ : (SquareMatrix (ι := ι))ˣ) : SquareMatrix (ι := ι)).transpose = _
  simpa using h

/-- The inverse-form adapter also preserves skew-symmetric type. -/
theorem skewSymmetric_inverse (B : (SquareMatrix (ι := ι))ˣ)
    (hB : FiniteMoment.IsSkewSymmetricForm (B : SquareMatrix (ι := ι))) :
    FiniteMoment.IsSkewSymmetricForm
      ((B⁻¹ : (SquareMatrix (ι := ι))ˣ) : SquareMatrix (ι := ι)) := by
  change (B : SquareMatrix (ι := ι)).transpose = -(B : SquareMatrix (ι := ι)) at hB
  have hs : (B : SquareMatrix (ι := ι)).transpose = ((-1 : ℂˣ) : ℂ) • (B : SquareMatrix (ι := ι)) := by
    simpa using hB
  have h := transpose_inverse_scalar B (-1) hs
  change ((B⁻¹ : (SquareMatrix (ι := ι))ˣ) : SquareMatrix (ι := ι)).transpose = _
  simpa using h

end

end AdditiveDichotomyRebuild.FormConventionBridge
