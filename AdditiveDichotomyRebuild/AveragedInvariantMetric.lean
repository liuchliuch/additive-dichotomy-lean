import AdditiveDichotomyRebuild.FiniteMomentCommutant
import AdditiveDichotomyRebuild.GateSemantics

/-!
# A positive invariant metric for an actual finite matrix group

This is the metric-averaging reconstruction step in
`tensor:conservation-number`, not its two-row decomposition or Galois bound.
The representation may be nonunitary, as after a field embedding. Neither
positivity nor an invariant form is an input assumption. An unnormalized
finite sum is used; division by the positive group cardinality is immaterial.
-/

namespace AdditiveDichotomyRebuild.AveragedInvariantMetric

open scoped BigOperators
open FiniteMomentCommutant (matrixValue matrixValue_one matrixValue_mul)

noncomputable section

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The genuine coordinate action, not an action in a presumed unitary basis. -/
def action (ρ : G →* (Matrix ι ι ℂ)ˣ) (g : G) (x : ι → ℂ) : ι → ℂ :=
  (matrixValue ρ g).mulVec x

@[simp] theorem action_one (ρ : G →* (Matrix ι ι ℂ)ˣ) (x : ι → ℂ) :
    action ρ 1 x = x := by simp [action]

theorem action_mul (ρ : G →* (Matrix ι ι ℂ)ˣ) (g h : G) (x : ι → ℂ) :
    action ρ (g * h) x = action ρ g (action ρ h x) := by
  simp only [action, matrixValue_mul, Matrix.mulVec_mulVec]

/-- The standard Hermitian coordinate pairing, conjugate-linear in the first slot. -/
def coordinatePairing (x y : ι → ℂ) : ℂ := ∑ i, star (x i) * y i

def coordinateNormSq (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

theorem coordinatePairing_self (x : ι → ℂ) :
    coordinatePairing x x = (coordinateNormSq x : ℂ) := by
  unfold coordinatePairing coordinateNormSq
  push_cast
  exact Finset.sum_congr rfl (fun i _ => Complex.conj_mul' (x i))

theorem coordinateNormSq_nonneg (x : ι → ℂ) : 0 ≤ coordinateNormSq x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem coordinateNormSq_pos {x : ι → ℂ} (hx : x ≠ 0) :
    0 < coordinateNormSq x := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (funext h)
  have hterm : 0 < ‖x i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
  have hle : ‖x i‖ ^ 2 ≤ coordinateNormSq x :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)
  exact hterm.trans_le hle

/-- This explicit finite sum constructs the new metric from the given action. -/
def averagedPairing (ρ : G →* (Matrix ι ι ℂ)ˣ) (x y : ι → ℂ) : ℂ :=
  ∑ g, coordinatePairing (action ρ g x) (action ρ g y)

def averagedNormSq (ρ : G →* (Matrix ι ι ℂ)ˣ) (x : ι → ℂ) : ℝ :=
  ∑ g, coordinateNormSq (action ρ g x)

theorem averagedPairing_self (ρ : G →* (Matrix ι ι ℂ)ˣ) (x : ι → ℂ) :
    averagedPairing ρ x x = (averagedNormSq ρ x : ℂ) := by
  simp [averagedPairing, averagedNormSq, coordinatePairing_self]

theorem averagedNormSq_nonneg (ρ : G →* (Matrix ι ι ℂ)ˣ) (x : ι → ℂ) :
    0 ≤ averagedNormSq ρ x :=
  Finset.sum_nonneg (fun _ _ => coordinateNormSq_nonneg _)

/-- The identity summand supplies a uniform positive lower bound. -/
theorem coordinateNormSq_le_averagedNormSq
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (x : ι → ℂ) :
    coordinateNormSq x ≤ averagedNormSq ρ x := by
  have h := Finset.single_le_sum
    (fun g (_ : g ∈ (Finset.univ : Finset G)) => coordinateNormSq_nonneg (action ρ g x))
    (Finset.mem_univ (1 : G))
  simpa [averagedNormSq] using h

theorem averagedNormSq_pos (ρ : G →* (Matrix ι ι ℂ)ˣ)
    {x : ι → ℂ} (hx : x ≠ 0) : 0 < averagedNormSq ρ x :=
  (coordinateNormSq_pos hx).trans_le (coordinateNormSq_le_averagedNormSq ρ x)

@[simp] theorem averagedNormSq_eq_zero_iff (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (x : ι → ℂ) : averagedNormSq ρ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have := averagedNormSq_pos ρ hx
    linarith
  · rintro rfl
    simp [averagedNormSq, coordinateNormSq, action]

theorem averagedPairing_conj_symm (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (x y : ι → ℂ) : star (averagedPairing ρ x y) = averagedPairing ρ y x := by
  simp only [averagedPairing, coordinatePairing, star_sum, star_mul, star_star]

theorem averagedPairing_add_right (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (x y z : ι → ℂ) :
    averagedPairing ρ x (y + z) = averagedPairing ρ x y + averagedPairing ρ x z := by
  simp [averagedPairing, coordinatePairing, action, Matrix.mulVec_add,
    mul_add, Finset.sum_add_distrib]

theorem averagedPairing_smul_right (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (c : ℂ) (x y : ι → ℂ) :
    averagedPairing ρ x (c • y) = c * averagedPairing ρ x y := by
  simp [averagedPairing, coordinatePairing, action, Matrix.mulVec_smul,
    Finset.mul_sum, mul_left_comm, mul_assoc]

/-- Right multiplication permutes the finite group; no unitarity premise. -/
theorem averagedPairing_invariant (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (h : G) (x y : ι → ℂ) :
    averagedPairing ρ (action ρ h x) (action ρ h y) = averagedPairing ρ x y := by
  unfold averagedPairing
  simp_rw [← action_mul]
  exact Equiv.sum_comp (Equiv.mulRight h)
    (fun g => coordinatePairing (action ρ g x) (action ρ g y))

theorem averagedNormSq_invariant (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (h : G) (x : ι → ℂ) :
    averagedNormSq ρ (action ρ h x) = averagedNormSq ρ x := by
  unfold averagedNormSq
  simp_rw [← action_mul]
  exact Equiv.sum_comp (Equiv.mulRight h) (fun g => coordinateNormSq (action ρ g x))

/-- Adjoint transport, proved by expanding the finite coordinate sums. -/
theorem coordinatePairing_adjoint (A : Matrix ι ι ℂ) (x y : ι → ℂ) :
    coordinatePairing x (A.conjTranspose.mulVec y) =
      coordinatePairing (A.mulVec x) y := by
  simp only [coordinatePairing, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, Finset.mul_sum, star_sum, star_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem coordinatePairing_sum_right {κ : Type*} [Fintype κ]
    (x : ι → ℂ) (y : κ → ι → ℂ) :
    coordinatePairing x (∑ k, y k) = ∑ k, coordinatePairing x (y k) := by
  simp only [coordinatePairing, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem sum_matrix_mulVec {κ : Type*} [Fintype κ]
    (A : κ → Matrix ι ι ℂ) (y : ι → ℂ) :
    (∑ k, A k).mulVec y = ∑ k, (A k).mulVec y := by
  exact Matrix.sum_mulVec Finset.univ A y

/-- The matrix Gram sum underlying the same finite averaging construction. -/
def gramMatrix (ρ : G →* (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ :=
  ∑ g, (matrixValue ρ g).conjTranspose * matrixValue ρ g

/-- The explicit Gram matrix represents the already constructed pairing. -/
theorem coordinatePairing_gramMatrix (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (x y : ι → ℂ) :
    coordinatePairing x ((gramMatrix ρ).mulVec y) = averagedPairing ρ x y := by
  rw [gramMatrix, sum_matrix_mulVec, coordinatePairing_sum_right]
  unfold averagedPairing
  apply Finset.sum_congr rfl
  intro g hg
  rw [← Matrix.mulVec_mulVec, coordinatePairing_adjoint]
  rfl

theorem gramMatrix_quadratic_pos (ρ : G →* (Matrix ι ι ℂ)ˣ)
    {x : ι → ℂ} (hx : x ≠ 0) :
    0 < (coordinatePairing x ((gramMatrix ρ).mulVec x)).re := by
  rw [coordinatePairing_gramMatrix, averagedPairing_self]
  simpa using averagedNormSq_pos ρ hx

theorem gramMatrix_hermitian (ρ : G →* (Matrix ι ι ℂ)ˣ) :
    (gramMatrix ρ).conjTranspose = gramMatrix ρ := by
  simp [gramMatrix, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]

theorem gramMatrix_covariant (ρ : G →* (Matrix ι ι ℂ)ˣ) (h : G) :
    (matrixValue ρ h).conjTranspose * gramMatrix ρ * matrixValue ρ h =
      gramMatrix ρ := by
  unfold gramMatrix
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc
    ∑ g, (matrixValue ρ h).conjTranspose *
        ((matrixValue ρ g).conjTranspose * matrixValue ρ g) * matrixValue ρ h =
        ∑ g, (matrixValue ρ (g * h)).conjTranspose * matrixValue ρ (g * h) := by
      apply Finset.sum_congr rfl
      intro g hg
      simp only [matrixValue_mul, Matrix.conjTranspose_mul, mul_assoc]
    _ = _ := Equiv.sum_comp (Equiv.mulRight h)
      (fun g => (matrixValue ρ g).conjTranspose * matrixValue ρ g)

/-- Standard-unitary elements commute with the averaged metric matrix.
For number conservation these include the actual rational wire permutations. -/
theorem gramMatrix_commutes_of_unitary (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (h : G) (hh : GateSemantics.IsUnitary (matrixValue ρ h)) :
    gramMatrix ρ * matrixValue ρ h = matrixValue ρ h * gramMatrix ρ := by
  calc
    gramMatrix ρ * matrixValue ρ h =
        matrixValue ρ h * ((matrixValue ρ h).conjTranspose *
          gramMatrix ρ * matrixValue ρ h) := by
      rw [← mul_assoc, ← mul_assoc, hh.2]
      simp
    _ = _ := by rw [gramMatrix_covariant]

end

end AdditiveDichotomyRebuild.AveragedInvariantMetric
