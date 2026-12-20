import AdditiveDichotomyRebuild.UnaryAxisTensorAlgebra

/-!
# Three actual computational-pole projectors around an oblique unary axis

The three orbit angles are 0, π/2, and π. Together with the identity, their
complex span is the full unary matrix space when the axis has both a
nonzero polar component and a nonzero equatorial component.
-/
namespace AdditiveDichotomyRebuild.ObliqueUnaryProjectors

open OneSitePauliAlgebra
open scoped Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def poleProjector : UnaryMatrix := !![1, 0; 0, 0]

def halfTurnProjector (u : Coordinates) : UnaryMatrix :=
  axis u * poleProjector * axis u

def quarterTurnProjector (u : Coordinates) : UnaryMatrix :=
  (1 / 2 : ℂ) • ((1 + Complex.I • axis u) * poleProjector * (1 - Complex.I • axis u))

def projectorFamily (u : Coordinates) : Fin 4 → UnaryMatrix :=
  ![1, poleProjector, quarterTurnProjector u, halfTurnProjector u]

def orbitSpan (u : Coordinates) : Submodule ℂ UnaryMatrix :=
  Submodule.span ℂ (Set.range (projectorFamily u))

theorem one_mem_orbitSpan (u : Coordinates) : (1 : UnaryMatrix) ∈ orbitSpan u :=
  Submodule.subset_span ⟨0, rfl⟩
theorem pole_mem_orbitSpan (u : Coordinates) : poleProjector ∈ orbitSpan u :=
  Submodule.subset_span ⟨1, rfl⟩
theorem quarter_mem_orbitSpan (u : Coordinates) : quarterTurnProjector u ∈ orbitSpan u :=
  Submodule.subset_span ⟨2, rfl⟩
theorem half_mem_orbitSpan (u : Coordinates) : halfTurnProjector u ∈ orbitSpan u :=
  Submodule.subset_span ⟨3, rfl⟩

theorem pole_recovers_z : (2 : ℂ) • poleProjector - 1 = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [poleProjector, pauliZ, Matrix.one_apply]

theorem pauliZ_mem_orbitSpan (u : Coordinates) : pauliZ ∈ orbitSpan u := by
  rw [← pole_recovers_z]
  exact (orbitSpan u).sub_mem ((orbitSpan u).smul_mem 2 (pole_mem_orbitSpan u))
    (one_mem_orbitSpan u)

theorem poles_recover_axis (u : Coordinates) (hu : normSq u = 1) :
    halfTurnProjector u + poleProjector - 1 = (u.z : ℂ) • axis u := by
  have hnorm : u.x * u.x + u.y * u.y + u.z * u.z = 1 := hu
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [halfTurnProjector, poleProjector, axis, matrix, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply, Complex.mul_re, Complex.mul_im] <;> nlinarith

theorem axis_mem_orbitSpan (u : Coordinates) (hu : normSq u = 1) (hz : u.z ≠ 0) :
    axis u ∈ orbitSpan u := by
  have hzC : (u.z : ℂ) ≠ 0 := by exact_mod_cast hz
  have h := (orbitSpan u).sub_mem
    ((orbitSpan u).add_mem (half_mem_orbitSpan u) (pole_mem_orbitSpan u)) (one_mem_orbitSpan u)
  rw [poles_recover_axis u hu] at h
  have hs := (orbitSpan u).smul_mem (u.z : ℂ)⁻¹ h
  simpa only [smul_smul, inv_mul_cancel₀ hzC, one_smul] using hs

def tangentAxis (u : Coordinates) : UnaryMatrix := axis ⟨-u.y, u.x, 0⟩

theorem quarter_recovers_tangent (u : Coordinates) :
    (2 : ℂ) • quarterTurnProjector u - poleProjector - halfTurnProjector u = tangentAxis u := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quarterTurnProjector, halfTurnProjector, tangentAxis, poleProjector,
      axis, matrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem tangent_mem_orbitSpan (u : Coordinates) : tangentAxis u ∈ orbitSpan u := by
  rw [← quarter_recovers_tangent]
  exact (orbitSpan u).sub_mem ((orbitSpan u).sub_mem
    ((orbitSpan u).smul_mem 2 (quarter_mem_orbitSpan u)) (pole_mem_orbitSpan u))
    (half_mem_orbitSpan u)

theorem recover_x (u : Coordinates) :
    (u.x : ℂ) • axis u - ((u.x * u.z : ℝ) : ℂ) • pauliZ -
      (u.y : ℂ) • tangentAxis u = ((u.x ^ 2 + u.y ^ 2 : ℝ) : ℂ) • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [axis, matrix, tangentAxis, pauliX, pauliZ, pow_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem recover_y (u : Coordinates) :
    (u.y : ℂ) • axis u - ((u.y * u.z : ℝ) : ℂ) • pauliZ +
      (u.x : ℂ) • tangentAxis u = ((u.x ^ 2 + u.y ^ 2 : ℝ) : ℂ) • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [axis, matrix, tangentAxis, pauliY, pauliZ, pow_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem xy_mem_orbitSpan (u : Coordinates) (hu : normSq u = 1)
    (hz : u.z ≠ 0) (ht : u.x ^ 2 + u.y ^ 2 ≠ 0) :
    pauliX ∈ orbitSpan u ∧ pauliY ∈ orbitSpan u := by
  have htC : ((u.x ^ 2 + u.y ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht
  have hN := axis_mem_orbitSpan u hu hz
  have hZ := pauliZ_mem_orbitSpan u
  have hT := tangent_mem_orbitSpan u
  have hx := (orbitSpan u).sub_mem ((orbitSpan u).sub_mem
    ((orbitSpan u).smul_mem (u.x : ℂ) hN)
    ((orbitSpan u).smul_mem ((u.x * u.z : ℝ) : ℂ) hZ))
    ((orbitSpan u).smul_mem (u.y : ℂ) hT)
  have hy := (orbitSpan u).add_mem ((orbitSpan u).sub_mem
    ((orbitSpan u).smul_mem (u.y : ℂ) hN)
    ((orbitSpan u).smul_mem ((u.y * u.z : ℝ) : ℂ) hZ))
    ((orbitSpan u).smul_mem (u.x : ℂ) hT)
  rw [recover_x] at hx
  rw [recover_y] at hy
  constructor
  · apply ((orbitSpan u).smul_mem_iff htC).mp
    simpa only [Complex.ofReal_add, Complex.ofReal_pow] using hx
  · apply ((orbitSpan u).smul_mem_iff htC).mp
    simpa only [Complex.ofReal_add, Complex.ofReal_pow] using hy

theorem complex_pauli_expansion (M : UnaryMatrix) :
    M = ((M 0 0 + M 1 1) / 2) • (1 : UnaryMatrix) +
      ((M 0 1 + M 1 0) / 2) • pauliX +
      (Complex.I * (M 0 1 - M 1 0) / 2) • pauliY +
      ((M 0 0 - M 1 1) / 2) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.one_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Full complex tomography follows from the actual oblique orbit.
No spanning hypothesis is supplied. -/
theorem projectorFamily_span_top (u : Coordinates) (hu : normSq u = 1)
    (hz : 0 < |u.z|) (hzt : |u.z| < 1) :
    Submodule.span ℂ (Set.range (projectorFamily u)) = ⊤ := by
  have hn : u.z ≠ 0 := abs_pos.mp hz
  have ht : u.x ^ 2 + u.y ^ 2 ≠ 0 := by
    have hu' : u.x * u.x + u.y * u.y + u.z * u.z = 1 := hu
    have hab : -1 < u.z ∧ u.z < 1 := abs_lt.mp hzt
    nlinarith [sq_nonneg u.x, sq_nonneg u.y]
  obtain ⟨hX, hY⟩ := xy_mem_orbitSpan u hu hn ht
  apply top_unique
  intro M _
  change M ∈ orbitSpan u
  rw [complex_pauli_expansion M]
  exact (orbitSpan u).add_mem ((orbitSpan u).add_mem ((orbitSpan u).add_mem
    ((orbitSpan u).smul_mem _ (one_mem_orbitSpan u)) ((orbitSpan u).smul_mem _ hX))
    ((orbitSpan u).smul_mem _ hY)) ((orbitSpan u).smul_mem _ (pauliZ_mem_orbitSpan u))

def inverseRootTwo : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem inverseRootTwo_square : inverseRootTwo * inverseRootTwo = (1 / 2 : ℂ) := by
  have hr : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [inverseRootTwo, ← mul_inv, ← pow_two, hr]
  norm_num

@[simp] theorem conjugate_inverseRootTwo : star inverseRootTwo = inverseRootTwo := by
  simp [inverseRootTwo]

def quarterTurn (u : Coordinates) : UnaryMatrix :=
  inverseRootTwo • (1 + Complex.I • axis u)

theorem quarterTurn_adjoint (u : Coordinates) :
    (quarterTurn u).conjTranspose = inverseRootTwo • (1 - Complex.I • axis u) := by
  have hN : (axis u).conjTranspose = axis u := matrix_hermitian 0 u
  simp [quarterTurn, hN, sub_eq_add_neg]

theorem axis_quarter_products (u : Coordinates) (hu : normSq u = 1) :
    (1 - Complex.I • axis u) * (1 + Complex.I • axis u) = (2 : ℂ) • (1 : UnaryMatrix) ∧
    (1 + Complex.I • axis u) * (1 - Complex.I • axis u) = (2 : ℂ) • (1 : UnaryMatrix) := by
  have hN : axis u * axis u = 1 := (axis_square_eq_one_iff u).mpr hu
  have hA : (Complex.I • axis u) * (Complex.I • axis u) = -(1 : UnaryMatrix) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, hN]
    simp
  constructor
  · calc
      (1 - Complex.I • axis u) * (1 + Complex.I • axis u) =
          1 - (Complex.I • axis u) * (Complex.I • axis u) := by
            simp only [sub_mul, one_mul, mul_add, mul_one, add_mul, mul_sub]
            abel
      _ = (2 : ℂ) • (1 : UnaryMatrix) := by rw [hA]; module
  · calc
      (1 + Complex.I • axis u) * (1 - Complex.I • axis u) =
          1 - (Complex.I • axis u) * (Complex.I • axis u) := by
            simp only [sub_mul, one_mul, mul_add, mul_one, add_mul, mul_sub]
            abel
      _ = (2 : ℂ) • (1 : UnaryMatrix) := by rw [hA]; module

theorem quarterTurn_unitary (u : Coordinates) (hu : normSq u = 1) :
    GateSemantics.IsUnitary (quarterTurn u) := by
  constructor
  · rw [quarterTurn_adjoint]
    change (inverseRootTwo • (1 - Complex.I • axis u)) *
      (inverseRootTwo • (1 + Complex.I • axis u)) = 1
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, inverseRootTwo_square,
      (axis_quarter_products u hu).1, smul_smul]
    norm_num
  · rw [quarterTurn_adjoint]
    change (inverseRootTwo • (1 + Complex.I • axis u)) *
      (inverseRootTwo • (1 - Complex.I • axis u)) = 1
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, inverseRootTwo_square,
      (axis_quarter_products u hu).2, smul_smul]
    norm_num

theorem quarterTurn_commutes_axis (u : Coordinates) :
    quarterTurn u * axis u = axis u * quarterTurn u := by
  simp [quarterTurn, smul_mul_assoc, mul_smul_comm, add_mul, mul_add]

theorem quarterTurn_projector (u : Coordinates) :
    quarterTurn u * poleProjector * (quarterTurn u).conjTranspose = quarterTurnProjector u := by
  rw [quarterTurn_adjoint]
  change (inverseRootTwo • (1 + Complex.I • axis u)) * poleProjector *
    (inverseRootTwo • (1 - Complex.I • axis u)) = _
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, inverseRootTwo_square]
  rfl

def orbitUnitary (u : Coordinates) : Fin 3 → UnaryMatrix := ![1, quarterTurn u, axis u]
def orbitProjector (u : Coordinates) : Fin 3 → UnaryMatrix :=
  ![poleProjector, quarterTurnProjector u, halfTurnProjector u]

/-- Every displayed projector is an actual computational-pole orbit under
a unitary commuting with the given axis. -/
theorem orbitUnitary_spec (u : Coordinates) (hu : normSq u = 1) (k : Fin 3) :
    GateSemantics.IsUnitary (orbitUnitary u k) ∧
      orbitUnitary u k * axis u = axis u * orbitUnitary u k ∧
      orbitProjector u k = orbitUnitary u k * poleProjector * (orbitUnitary u k).conjTranspose := by
  have hN : (axis u).conjTranspose = axis u := matrix_hermitian 0 u
  have hN2 : axis u * axis u = 1 := (axis_square_eq_one_iff u).mpr hu
  fin_cases k
  · exact ⟨GateSemantics.isUnitary_one, by simp [orbitUnitary], by simp [orbitUnitary, orbitProjector]⟩
  · exact ⟨quarterTurn_unitary u hu, quarterTurn_commutes_axis u, (quarterTurn_projector u).symm⟩
  · exact ⟨⟨by simpa [orbitUnitary, hN] using hN2, by simpa [orbitUnitary, hN] using hN2⟩,
      rfl, by simp [orbitUnitary, orbitProjector, halfTurnProjector, hN]⟩

theorem poleProjector_hermitian : Hermitian poleProjector := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [poleProjector, Matrix.conjTranspose_apply]

theorem poleProjector_idempotent : poleProjector * poleProjector = poleProjector := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [poleProjector, Matrix.mul_apply, Fin.sum_univ_two]

theorem poleProjector_rank : Matrix.rank poleProjector = 1 := by
  classical
  have he : poleProjector = Matrix.diagonal (![1, 0] : Fin 2 → ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [poleProjector, Matrix.diagonal]
  rw [he, Matrix.rank_diagonal]
  rw [Fintype.card_subtype, Finset.card_filter]
  norm_num [Fin.sum_univ_two]

/-- Each non-identity member of the tomography family is a genuine
Hermitian rank-one projector, obtained without assuming projector data. -/
theorem orbitProjector_spec (u : Coordinates) (hu : normSq u = 1) (k : Fin 3) :
    Hermitian (orbitProjector u k) ∧
      orbitProjector u k * orbitProjector u k = orbitProjector u k ∧
      Matrix.rank (orbitProjector u k) = 1 := by
  obtain ⟨hU, _, hP⟩ := orbitUnitary_spec u hu k
  let U := orbitUnitary u k
  rw [hP]
  refine ⟨?_, ?_, ?_⟩
  · change (U * poleProjector * U.conjTranspose).conjTranspose = _
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      show poleProjector.conjTranspose = poleProjector from poleProjector_hermitian, mul_assoc]
    rfl
  · change (U * poleProjector * U.conjTranspose) * (U * poleProjector * U.conjTranspose) = _
    calc
      (U * poleProjector * U.conjTranspose) * (U * poleProjector * U.conjTranspose) =
          U * (poleProjector * (U.conjTranspose * U) * poleProjector) * U.conjTranspose := by
            simp only [mul_assoc]
      _ = U * poleProjector * U.conjTranspose := by
        rw [hU.1, mul_one, poleProjector_idempotent]
  · rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
      (Matrix.isUnit_det_of_left_inverse hU.2),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _
      (Matrix.isUnit_det_of_left_inverse hU.1)]
    exact poleProjector_rank

theorem projectorFamily_actual (u : Coordinates) (hu : normSq u = 1) (k : Fin 4) :
    projectorFamily u k = 1 ∨ ∃ U : UnaryMatrix,
      GateSemantics.IsUnitary U ∧ U * axis u = axis u * U ∧
        projectorFamily u k = U * poleProjector * U.conjTranspose := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr ⟨orbitUnitary u 0, orbitUnitary_spec u hu 0⟩
  · exact Or.inr ⟨orbitUnitary u 1, orbitUnitary_spec u hu 1⟩
  · exact Or.inr ⟨orbitUnitary u 2, orbitUnitary_spec u hu 2⟩

/-- Replace the identity test by the other computational pole, so every
test in the tomography family is a pure projector. -/
def pureProjectorFamily (u : Coordinates) : Fin 4 → UnaryMatrix :=
  ![1 - poleProjector, poleProjector, quarterTurnProjector u, halfTurnProjector u]

theorem pureProjectorFamily_span_top (u : Coordinates) (hu : normSq u = 1)
    (hz : 0 < |u.z|) (hzt : |u.z| < 1) :
    Submodule.span ℂ (Set.range (pureProjectorFamily u)) = ⊤ := by
  apply top_unique
  rw [← projectorFamily_span_top u hu hz hzt]
  apply Submodule.span_le.mpr
  rintro M ⟨k, rfl⟩
  fin_cases k
  · have h0 : pureProjectorFamily u 0 ∈
        Submodule.span ℂ (Set.range (pureProjectorFamily u)) := Submodule.subset_span ⟨0, rfl⟩
    have h1 : pureProjectorFamily u 1 ∈
        Submodule.span ℂ (Set.range (pureProjectorFamily u)) := Submodule.subset_span ⟨1, rfl⟩
    have hsum := (Submodule.span ℂ (Set.range (pureProjectorFamily u))).add_mem h0 h1
    change (1 - poleProjector) + poleProjector ∈ _ at hsum
    change (1 : UnaryMatrix) ∈ _
    rw [sub_add_cancel] at hsum
    exact hsum
  · exact Submodule.subset_span ⟨1, rfl⟩
  · exact Submodule.subset_span ⟨2, rfl⟩
  · exact Submodule.subset_span ⟨3, rfl⟩

theorem southPoleProjector_spec :
    Hermitian (1 - poleProjector) ∧
      (1 - poleProjector) * (1 - poleProjector) = 1 - poleProjector ∧
      Matrix.rank (1 - poleProjector) = 1 := by
  classical
  have he : (1 : UnaryMatrix) - poleProjector = Matrix.diagonal (![0, 1] : Fin 2 → ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [poleProjector, Matrix.diagonal, Matrix.one_apply]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [poleProjector, Matrix.one_apply, Matrix.conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [poleProjector, Matrix.one_apply,
      Matrix.mul_apply, Fin.sum_univ_two]
  · rw [he, Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_filter]
    norm_num [Fin.sum_univ_two]

theorem pureProjectorFamily_spec (u : Coordinates) (hu : normSq u = 1) (k : Fin 4) :
    Hermitian (pureProjectorFamily u k) ∧
      pureProjectorFamily u k * pureProjectorFamily u k = pureProjectorFamily u k ∧
      Matrix.rank (pureProjectorFamily u k) = 1 := by
  fin_cases k
  · exact southPoleProjector_spec
  · exact orbitProjector_spec u hu 0
  · exact orbitProjector_spec u hu 1
  · exact orbitProjector_spec u hu 2

end
end AdditiveDichotomyRebuild.ObliqueUnaryProjectors
