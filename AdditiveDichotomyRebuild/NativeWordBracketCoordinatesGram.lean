import AdditiveDichotomyRebuild.SkewHermitianLieDecomposition
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace AdditiveDichotomyRebuild.NativeWordBracketCoordinates
open SkewHermitianLieDecomposition
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- The real Hilbert--Schmidt Gram matrix, with literal matrix trace entries. -/
def traceGram {d : ℕ} (E : Fin d → Mat) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (Matrix.trace ((E i)ᴴ * E j)).re

/-- Explicit inverse-Gram coordinates, using ordinary nonsingular matrix
inversion and finite real sums. -/
def gramCoordinate {d : ℕ} (E : Fin d → Mat) (X : Mat) (j : Fin d) : ℝ :=
  ∑ k, (traceGram E)⁻¹ j k * (Matrix.trace ((E k)ᴴ * X)).re

def gramCoordinateLinear {d : ℕ} (E : Fin d → Mat) (j : Fin d) : Mat →ₗ[ℝ] ℝ :=
  ∑ k, (traceGram E)⁻¹ j k • hsForm (E k)

@[simp] theorem gramCoordinateLinear_apply {d : ℕ} (E : Fin d → Mat) (j : Fin d) (X : Mat) :
    gramCoordinateLinear E j X = gramCoordinate E X j := by
  simp only [gramCoordinateLinear, gramCoordinate, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, hsForm_apply]

/-- A fixed positive bound obtained from the explicit coordinate linear
functionals; it works on the whole actual matrix space in the L2 operator norm. -/
def gramCoordinateBound {d : ℕ} (E : Fin d → Mat) : ℝ :=
  1 + ∑ j, ‖(gramCoordinateLinear E j).toContinuousLinearMap‖

theorem gramCoordinateBound_pos {d : ℕ} (E : Fin d → Mat) : 0 < gramCoordinateBound E := by
  unfold gramCoordinateBound
  exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun j _ => norm_nonneg _))

theorem gramCoordinate_bound {d : ℕ} (E : Fin d → Mat) (X : Mat) (j : Fin d) :
    |gramCoordinate E X j| ≤ gramCoordinateBound E * ‖X‖ := by
  let f := (gramCoordinateLinear E j).toContinuousLinearMap
  have hf : |gramCoordinate E X j| ≤ ‖f‖ * ‖X‖ := by
    simpa only [f, LinearMap.coe_toContinuousLinearMap', gramCoordinateLinear_apply,
      Real.norm_eq_abs] using f.le_opNorm X
  have hbound : ‖f‖ ≤ gramCoordinateBound E := by
    have hs : ‖f‖ ≤ ∑ k, ‖(gramCoordinateLinear E k).toContinuousLinearMap‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg ((gramCoordinateLinear E k).toContinuousLinearMap)) (Finset.mem_univ j)
    unfold gramCoordinateBound
    linarith
  exact hf.trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg X))

/-- Positivity of the literal real trace pairing makes the Gram matrix of
any actual matrix-subspace basis nonsingular. -/
theorem traceGram_basis_det_ne_zero (P : Submodule ℝ Mat) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ P) :
    (traceGram (fun j => (b j : Mat))).det ≠ 0 := by
  let B : LinearMap.BilinForm ℝ P := hsForm.restrict P
  have hnondeg : B.Nondegenerate := by
    constructor
    · intro X hX
      apply Subtype.ext
      exact hsForm_definite X.val (hX X)
    · intro X hX
      apply Subtype.ext
      exact hsForm_definite X.val (hX X)
  have hd := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hnondeg
  have heq : LinearMap.BilinForm.toMatrix b B = traceGram (fun j => (b j : Mat)) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rwa [heq] at hd

theorem traceGram_mulVec_basis_coordinates (P : Submodule ℝ Mat) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ P) (X : P) :
    (traceGram (fun j => (b j : Mat))) *ᵥ b.equivFun X =
      fun k => (Matrix.trace ((b k : Mat)ᴴ * (X : Mat))).re := by
  have hsum : (∑ j, b.equivFun X j • (b j : Mat)) = (X : Mat) := by
    simpa only [map_sum, map_smul] using! congrArg P.subtype (b.sum_equivFun X)
  ext k
  change ∑ j, hsForm (b k : Mat) (b j : Mat) * b.equivFun X j = hsForm (b k : Mat) (X : Mat)
  rw [← hsum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  change _ = b.equivFun X j * hsForm (b k : Mat) (b j : Mat)
  ring

/-- The finite inverse-Gram formula is exactly the coordinates of the
selected basis, proved by solving the concrete Gram linear system. -/
theorem gramCoordinate_basis_eq (P : Submodule ℝ Mat) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ P) (X : P) :
    gramCoordinate (fun j => (b j : Mat)) (X : Mat) = b.equivFun X := by
  change (traceGram (fun j => (b j : Mat)))⁻¹ *ᵥ
    (fun k => (Matrix.trace ((b k : Mat)ᴴ * (X : Mat))).re) = _
  rw [← traceGram_mulVec_basis_coordinates P b X, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (traceGram_basis_det_ne_zero P b)), Matrix.one_mulVec]

theorem gramCoordinate_basis_reconstruct (P : Submodule ℝ Mat) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ P) (X : P) :
    (∑ j, gramCoordinate (fun k => (b k : Mat)) (X : Mat) j • (b j : Mat)) = (X : Mat) := by
  rw [gramCoordinate_basis_eq P b X]
  simpa only [map_sum, map_smul] using! congrArg P.subtype (b.sum_equivFun X)

end
end AdditiveDichotomyRebuild.NativeWordBracketCoordinates
