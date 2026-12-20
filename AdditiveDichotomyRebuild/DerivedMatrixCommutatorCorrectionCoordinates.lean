import AdditiveDichotomyRebuild.SkewHermitianDerivedCoordinates

namespace AdditiveDichotomyRebuild.DerivedMatrixCommutatorCorrection
open PositiveInvariantLieDecomposition
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

local instance matrixLieNormed (L : LieSubalgebra ℝ Mat) : NormedAddCommGroup L :=
  inferInstanceAs (NormedAddCommGroup L.toSubmodule)
local instance matrixLieNormedSpace (L : LieSubalgebra ℝ Mat) : NormedSpace ℝ L :=
  inferInstanceAs (NormedSpace ℝ L.toSubmodule)
local instance derivedNormed (L : LieSubalgebra ℝ Mat) : NormedAddCommGroup (derived L) :=
  inferInstanceAs (NormedAddCommGroup (derived L).toSubmodule)
local instance derivedNormedSpace (L : LieSubalgebra ℝ Mat) : NormedSpace ℝ (derived L) :=
  inferInstanceAs (NormedSpace ℝ (derived L).toSubmodule)

/-- The actual matrix represented by an element of the actual derived ideal. -/
def matrixOf (L : LieSubalgebra ℝ Mat) (X : derived L) : Mat := X.val.val

def matrixOfLinear (L : LieSubalgebra ℝ Mat) : derived L →ₗ[ℝ] Mat where
  toFun := matrixOf L
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem norm_matrixOf (L : LieSubalgebra ℝ Mat) (X : derived L) :
    ‖matrixOf L X‖ = ‖X‖ := rfl

/-- A finite family, a single coordinate function, and uniform positive
bounds are all selected from the given skew-Hermitian Lie subalgebra. -/
theorem exists_fixed_bounded_coordinates (L : LieSubalgebra ℝ Mat)
    (hL : ∀ X ∈ L, X.conjTranspose = -X) :
    ∃ (h : ℕ) (A B : Fin h → derived L) (c : derived L → Fin h → ℝ) (C M : ℝ),
      0 < C ∧ 0 < M ∧
      (∀ X : derived L, (∑ i, c X i • ⁅A i, B i⁆) = X) ∧
      (∀ (X : derived L) i, |c X i| ≤ C * ‖matrixOf L X‖) ∧
      (∀ i, ‖matrixOf L (A i)‖ ≤ M) ∧ (∀ i, ‖matrixOf L (B i)‖ ≤ M) := by
  let b := Module.finBasis ℝ (derived L)
  let d := Module.finrank ℝ (derived L)
  obtain ⟨c, C, hC, hc, hb⟩ :=
    SkewHermitianDerivedCoordinates.exists_bounded_bracket_coordinates L hL b
  let e : Fin (Fintype.card (Fin d × Fin d)) ≃ Fin d × Fin d :=
    (Fintype.equivFin (Fin d × Fin d)).symm
  let M : ℝ := 1 + ∑ j : Fin d, ‖b j‖
  have hM : 0 < M := by
    change 0 < 1 + ∑ j : Fin d, ‖b j‖
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun j _ => norm_nonneg (b j)))
  have hbound (j : Fin d) : ‖b j‖ ≤ M := by
    have hs : ‖b j‖ ≤ ∑ k : Fin d, ‖b k‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg (b k)) (Finset.mem_univ j)
    change ‖b j‖ ≤ 1 + ∑ k : Fin d, ‖b k‖
    linarith
  refine ⟨Fintype.card (Fin d × Fin d), (fun i => b (e i).1),
    (fun i => b (e i).2), (fun X i => c X (e i)), C, M, hC, hM, ?_, ?_, ?_, ?_⟩
  · intro X
    calc
      _ = ∑ p : Fin d × Fin d, c X p • ⁅b p.1, b p.2⁆ := e.sum_comp _
      _ = X := hc X
  · intro X i
    exact hb X (e i)
  · intro i
    exact hbound (e i).1
  · intro i
    exact hbound (e i).2

end
end AdditiveDichotomyRebuild.DerivedMatrixCommutatorCorrection
