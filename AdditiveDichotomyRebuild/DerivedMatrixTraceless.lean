import AdditiveDichotomyRebuild.PositiveInvariantLieDecomposition
import AdditiveDichotomyRebuild.AbelianPlacementFamily

/-! Actual matrix elements of a derived Lie ideal have zero trace. A
nonzero skew-Hermitian derived element therefore supplies a nonscalar
Hermitian matrix, without a separate noncentrality premise. -/
namespace AdditiveDichotomyRebuild.DerivedMatrixTraceless

open GateSemantics PositiveInvariantLieDecomposition
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_eq_zero_of_mem_derived (L : LieSubalgebra ℝ (Matrix ι ι ℂ))
    (X : L) (hX : X ∈ derived L) : Matrix.trace X.val = 0 := by
  change X ∈ (derived L).toSubmodule at hX
  rw [derived_span] at hX
  induction hX using Submodule.span_induction with
  | mem X hX =>
      obtain ⟨⟨A, B⟩, rfl⟩ := hX
      change Matrix.trace (A.val * B.val - B.val * A.val) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  | zero => simp
  | add X Y _ _ hX hY =>
      change Matrix.trace (X.val + Y.val) = 0
      rw [Matrix.trace_add, hX, hY, add_zero]
  | smul c X _ hX => simp [Matrix.trace_smul, hX]

theorem trace_derived (L : LieSubalgebra ℝ (Matrix ι ι ℂ)) (X : derived L) :
    Matrix.trace X.val.val = 0 := trace_eq_zero_of_mem_derived L X.val X.property

theorem exists_nonzero_derived (L : LieSubalgebra ℝ (Matrix ι ι ℂ))
    (hL : derived L ≠ ⊥) :
    ∃ X : derived L, X.val.val ≠ 0 := by
  classical
  by_contra h
  apply hL
  apply le_antisymm _ bot_le
  intro X hX
  have hz : X.val = 0 := by
    by_contra hne
    exact h ⟨⟨X,hX⟩,hne⟩
  have hzero : X = 0 := Subtype.ext hz
  simpa only [hzero] using (zero_mem (⊥ : LieIdeal ℝ L))

/-- The chosen Hermitian matrix comes from a genuine nonzero derived
element. Scalar directions, including the width-zero case, are excluded
by the internally proved trace equation. -/
theorem exists_hermitian_derived {n : ℕ} (L : LieSubalgebra ℝ (QubitMatrix n))
    (hskew : ∀ X ∈ L, X.conjTranspose = -X) (hL : derived L ≠ ⊥) :
    ∃ (X : derived L) (A : QubitMatrix n),
      A = (-Complex.I) • X.val.val ∧ A.conjTranspose = A ∧
      Matrix.trace A = 0 ∧ A ≠ 0 ∧
      (¬ ∃ c : ℂ, A = c • (1 : QubitMatrix n)) ∧
      Complex.I • A = X.val.val := by
  obtain ⟨X, hX⟩ := exists_nonzero_derived L hL
  let A := (-Complex.I) • X.val.val
  have hcancel : Complex.I • A = X.val.val := by
    dsimp [A]
    rw [smul_smul]
    norm_num [Complex.I_mul_I]
  have hherm : A.conjTranspose = A := by
    have hs := hskew X.val.val X.val.property
    simp only [A, Matrix.conjTranspose_smul, hs, star_neg, Complex.star_def,
      Complex.conj_I, neg_neg]
    module
  have htrace : Matrix.trace A = 0 := by
    simp [A, Matrix.trace_smul, trace_derived L X]
  have hne : A ≠ 0 := by
    intro hzero
    apply hX
    rw [← hcancel, hzero, smul_zero]
  exact ⟨X,A,rfl,hherm,htrace,hne,
    AbelianPlacementFamily.nonzero_traceless_not_scalar A htrace hne,hcancel⟩

end
end AdditiveDichotomyRebuild.DerivedMatrixTraceless
