import AdditiveDichotomyRebuild.DerivedMatrixCommutatorCorrectionCoordinates
import AdditiveDichotomyRebuild.PerfectCommutatorCorrection

namespace AdditiveDichotomyRebuild.DerivedMatrixCommutatorCorrection
open PositiveInvariantLieDecomposition
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
local notation "Op" => EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι

attribute [local instance] matrixLieNormed matrixLieNormedSpace derivedNormed derivedNormedSpace

def operatorEquiv : Mat ≃⋆ₐ[ℂ] Op := Matrix.toEuclideanCLM

@[simp] theorem operatorEquiv_norm (A : Mat) : ‖operatorEquiv A‖ = ‖A‖ := rfl

theorem operatorEquiv_real_smul (c : ℝ) (A : Mat) :
    operatorEquiv (c • A) = c • operatorEquiv A :=
  (operatorEquiv (ι := ι)).toAlgEquiv.toAlgHom.map_smul_of_tower c A

theorem operatorEquiv_exp (A : Mat) :
    operatorEquiv (NormedSpace.exp A) = NormedSpace.exp (operatorEquiv A) := by
  let : NormedAlgebra ℚ Mat := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ Op := .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (operatorEquiv (ι := ι))
    (StarAlgEquiv.isometry (operatorEquiv (ι := ι))).continuous A

def leftGenerator (L : LieSubalgebra ℝ Mat) (A : derived L) (c : ℝ) : derived L :=
  Real.sqrt |c| • A

def rightGenerator (L : LieSubalgebra ℝ Mat) (B : derived L) (c : ℝ) : derived L :=
  PerfectCommutatorCorrection.signedRoot c • B

def leftFactor (L : LieSubalgebra ℝ Mat) (A : derived L) (c : ℝ) : Mat :=
  NormedSpace.exp (matrixOf L (leftGenerator L A c))

def rightFactor (L : LieSubalgebra ℝ Mat) (B : derived L) (c : ℝ) : Mat :=
  NormedSpace.exp (matrixOf L (rightGenerator L B c))

def correctionProduct (L : LieSubalgebra ℝ Mat) {h : ℕ}
    (A B : Fin h → derived L) (c : Fin h → ℝ) : Mat :=
  (List.ofFn (fun i => UnitaryCommutatorStability.matrixCommutator
    (leftFactor L (A i) (c i)) (rightFactor L (B i) (c i)))).prod

/-- Both displayed exponential generators are actual members of the derived
ideal; no ambient projection or closure assertion is a premise. -/
theorem generators_mem_derived (L : LieSubalgebra ℝ Mat) (A B : derived L) (c : ℝ) :
    (leftGenerator L A c).val ∈ derived L ∧ (rightGenerator L B c).val ∈ derived L :=
  ⟨(leftGenerator L A c).property, (rightGenerator L B c).property⟩

theorem operator_leftFactor (L : LieSubalgebra ℝ Mat) (A : derived L) (c : ℝ) :
    operatorEquiv (leftFactor L A c) =
      PerfectCommutatorCorrection.leftFactor (operatorEquiv (matrixOf L A)) c := by
  rw [leftFactor, operatorEquiv_exp]
  change NormedSpace.exp (operatorEquiv (Real.sqrt |c| • matrixOf L A)) = _
  rw [operatorEquiv_real_smul]
  rfl

theorem operator_rightFactor (L : LieSubalgebra ℝ Mat) (B : derived L) (c : ℝ) :
    operatorEquiv (rightFactor L B c) =
      PerfectCommutatorCorrection.rightFactor (operatorEquiv (matrixOf L B)) c := by
  rw [rightFactor, operatorEquiv_exp]
  change NormedSpace.exp (operatorEquiv (PerfectCommutatorCorrection.signedRoot c • matrixOf L B)) = _
  rw [operatorEquiv_real_smul]
  rfl

theorem operator_matrixCommutator (U V : Mat) :
    operatorEquiv (UnitaryCommutatorStability.matrixCommutator U V) =
      UnitaryCommutatorStability.commutator (operatorEquiv U) (operatorEquiv V) := by
  change operatorEquiv (U * V * star U * star V) = _
  rw [map_mul, map_mul, map_mul, map_star, map_star]
  rfl

theorem operator_correctionProduct (L : LieSubalgebra ℝ Mat) {h : ℕ}
    (A B : Fin h → derived L) (c : Fin h → ℝ) :
    operatorEquiv (correctionProduct L A B c) =
      PerfectCommutatorCorrection.correctionProduct
        (fun i => operatorEquiv (matrixOf L (A i)))
        (fun i => operatorEquiv (matrixOf L (B i))) c := by
  unfold correctionProduct
  rw [map_list_prod]
  simp only [List.map_ofFn, Function.comp_def, operator_matrixCommutator,
    operator_leftFactor, operator_rightFactor,
    PerfectCommutatorCorrection.correctionProduct, PerfectCommutatorCorrection.localCorrection]

theorem operator_skew (L : LieSubalgebra ℝ Mat)
    (hL : ∀ X ∈ L, X.conjTranspose = -X) (A : derived L) :
    operatorEquiv (matrixOf L A) ∈ skewAdjoint Op := by
  apply skewAdjoint.mem_iff.mpr
  rw [← map_star, ← map_neg]
  congr 1
  exact hL A.val.val A.val.property

theorem operator_bracket (L : LieSubalgebra ℝ Mat) (A B : derived L) :
    operatorEquiv (matrixOf L ⁅A, B⁆) =
      GroupCommutatorBounds.bracket (operatorEquiv (matrixOf L A)) (operatorEquiv (matrixOf L B)) := by
  change operatorEquiv (matrixOf L A * matrixOf L B - matrixOf L B * matrixOf L A) = _
  rw [map_sub, map_mul, map_mul]
  rfl

theorem operator_coordinates (L : LieSubalgebra ℝ Mat) {h : ℕ}
    (A B : Fin h → derived L) (c : Fin h → ℝ) (X : derived L)
    (hX : (∑ i, c i • ⁅A i, B i⁆) = X) :
    operatorEquiv (matrixOf L X) =
      ∑ i, c i • GroupCommutatorBounds.bracket
        (operatorEquiv (matrixOf L (A i))) (operatorEquiv (matrixOf L (B i))) := by
  have hm := congrArg (matrixOfLinear L) hX
  simp only [map_sum, map_smul] at hm
  change (∑ i, c i • matrixOf L ⁅A i, B i⁆) = matrixOf L X at hm
  rw [← hm, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [operatorEquiv_real_smul, operator_bracket]

theorem factors_unitary (L : LieSubalgebra ℝ Mat)
    (hL : ∀ X ∈ L, X.conjTranspose = -X) (A B : derived L) (c : ℝ) :
    leftFactor L A c ∈ unitary Mat ∧ rightFactor L B c ∈ unitary Mat := by
  let : NormedAlgebra ℚ Mat := .restrictScalars ℚ ℂ _
  constructor
  · apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    exact skewAdjoint.mem_iff.mpr (hL _ (leftGenerator L A c).val.property)
  · apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    exact skewAdjoint.mem_iff.mpr (hL _ (rightGenerator L B c).val.property)

/-- The analytic correction theorem transported to literal physical matrices
with the scoped Euclidean operator norm. -/
theorem matrix_correction_bound (L : LieSubalgebra ℝ Mat)
    (hL : ∀ X ∈ L, X.conjTranspose = -X) {h : ℕ}
    (A B : Fin h → derived L) (c : Fin h → ℝ) (X : derived L)
    (hX : (∑ i, c i • ⁅A i, B i⁆) = X)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ha : ∀ i, ‖matrixOf L (A i)‖ ≤ M) (hb : ∀ i, ‖matrixOf L (B i)‖ ≤ M)
    (hc : ∀ i, |c i| ≤ C * ‖matrixOf L X‖)
    (hsmall : ‖matrixOf L X‖ ≤ PerfectCommutatorCorrection.correctionRadius h C M) :
    ‖correctionProduct L A B c - NormedSpace.exp (matrixOf L X)‖ ≤
      PerfectCommutatorCorrection.correctionConstant h C M * ‖matrixOf L X‖ *
        Real.sqrt ‖matrixOf L X‖ ∧
    ∀ i, leftFactor L (A i) (c i) ∈ unitary Mat ∧
      rightFactor L (B i) (c i) ∈ unitary Mat ∧
      ‖leftFactor L (A i) (c i) - 1‖ ≤
        PerfectCommutatorCorrection.factorConstant C M * Real.sqrt ‖matrixOf L X‖ ∧
      ‖rightFactor L (B i) (c i) - 1‖ ≤
        PerfectCommutatorCorrection.factorConstant C M * Real.sqrt ‖matrixOf L X‖ := by
  have hp := PerfectCommutatorCorrection.perfect_commutator_correction
    (fun i => operatorEquiv (matrixOf L (A i)))
    (fun i => operatorEquiv (matrixOf L (B i)))
    (fun i => operator_skew L hL (A i)) (fun i => operator_skew L hL (B i))
    hC hM ha hb (operatorEquiv (matrixOf L X)) c
    (operator_coordinates L A B c X hX) (norm_nonneg (matrixOf L X)) hc hsmall
  constructor
  · calc
      _ = ‖operatorEquiv (correctionProduct L A B c - NormedSpace.exp (matrixOf L X))‖ :=
        (operatorEquiv_norm (ι := ι) _).symm
      _ = ‖PerfectCommutatorCorrection.correctionProduct
          (fun i => operatorEquiv (matrixOf L (A i)))
          (fun i => operatorEquiv (matrixOf L (B i))) c -
          NormedSpace.exp (operatorEquiv (matrixOf L X))‖ := by
        rw [map_sub, operator_correctionProduct, operatorEquiv_exp]
      _ ≤ _ := hp.1
  · intro i
    have hu := factors_unitary L hL (A i) (B i) (c i)
    refine ⟨hu.1, hu.2, ?_, ?_⟩
    · calc
        _ = ‖operatorEquiv (ι := ι) (leftFactor L (A i) (c i) - 1)‖ := (operatorEquiv_norm (ι := ι) _).symm
        _ = ‖PerfectCommutatorCorrection.leftFactor (operatorEquiv (matrixOf L (A i))) (c i) - 1‖ := by
          rw [map_sub, map_one, operator_leftFactor]
        _ ≤ _ := (hp.2 i).2.2.1
    · calc
        _ = ‖operatorEquiv (ι := ι) (rightFactor L (B i) (c i) - 1)‖ := (operatorEquiv_norm (ι := ι) _).symm
        _ = ‖PerfectCommutatorCorrection.rightFactor (operatorEquiv (matrixOf L (B i))) (c i) - 1‖ := by
          rw [map_sub, map_one, operator_rightFactor]
        _ ≤ _ := (hp.2 i).2.2.2

/-- Every actual skew-Hermitian matrix Lie algebra has fixed finite
commutator correction data on its derived ideal. The only input is the Lie
subalgebra and its skew-Hermitian property. The finite family, coordinate
function, positive error and factor constants, and positive radius are
constructed internally. Every factor is an exponential of a displayed real
multiple of an element of the derived ideal. -/
theorem exists_derived_matrix_correction (L : LieSubalgebra ℝ Mat)
    (hL : ∀ X ∈ L, X.conjTranspose = -X) :
    ∃ (h : ℕ) (A B : Fin h → derived L) (c : derived L → Fin h → ℝ)
      (K q ρ : ℝ), 0 < K ∧ 0 < q ∧ 0 < ρ ∧
      (∀ X : derived L, (∑ i, c X i • ⁅A i, B i⁆) = X) ∧
      ∀ X : derived L, ‖matrixOf L X‖ ≤ ρ →
        ‖correctionProduct L A B (c X) - NormedSpace.exp (matrixOf L X)‖ ≤
          K * ‖matrixOf L X‖ * Real.sqrt ‖matrixOf L X‖ ∧
        ∀ i, leftFactor L (A i) (c X i) ∈ unitary Mat ∧
          rightFactor L (B i) (c X i) ∈ unitary Mat ∧
          ‖leftFactor L (A i) (c X i) - 1‖ ≤ q * Real.sqrt ‖matrixOf L X‖ ∧
          ‖rightFactor L (B i) (c X i) - 1‖ ≤ q * Real.sqrt ‖matrixOf L X‖ := by
  obtain ⟨h, A, B, c, C, M, hC, hM, hrep, hc, ha, hb⟩ :=
    exists_fixed_bounded_coordinates L hL
  let K := 1 + PerfectCommutatorCorrection.correctionConstant h C M
  let q := 1 + PerfectCommutatorCorrection.factorConstant C M
  let ρ := PerfectCommutatorCorrection.correctionRadius h C M
  have hfactor := PerfectCommutatorCorrection.factorConstant_nonneg hC.le hM.le
  have hK : 0 < K := by
    dsimp [K, PerfectCommutatorCorrection.correctionConstant]
    positivity
  have hq : 0 < q := by dsimp [q]; linarith
  refine ⟨h, A, B, c, K, q, ρ, hK, hq,
    PerfectCommutatorCorrection.correctionRadius_pos h hC.le hM.le, hrep, ?_⟩
  intro X hsmall
  have he := matrix_correction_bound L hL A B (c X) X (hrep X)
    hC.le hM.le ha hb (hc X) hsmall
  constructor
  · exact he.1.trans (by dsimp [K]; gcongr; linarith)
  · intro i
    refine ⟨(he.2 i).1, (he.2 i).2.1, ?_, ?_⟩
    · exact (he.2 i).2.2.1.trans (by dsimp [q]; gcongr; linarith)
    · exact (he.2 i).2.2.2.trans (by dsimp [q]; gcongr; linarith)

end
end AdditiveDichotomyRebuild.DerivedMatrixCommutatorCorrection
