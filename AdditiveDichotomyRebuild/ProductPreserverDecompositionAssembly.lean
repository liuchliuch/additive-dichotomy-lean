import AdditiveDichotomyRebuild.ProductPreserverDecompositionPermutation
import AdditiveDichotomyRebuild.ProductPreserverGeometryNormalization

/-! Exact global assembly from the vacuum and single-flip columns. The
permutation, unit phases, unary matrices and residual identity are all
constructed inside the proof. -/
namespace AdditiveDichotomyRebuild.ProductPreserverDecomposition

open GateSemantics PortTensorFactorization LocalAdjointProductRigidity ProjectiveTower
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem physicalPermutation_adjoint {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (physicalPermutation σ)ᴴ = physicalPermutation σ⁻¹ := by
  rw [physicalPermutation,permutationMatrix_conjTranspose]
  exact congrArg permutationMatrix (map_inv (wireActionHom n) σ).symm

theorem tensor_permutation_adjoint_preserves {n : ℕ} (V : Fin n → UnaryFrame)
    (σ : Equiv.Perm (Fin n)) :
    PreservesPureProducts (tensorFactors (fun i => (V i).matrix) * physicalPermutation σ)ᴴ := by
  rw [Matrix.conjTranspose_mul,tensorFactors_conjTranspose,physicalPermutation_adjoint]
  exact (physicalPermutation_preservesPureProducts σ⁻¹).mul
    (tensorFactors_preservesPureProducts _
      (fun i => TensorFrameReflection.conjTranspose_isUnitary (V i).unitary))

theorem adjoint_mul_column_of_same {n : ℕ} {C R : QubitMatrix n}
    (hC : IsUnitary C) (b : Bits n) (he : ∀ y, C y b = R y b) :
    ∀ y, (Cᴴ * R) y b = (1 : QubitMatrix n) y b := by
  intro y
  rw [Matrix.mul_apply]
  simp_rw [← he]
  exact congrFun (congrFun hC.1 y) b

/-- All singleton-ray witnesses are consumed internally to construct one
physical permutation and actual unitary unary phases. -/
theorem decomposition_of_vacuum_columns {n : ℕ} {R : QubitMatrix n}
    (hR : IsUnitary R) (hprod : PreservesPureProducts R)
    (hzero : ∀ y, R y (vacuum n) = (1 : QubitMatrix n) y (vacuum n))
    (hcol : ∀ i : Fin n, ∃ j : Fin n, ∃ a : ℂ, ‖a‖=1 ∧
      ∀ y, R y (single i) = a * (if y=single j then 1 else 0)) :
    ∃ (σ : Equiv.Perm (Fin n)) (V : Fin n → UnaryFrame),
      R = tensorFactors (fun j => (V j).matrix) * physicalPermutation σ := by
  classical
  obtain ⟨σ,a,ha,hcols⟩ := exists_site_permutation hR hcol
  let V : Fin n → UnaryFrame := fun j => diagonalPhaseFrame (a (σ.symm j)) (ha (σ.symm j))
  let C : QubitMatrix n := tensorFactors (fun j => (V j).matrix) * physicalPermutation σ
  have hC : IsUnitary C :=
    (tensorFactors_isUnitary _ (fun j => (V j).unitary)).mul (physicalPermutation_isUnitary σ)
  have hc0 : ∀ y, C y (vacuum n) = R y (vacuum n) := by
    intro y
    exact (phase_permutation_columns σ a ha).1 y |>.trans (hzero y).symm
  have hc1 : ∀ i y, C y (single i) = R y (single i) := by
    intro i y
    exact (phase_permutation_columns σ a ha).2 i y |>.trans (hcols i y).symm
  have hsunit : IsUnitary (Cᴴ * R) := (TensorFrameReflection.conjTranspose_isUnitary hC).mul hR
  have hsprod : PreservesPureProducts (Cᴴ * R) :=
    (tensor_permutation_adjoint_preserves V σ).mul hprod
  have hs : Cᴴ * R = 1 := unitary_eq_one_of_product_columns hsunit
    (fun v => ProductPreserverGeometry.preserves_productTensor_of_preservesPureProducts _ hsprod
      (ProductPreserverGeometry.isProductTensor_tensorState v))
    (adjoint_mul_column_of_same hC (vacuum n) hc0)
    (fun i => adjoint_mul_column_of_same hC (single i) (hc1 i))
  refine ⟨σ,V,?_⟩
  change R=C
  calc
    R = C * (Cᴴ * R) := by rw [← mul_assoc,hC.2,one_mul]
    _ = C := by rw [hs,mul_one]

end
end AdditiveDichotomyRebuild.ProductPreserverDecomposition
