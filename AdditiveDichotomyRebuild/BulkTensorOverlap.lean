import AdditiveDichotomyRebuild.BulkFlatteningOverlap
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Tensor-product trace overlap without a Schatten-norm oracle

The estimate is obtained by constructing the tensor product of the two actual
Gram spectral bases and factoring its sum of column lengths. This proves the
binary step underlying the tensor-power overlap in `analytic:bulk`.
-/

namespace AdditiveDichotomyRebuild.BulkTensorOverlap

open scoped BigOperators TensorProduct InnerProduct
open BulkFlatteningOverlap

noncomputable section

variable {E F H K ι κ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [Fintype ι] [Fintype κ]

local instance : CompleteSpace E := FiniteDimensional.complete ℂ E
local instance : CompleteSpace F := FiniteDimensional.complete ℂ F
local instance : CompleteSpace H := FiniteDimensional.complete ℂ H
local instance : CompleteSpace K := FiniteDimensional.complete ℂ K
local instance : CompleteSpace (F ⊗[ℂ] K) := FiniteDimensional.complete ℂ _
local instance : CompleteSpace (E ⊗[ℂ] H) := FiniteDimensional.complete ℂ _

/-- Column masses multiply for the literal tensor map and product basis. -/
theorem tensor_column_mass (A : F →L[ℂ] E) (B : K →L[ℂ] H)
    (b : OrthonormalBasis ι ℂ F) (c : OrthonormalBasis κ ℂ K) :
    ∑ i : ι × κ, ‖TensorProduct.mapL A B (b.tensorProduct c i)‖ =
      (∑ i, ‖A (b i)‖) * (∑ j, ‖B (c j)‖) := by
  simp only [OrthonormalBasis.tensorProduct_apply', TensorProduct.mapL_tmul,
    TensorProduct.norm_tmul]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Tensor products of the actual Gram bases give the product of the two
actual trace norms as their column mass. -/
theorem tensor_gram_column_mass (A : F →L[ℂ] E) (B : K →L[ℂ] H) :
    let hA := (ContinuousLinearMap.isPositive_adjoint_comp_self A).toLinearMap
    let hB := (ContinuousLinearMap.isPositive_adjoint_comp_self B).toLinearMap
    ∑ i, ‖TensorProduct.mapL A B
      ((hA.isSymmetric.eigenvectorBasis rfl).tensorProduct
        (hB.isSymmetric.eigenvectorBasis rfl) i)‖ = traceNorm A * traceNorm B := by
  dsimp only
  rw [tensor_column_mass]
  simp only [gram_eigenbasis_column_norm, traceNorm]

/-- The tensor-product version of the manuscript's trace inequality is proved
from actual spectral bases, without assuming multiplicativity of a norm. -/
theorem tensor_trace_overlap_le (X : (F ⊗[ℂ] K) →L[ℂ] (E ⊗[ℂ] H))
    (A : F →L[ℂ] E) (B : K →L[ℂ] H) :
    ‖LinearMap.trace ℂ (F ⊗[ℂ] K) (X† ∘L TensorProduct.mapL A B).toLinearMap‖ ≤
      ‖X‖ * (traceNorm A * traceNorm B) := by
  let hA := (ContinuousLinearMap.isPositive_adjoint_comp_self A).toLinearMap
  let hB := (ContinuousLinearMap.isPositive_adjoint_comp_self B).toLinearMap
  have ht := trace_overlap_le_columns X (TensorProduct.mapL A B)
    ((hA.isSymmetric.eigenvectorBasis rfl).tensorProduct
      (hB.isSymmetric.eigenvectorBasis rfl))
  simpa only [tensor_gram_column_mass] using ht

end
end AdditiveDichotomyRebuild.BulkTensorOverlap
