import AdditiveDichotomyRebuild.NativeDihedralGaugeCompleteness
import AdditiveDichotomyRebuild.NativePauliTwoBlockPhysicalPlacement
import AdditiveDichotomyRebuild.DesignCommutantGenerators
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Identification of the original consecutive wire blocks with the
actual tensor product of the two computational state spaces. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower Representation LinearMap
open TensorMonomialReflection TensorSquarePlacement DesignCommutantGenerators
open NativePauliTwoBlockPhysicalPlacement NativeFlowPlacementFamily TensorSquareReduction
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The native width group acts by its literal computational matrices. -/
def physicalWidthAction (G : GateLibrary) (n : ℕ) :
    Representation ℂ (widthGroup G n) (State n) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp (widthGroup G n).subtype)

theorem physicalWidthAction_injective (G : GateLibrary) (n : ℕ) :
    Function.Injective (physicalWidthAction G n) :=
  Matrix.toLinAlgEquiv'.injective.comp (Units.val_injective.comp Subtype.val_injective)

/-- The same physical matrices on the pair basis, transported to the
ordinary tensor product. -/
def physicalBlockOperator (k : ℕ) : QubitMatrix (k + k) ≃ₐ[ℂ] Module.End ℂ (State k ⊗[ℂ] State k) :=
  (Matrix.reindexAlgEquiv ℂ ℂ (bitsBlockEquiv k k)).trans
    (Matrix.toLinAlgEquiv'.trans (tensorCoordinates.symm.conjAlgEquiv ℂ))

def physicalWidthActionTensor (G : GateLibrary) (k : ℕ) :
    Representation ℂ (widthGroup G (k + k)) (State k ⊗[ℂ] State k) :=
  (physicalBlockOperator k).toMonoidHom.comp ((Units.coeHom _).comp (widthGroup G (k + k)).subtype)

private theorem matrixToTensorEnd_mixed {k : ℕ} (U V : QubitMatrix k) :
    matrixToTensorEnd (fun y x => U y.1 x.1 * V y.2 x.2) =
      TensorProduct.map (Matrix.toLin' U) (Matrix.toLin' V) := by
  apply TensorProduct.ext'
  intro u v
  apply tensorCoordinates.injective
  rw [matrixToTensorEnd_coordinates, TensorProduct.map_tmul, tensorCoordinates_tmul,
    tensorCoordinates_tmul]
  funext p
  change Matrix.mulVec (fun (y x : Bits k × Bits k) => U y.1 x.1 * V y.2 x.2)
      (fun x => u x.1 * v x.2) p = (U.mulVec u) p.1 * (V.mulVec v) p.2
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A literal product of the two block entries becomes the tensor of the
two associated linear operators. -/
theorem physicalBlockOperator_of_entries {k : ℕ} (A : QubitMatrix (k + k))
    (U V : QubitMatrix k)
    (h : ∀ y x, A y x = U (splitBits y).1 (splitBits x).1 * V (splitBits y).2 (splitBits x).2) :
    physicalBlockOperator k A = TensorProduct.map (Matrix.toLin' U) (Matrix.toLin' V) := by
  change matrixToTensorEnd (Matrix.reindexAlgEquiv ℂ ℂ (bitsBlockEquiv k k) A) = _
  convert matrixToTensorEnd_mixed U V using 2
  ext y x
  rw [Matrix.coe_reindexAlgEquiv]
  change A ((bitsBlockEquiv k k).symm y) ((bitsBlockEquiv k k).symm x) = _
  rw [h]
  have hy : splitBits ((bitsBlockEquiv k k).symm y) = y := (bitsBlockEquiv k k).apply_symm_apply y
  have hx : splitBits ((bitsBlockEquiv k k).symm x) = x := (bitsBlockEquiv k k).apply_symm_apply x
  rw [hy, hx]

/-- The two physical ordered placements give the tensor product of the
actual input width matrices, as an element of the actual width group. -/
theorem physicalWidthActionTensor_contains (G : GateLibrary) (k : ℕ)
    (a b : widthGroup G k) :
    ∃ u : widthGroup G (k + k),
      physicalWidthActionTensor G k u = TensorProduct.map
        (physicalWidthAction G k a) (physicalWidthAction G k b) := by
  let left := placementUnitHom (leftPlacement k) a.val
  let right := placementUnitHom (rightPlacement k) b.val
  refine ⟨⟨left * right, (widthGroup G (k + k)).mul_mem
    (placementUnitHom_left_mem_widthGroup a.property)
    (placementUnitHom_right_mem_widthGroup b.property)⟩, ?_⟩
  apply physicalBlockOperator_of_entries
  intro y x
  exact (TensorSquarePlacement.splitPorts_mul_apply
    (Function.Embedding.refl (Fin (k + k))) (a.val : QubitMatrix k) (b.val : QubitMatrix k) y x).trans
      (ite_eq_left (fun i hi => (hi ⟨i, rfl⟩).elim))

open FiniteCharacterAsymptotics FiniteCharacterMultiplicity NativeUnaryBootstrapAssembly
open UnarySymmetryGroups in
/-- Exact unary characters imply commutation on the original width action. -/
theorem physicalWidthAction_commutes (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hex : HasExactUnaryCharacters G)
    (k : ℕ) (a : widthGroup G k) (l : characterLift G hf hm) :
    Commute (physicalWidthAction G k a) (physicalRepresentation (characterLift G hf hm) k l) := by
  change Matrix.toLinAlgEquiv' (a.val : QubitMatrix k) *
      Matrix.toLinAlgEquiv' (tensorPower (FiniteCharacterAsymptotics.matrix l.val) k) =
    Matrix.toLinAlgEquiv' (tensorPower (FiniteCharacterAsymptotics.matrix l.val) k) *
      Matrix.toLinAlgEquiv' (a.val : QubitMatrix k)
  rw [← map_mul, ← map_mul]
  exact congrArg Matrix.toLinAlgEquiv' (NativeFiniteUnaryLift.lift_width_commutes hex k
    (FiniteCharacterUnaryAdapter.pullbackLiftEquiv (NativeFiniteUnaryLift.lift G) l) a)

open FiniteCharacterAsymptotics FiniteCharacterMultiplicity NativeUnaryBootstrapAssembly in
/-- The tensor-product gauge action is the original collective gauge
action at width k+k in the constructed coordinates. -/
theorem physicalWidthActionTensor_commutes (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hex : HasExactUnaryCharacters G)
    (k : ℕ) (a : widthGroup G (k + k)) (l : characterLift G hf hm) :
    Commute (physicalWidthActionTensor G k a)
      (((physicalRepresentation (characterLift G hf hm) k).tprod
        (physicalRepresentation (characterLift G hf hm) k)) l) := by
  let A := tensorPower (matrix l.val) k
  have he : physicalBlockOperator k (tensorPower (matrix l.val) (k + k)) =
      TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' A) :=
    physicalBlockOperator_of_entries _ A A (TensorFrameReflection.tensorPower_add_apply _ k k)
  change physicalBlockOperator k (a.val : QubitMatrix (k + k)) *
      TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' A) =
    TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' A) *
      physicalBlockOperator k (a.val : QubitMatrix (k + k))
  rw [← he, ← map_mul, ← map_mul]
  exact congrArg (physicalBlockOperator k) (NativeFiniteUnaryLift.lift_width_commutes hex (k + k)
    (FiniteCharacterUnaryAdapter.pullbackLiftEquiv (NativeFiniteUnaryLift.lift G) l) a)

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
