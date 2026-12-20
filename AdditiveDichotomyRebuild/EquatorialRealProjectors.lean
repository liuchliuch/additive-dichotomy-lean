import AdditiveDichotomyRebuild.EquatorialYCoordinates
import AdditiveDichotomyRebuild.ObliqueUnaryProjectors

/-! Actual real-state tomography for the Y-equatorial branch. The family
contains the two computational poles and one actual quarter-turn about Y.
The coefficient slices used in the finite extraction are displayed as real
linear combinations of literal projector compressions. -/
namespace AdditiveDichotomyRebuild.EquatorialRealProjectors
open GateSemantics
open OneSitePauliAlgebra hiding UnaryMatrix
open ObliqueUnaryProjectors HomogeneousPowerActivation
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def yCoordinates : Coordinates := ⟨0,1,0⟩
theorem yCoordinates_norm : normSq yCoordinates = 1 := by norm_num [yCoordinates, normSq, dot]

def realProjectorFamily (k : Fin 3) : GateSemantics.UnaryMatrix :=
  pureProjectorFamily yCoordinates k.castSucc

theorem realProjectorFamily_formula (k : Fin 3) : realProjectorFamily k =
    ![(1/2 : ℂ) • (1-pauliZ), (1/2 : ℂ) • (1+pauliZ),
      (1/2 : ℂ) • (1-pauliX)] k := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [realProjectorFamily, pureProjectorFamily, yCoordinates, quarterTurnProjector,
      halfTurnProjector, poleProjector, axis, matrix, pauliX, pauliY, pauliZ,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

theorem realProjectorFamily_spec (k : Fin 3) :
    Hermitian (realProjectorFamily k) ∧
      realProjectorFamily k * realProjectorFamily k = realProjectorFamily k ∧
      Matrix.rank (realProjectorFamily k) = 1 :=
  pureProjectorFamily_spec yCoordinates yCoordinates_norm k.castSucc

theorem realProjectorFamily_real (k : Fin 3) (i j : Bit) :
    (realProjectorFamily k i j).im = 0 := by
  rw [realProjectorFamily_formula]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, pauliZ, Matrix.one_apply]

def realPauliPlane : Submodule ℂ GateSemantics.UnaryMatrix :=
  Submodule.span ℂ ({1,pauliX,pauliZ} : Set GateSemantics.UnaryMatrix)

theorem projectors_recover_identity : realProjectorFamily 0 + realProjectorFamily 1 = 1 := by
  simp only [realProjectorFamily_formula]
  norm_num only [Matrix.cons_val_zero, Matrix.cons_val_one]
  module

theorem projectors_recover_X :
    realProjectorFamily 0 + realProjectorFamily 1 - (2 : ℂ) • realProjectorFamily 2 = pauliX := by
  rw [projectors_recover_identity, realProjectorFamily_formula]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliX, Matrix.one_apply]

theorem projectors_recover_Z : realProjectorFamily 1 - realProjectorFamily 0 = pauliZ := by
  simp only [realProjectorFamily_formula]
  norm_num only [Matrix.cons_val_zero, Matrix.cons_val_one]
  module

/-- Exact tomography on Span{I,X,Z}; all tests are actual real rank-one
projectors preparable from computational poles by a commuting-Y rotation. -/
theorem realProjectorFamily_span :
    Submodule.span ℂ (Set.range realProjectorFamily) = realPauliPlane := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    have hI : (1 : GateSemantics.UnaryMatrix) ∈ realPauliPlane := Submodule.subset_span (by simp)
    have hX : pauliX ∈ realPauliPlane := Submodule.subset_span (by simp)
    have hZ : pauliZ ∈ realPauliPlane := Submodule.subset_span (by simp)
    rw [realProjectorFamily_formula]
    fin_cases k
    · exact realPauliPlane.smul_mem _ (realPauliPlane.sub_mem hI hZ)
    · exact realPauliPlane.smul_mem _ (realPauliPlane.add_mem hI hZ)
    · exact realPauliPlane.smul_mem _ (realPauliPlane.sub_mem hI hX)
  · let W := Submodule.span ℂ (Set.range realProjectorFamily)
    have hP (k : Fin 3) : realProjectorFamily k ∈ W := Submodule.subset_span ⟨k,rfl⟩
    have hI : (1 : GateSemantics.UnaryMatrix) ∈ W := by
      rw [← projectors_recover_identity]
      exact W.add_mem (hP 0) (hP 1)
    have hX : pauliX ∈ W := by
      rw [← projectors_recover_X]
      exact W.sub_mem (W.add_mem (hP 0) (hP 1)) (W.smul_mem 2 (hP 2))
    have hZ : pauliZ ∈ W := by
      rw [← projectors_recover_Z]
      exact W.sub_mem (hP 1) (hP 0)
    apply Submodule.span_le.mpr
    intro M hM
    rcases hM with rfl | rfl | rfl
    · exact hI
    · exact hX
    · exact hZ

/-- Literal local rank-one density contraction with an identity reinserted
on the removed wire. For product densities these maps compose to physical
product-state compressions on all removed sites. -/
def projectorWirePin {n : ℕ} (i : Fin n) (A : QubitMatrix n) :
    GateSemantics.UnaryMatrix →ₗ[ℂ] QubitMatrix n where
  toFun P y x := if y i = x i then ∑ b : Bit, ∑ c : Bit,
    P b c * A (Function.update y i c) (Function.update x i b) else 0
  map_add' P Q := by
    ext y x
    simp only [Matrix.add_apply]
    split_ifs <;> simp [add_mul, Finset.sum_add_distrib]
  map_smul' c P := by
    ext y x
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [Finset.mul_sum, mul_assoc, mul_add]

theorem wireSlice_eq_projectorPairing {n : ℕ} (i : Fin n) (A : QubitMatrix n) (a : Fin 4) :
    wireSlice i a A = (1/2 : ℂ) • projectorWirePin i A (PauliSamplingCoordinates.unaryPauli a) := by
  ext y x
  simp only [wireSlice, projectorWirePin, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The X coefficient slice is an explicit real combination of the three
actual real-projector compressions. -/
theorem wireSliceX_real_projectors {n : ℕ} (i : Fin n) (A : QubitMatrix n) :
    wireSlice i 1 A = (1/2 : ℂ) •
      (projectorWirePin i A (realProjectorFamily 0) +
        projectorWirePin i A (realProjectorFamily 1) -
        (2 : ℂ) • projectorWirePin i A (realProjectorFamily 2)) := by
  rw [wireSlice_eq_projectorPairing]
  change (1/2 : ℂ) • projectorWirePin i A pauliX = _
  rw [← projectors_recover_X, map_sub, map_add, map_smul]

theorem wireSliceZ_real_projectors {n : ℕ} (i : Fin n) (A : QubitMatrix n) :
    wireSlice i 3 A = (1/2 : ℂ) •
      (projectorWirePin i A (realProjectorFamily 1) -
        projectorWirePin i A (realProjectorFamily 0)) := by
  rw [wireSlice_eq_projectorPairing]
  change (1/2 : ℂ) • projectorWirePin i A pauliZ = _
  rw [← projectors_recover_Z, map_sub]

end
end AdditiveDichotomyRebuild.EquatorialRealProjectors
