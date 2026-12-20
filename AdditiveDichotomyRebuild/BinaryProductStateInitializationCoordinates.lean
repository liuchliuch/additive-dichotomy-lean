import AdditiveDichotomyRebuild.BinaryProductStateInitialization
import AdditiveDichotomyRebuild.BinaryProductGateUpdateCoordinates
import AdditiveDichotomyRebuild.ProductSimulationError

/-! Dependent-width coordinates connecting the actual initializer to the
tracked product-state simulation and its computational-basis input. -/
namespace AdditiveDichotomyRebuild.BinaryProductStateInitialization

open GateSemantics ComputationalBitModel
open BinaryUnaryFixedPrecisionUpdate (VectorData vectorCodec vectorValue)
open BinaryProductGateUpdate (arrayCode)
open ProductStateCircuitPropagation (basisInput)
open ProductSimulationError (unaryHilbert)
open BinaryNaturalPower (pack)

def initialNumerators {S : Signature} (i : Instance S) (m : ℕ) : Fin i.width → VectorData :=
  fun j => basisData m (i.val.2.1[j.val]'(by
    have hx := i.property.1
    have hj := j.isLt
    change j.val < i.val.1 at hj
    omega))

theorem initialNumerators_codes {S : Signature} (i : Instance S) (m : ℕ) :
    List.ofFn (fun j => vectorCodec.put (initialNumerators i m j)) =
      i.val.2.1.map (fun b => vectorCodec.put (basisData m b)) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map]
    exact i.property.1.symm
  · intro j hj hj'
    simp only [List.getElem_ofFn, List.getElem_map, initialNumerators]

theorem initializeInstance_arrayCode {S : Signature} (clock : Binary) (i : Instance S) :
    initializeInstance (pack clock (encodeInstance i)) = arrayCode (initialNumerators i clock.length) := by
  rw [initializeInstance_encoded, arrayCode, initialNumerators_codes]

theorem basisData_vector (m : ℕ) (b : Bool) :
    vectorValue (basisData m b) (m + 2) =
      unaryHilbert (fun k : Bit => if k = (if b then 1 else 0) then 1 else 0) := by
  ext k
  fin_cases k
  · change vectorValue (basisData m b) (m + 2) 0 =
      (if (0 : Bit) = (if b then 1 else 0) then 1 else 0)
    rw [basisData_zero_coordinate]
    cases b <;> rfl
  · change vectorValue (basisData m b) (m + 2) 1 =
      (if (1 : Bit) = (if b then 1 else 0) then 1 else 0)
    rw [basisData_one_coordinate]
    cases b <;> rfl

theorem initialNumerators_vector {S : Signature} (i : Instance S) (m : ℕ) (j : Fin i.width) :
    vectorValue (initialNumerators i m j) (m + 2) = unaryHilbert ((basisInput i.input).unary j) := by
  rw [initialNumerators, basisData_vector]
  rfl

end AdditiveDichotomyRebuild.BinaryProductStateInitialization
