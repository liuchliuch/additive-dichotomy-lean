import AdditiveDichotomyRebuild.BinaryProductGateUpdateCoordinates
import AdditiveDichotomyRebuild.BinaryAlgebraicUnaryUpdateCore

/-! The integer-valued simultaneous product-gate update computed by the
binary machine. All local products read the original full array. -/
namespace AdditiveDichotomyRebuild.BinaryProductGateUpdate

open GateSemantics ComputationalBitModel BinaryUnaryFixedPrecisionUpdate
open ProductStateCircuitPropagation BinaryAlgebraicUnaryUpdate
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Each output port uses one internally fixed algebraic unary frame and
reads its σ⁻¹ input port from the old state. -/
def localNumerators (G : GateLibrary) (hG : SatisfiesProductCondition G) {n : ℕ}
    (a : GateApplication G n) (m : ℕ) (v : Fin n → VectorData)
    (i : Fin (G.arity a.gate)) : VectorData :=
  updatedNumerators ((gateData G hG a.gate).frames i)
    ((gateData G hG a.gate).frames_algebraic i) m
    (v (a.placement ((gateData G hG a.gate).permutation.symm i)))

/-- A fixed finite list of writes realizes the simultaneous state update.
The list is program data because the gate library and its arities are fixed. -/
def numeratorStep (G : GateLibrary) (hG : SatisfiesProductCondition G) {n : ℕ}
    (a : GateApplication G n) (m : ℕ) (v : Fin n → VectorData) : Fin n → VectorData :=
  putPorts a.placement (localNumerators G hG a m v) (List.finRange (G.arity a.gate)) v

@[simp] theorem numeratorStep_port (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (a : GateApplication G n) (m : ℕ) (v : Fin n → VectorData)
    (i : Fin (G.arity a.gate)) :
    numeratorStep G hG a m v (a.placement i) =
      updatedNumerators ((gateData G hG a.gate).frames i)
        ((gateData G hG a.gate).frames_algebraic i) m
        (v (a.placement ((gateData G hG a.gate).permutation.symm i))) :=
  putPorts_mem _ _ _ _ i (List.mem_finRange i)

@[simp] theorem numeratorStep_off (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (a : GateApplication G n) (m : ℕ) (v : Fin n → VectorData)
    (j : Fin n) (hj : j ∉ Set.range a.placement) :
    numeratorStep G hG a m v j = v j := putPorts_off _ _ _ _ j hj

end
end AdditiveDichotomyRebuild.BinaryProductGateUpdate
