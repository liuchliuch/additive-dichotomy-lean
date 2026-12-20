import AdditiveDichotomyRebuild.ProductPreserverAlgebraicFactors
import AdditiveDichotomyRebuild.GenericPlacementFrame

/-! Exact tensor-state coordinates for arbitrary ordered gate placements.
Occupied ports are replaced in their native order; every off-wire retains
its original unary vector. All sums below are the literal matrix action. -/
namespace AdditiveDichotomyRebuild.ProductStateCircuitPropagation

open GateSemantics PortTensorFactorization ProjectiveTower
open MonomialCircuitEstimator TensorFrameReflection LocalAdjointProductRigidity
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Replace precisely the selected ordered ports, leaving all other wires alone. -/
def replaceUnary {k n : ℕ} (p : Placement k n)
    (v : Fin n → UnaryState) (w : Fin k → UnaryState) : Fin n → UnaryState :=
  fun j => Sum.elim w (fun q : OffWire p => v q.1) ((placementWireEquiv p).symm j)

@[simp] theorem replaceUnary_port {k n : ℕ} (p : Placement k n)
    (v : Fin n → UnaryState) (w : Fin k → UnaryState) (i : Fin k) :
    replaceUnary p v w (p i) = w i := by
  change Sum.elim w (fun q : OffWire p => v q.1)
    ((placementWireEquiv p).symm ((placementWireEquiv p) (Sum.inl i))) = w i
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem replaceUnary_off {k n : ℕ} (p : Placement k n)
    (v : Fin n → UnaryState) (w : Fin k → UnaryState) (j : Fin n)
    (hj : j ∉ Set.range p) : replaceUnary p v w j = v j := by
  change Sum.elim w (fun q : OffWire p => v q.1)
    ((placementWireEquiv p).symm ((placementWireEquiv p) (Sum.inr ⟨j,hj⟩))) = v j
  rw [Equiv.symm_apply_apply]
  rfl

/-- Split a heterogeneous tensor across the selected ports and their complement. -/
theorem tensorState_placement_split {k n : ℕ} (p : Placement k n)
    (v : Fin n → UnaryState) (y : Bits n) :
    tensorState v y = tensorState (fun i => v (p i)) (restrict p y) *
      ∏ j : OffWire p, v j.1 (y j.1) := by
  calc
    tensorState v y = ∏ q : Fin k ⊕ OffWire p,
        v (placementWireEquiv p q) (y (placementWireEquiv p q)) :=
      (prod_equiv (placementWireEquiv p) (fun j => v j (y j))).symm
    _ = _ := by rw [Fintype.prod_sum_type]; rfl

@[simp] theorem tensorState_replaceUnary {k n : ℕ} (p : Placement k n)
    (v : Fin n → UnaryState) (w : Fin k → UnaryState) (y : Bits n) :
    tensorState (replaceUnary p v w) y = tensorState w (restrict p y) *
      ∏ j : OffWire p, v j.1 (y j.1) := by
  rw [tensorState_placement_split p]
  simp only [replaceUnary_port]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [replaceUnary_off p v w j.1 j.2]

/-- The unused-wire Kronecker deltas collapse the full-register matrix sum
exactly to the native local action, without a dimension factor. -/
theorem applyMatrix_place_tensor {k n : ℕ} (p : Placement k n)
    (U : QubitMatrix k) (v : Fin n → UnaryState) (y : Bits n) :
    applyMatrix (place p U) (tensorState v) y =
      applyMatrix U (tensorState (fun i => v (p i))) (restrict p y) *
        ∏ j : OffWire p, v j.1 (y j.1) := by
  classical
  calc
    applyMatrix (place p U) (tensorState v) y =
        ∑ z : Bits n, if AgreeOff p z y then
          U (restrict p y) (restrict p z) *
            (tensorState (fun i => v (p i)) (restrict p z) *
              ∏ j : OffWire p, v j.1 (y j.1)) else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : AgreeOff p z y
      · rw [place,ite_eq_left hz.symm,ite_eq_left hz,tensorState_placement_split p]
        congr 2
        apply Finset.prod_congr rfl
        intro j _
        rw [hz j.1 j.2]
      · have hy : ¬ AgreeOff p y z := fun h => hz h.symm
        simp only [place,ite_eq_right hy,ite_eq_right hz,zero_mul]
    _ = ∑ z : Bits k, U (restrict p y) z *
        (tensorState (fun i => v (p i)) z *
          ∏ j : OffWire p, v j.1 (y j.1)) :=
      sum_agreeOff p y (fun z => U (restrict p y) z *
        (tensorState (fun i => v (p i)) z * ∏ j : OffWire p, v j.1 (y j.1)))
    _ = _ := by simp only [applyMatrix,Finset.sum_mul,mul_assoc]

/-- Physical permutation moves the original unary state at σ⁻¹(i) to i. -/
theorem applyMatrix_permutation_tensor {k : ℕ} (σ : Equiv.Perm (Fin k))
    (v : Fin k → UnaryState) :
    applyMatrix (physicalPermutation σ) (tensorState v) =
      tensorState (fun i => v (σ.symm i)) := by
  funext y
  rw [applyMatrix_physicalPermutation]
  change (∏ i, v i (y (σ i))) = ∏ i, v (σ.symm i) (y i)
  simpa only [Equiv.symm_apply_apply] using
    prod_equiv σ (fun i => v (σ.symm i) (y i))

theorem applyMatrix_phase_matrix {k : ℕ} (c : ℂ) (U : QubitMatrix k)
    (ψ : State k) : applyMatrix (c • U) ψ = c • applyMatrix U ψ := by
  funext y
  simp only [applyMatrix,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum,mul_assoc]

/-- Exact local update for the proved unitary-factor/permutation form. -/
theorem applyMatrix_place_decomposition {k n : ℕ} (p : Placement k n)
    (σ : Equiv.Perm (Fin k)) (V : Fin k → UnaryFrame) (c : ℂ)
    (v : Fin n → UnaryState) :
    applyMatrix (place p (c •
      (tensorFactors (fun i => (V i).matrix) * physicalPermutation σ)))
      (tensorState v) =
      c • tensorState (replaceUnary p v
        (fun i => (V i).matrix.mulVec (v (p (σ.symm i))))) := by
  funext y
  rw [applyMatrix_place_tensor,applyMatrix_phase_matrix,applyMatrix_mul,
    applyMatrix_permutation_tensor,applyMatrix_tensorFactors]
  simp only [Pi.smul_apply,smul_eq_mul,tensorState_replaceUnary,mul_assoc]

end
end AdditiveDichotomyRebuild.ProductStateCircuitPropagation
