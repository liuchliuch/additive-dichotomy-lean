import AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuitBits
import AdditiveDichotomyRebuild.FiniteLocalPauliCircuitSemantics

/-! Native Clifford predicates compile the actual finite local four-label
tables. The global Pauli permutation is obtained by the real chronological
machine; no global circuit table is a runtime input. -/
namespace AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuit
open GateSemantics PauliSamplingCoordinates CliffordCircuitEstimator
open BinaryProductGateUpdate (putPorts_mem putPorts_off)
open ComputationalBitModel
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem step_eq_placedLabelPerm {G : GateLibrary}
    (π : ∀ g, Equiv.Perm (Label (G.arity g))) {n : ℕ} (a : GateApplication G n) (v : Label n) :
    step π a v = FiniteLocalPauliCircuitSemantics.placedLabelPerm a.placement (π a.gate) v := by
  funext j
  by_cases hj : j ∈ Set.range a.placement
  · obtain ⟨i,rfl⟩ := hj
    rw [step,putPorts_mem _ _ _ _ i (by simp),FiniteLocalPauliCircuitSemantics.placedLabelPerm_on]
    rfl
  · rw [step,putPorts_off _ _ _ _ _ hj,FiniteLocalPauliCircuitSemantics.placedLabelPerm_off _ _ _ _ hj]

def nativePerms (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (g : Fin G.size) : Equiv.Perm (Label (G.arity g)) :=
  signedPermutation (inFrame V (G.matrix g)) (h g)

theorem propagate_nativePerms_local (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (v : Label n) :
    propagate (nativePerms G V h) c v =
      FiniteLocalPauliCircuitSemantics.localCircuitPermutation V h c v := by
  induction c generalizing v with
  | nil => rfl
  | cons a c ih =>
    rw [propagate,ih,step_eq_placedLabelPerm]
    rfl

theorem propagate_nativePerms (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (v : Label n) :
    propagate (nativePerms G V h) c v = circuitPermutation V h c v := by
  rw [propagate_nativePerms_local,FiniteLocalPauliCircuitSemantics.localCircuitPermutation_eq]

theorem placedLabelPerm_symm {k n : ℕ} (p : Placement k n) (π : Equiv.Perm (Label k)) :
    FiniteLocalPauliCircuitSemantics.placedLabelPerm p π.symm =
      (FiniteLocalPauliCircuitSemantics.placedLabelPerm p π).symm := by
  rfl

theorem propagate_reverse_nativePerms_local (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (v : Label n) :
    propagate (fun g => (nativePerms G V h g).symm) c.reverse v =
      (FiniteLocalPauliCircuitSemantics.localCircuitPermutation V h c).symm v := by
  induction c generalizing v with
  | nil => rfl
  | cons a c ih =>
    rw [List.reverse_cons,propagate_append,ih]
    simp only [propagate,step_eq_placedLabelPerm,placedLabelPerm_symm]
    rfl

theorem propagate_reverse_nativePerms (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (v : Label n) :
    propagate (fun g => (nativePerms G V h g).symm) c.reverse v =
      (circuitPermutation V h c).symm v := by
  rw [propagate_reverse_nativePerms_local,FiniteLocalPauliCircuitSemantics.localCircuitPermutation_eq]

theorem bitOutput_native_forward (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (i : Instance (nativeSignature G)) (v : Label i.width) :
    bitOutput G (nativePerms G V h) false (circuitRequest (encodeInstance i) (tupleCode v)) =
      tupleCode (circuitPermutation V h i.circuit v) := by
  rw [bitOutput_forward_encoded,propagate_nativePerms]

theorem bitOutput_native_reverse (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (i : Instance (nativeSignature G)) (v : Label i.width) :
    bitOutput G (nativePerms G V h) true (circuitRequest (encodeInstance i) (tupleCode v)) =
      tupleCode ((circuitPermutation V h i.circuit).symm v) := by
  rw [bitOutput_reverse_encoded,propagate_reverse_nativePerms]

end
end AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuit
