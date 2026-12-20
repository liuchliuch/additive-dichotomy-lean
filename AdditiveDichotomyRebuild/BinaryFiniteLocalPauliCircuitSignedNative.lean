import AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuitNative
import AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuitSigned

/-! The exact sign of the actual native Clifford Pauli propagation.
Signs are internally compiled from the native signed normalizer action;
the output is the old whole-circuit Pauli permutation together with its
literal sign, represented by one Boolean. -/
namespace AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuit
open GateSemantics PauliSamplingCoordinates CliffordCircuitEstimator
open ComputationalBitModel
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def signValue (negative : Bool) : ℂ := if negative then -1 else 1

@[simp] theorem signValue_xor (a b : Bool) :
    signValue (Bool.xor a b) = signValue a * signValue b := by
  cases a <;> cases b <;> norm_num [signValue]

@[simp] theorem decide_signValue_neg (a : Bool) : decide (signValue a = -1) = a := by
  cases a <;> norm_num [signValue]

def nativeSigns (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (g : Fin G.size) (v : Label (G.arity g)) : Bool :=
  decide (signedPhase (inFrame V (G.matrix g)) (h g) v = -1)

theorem nativeSigns_value (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (g : Fin G.size) (v : Label (G.arity g)) :
    signValue (nativeSigns G V h g v) = signedPhase (inFrame V (G.matrix g)) (h g) v := by
  rcases imageSign_cases (inFrame V (G.matrix g)) (h g) v with he | he <;>
    norm_num [nativeSigns,signValue,signedPhase,he]

theorem signedPropagate_fst {G : GateLibrary} (π : ∀ g, Equiv.Perm (Label (G.arity g)))
    (ε : ∀ g, Label (G.arity g) → Bool) {n : ℕ} (c : Circuit G n) (v : Label n × Bool) :
    (signedPropagate π ε c v).1 = propagate π c v.1 := by
  induction c generalizing v with
  | nil => rfl
  | cons a c ih => exact ih (signedStep π ε a v)

theorem signedPropagate_native_fst (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    {n : ℕ} (c : Circuit G n) (v : Label n × Bool) :
    (signedPropagate (nativePerms G V h) (nativeSigns G V h) c v).1 =
      circuitPermutation V h c v.1 := by
  rw [signedPropagate_fst,propagate_nativePerms]

theorem signedPropagate_native_phase_local (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (v : Label n × Bool) :
    signValue (signedPropagate (nativePerms G V h) (nativeSigns G V h) c v).2 =
      signValue v.2 * FiniteLocalPauliCircuitSemantics.localCircuitPhase V h c v.1 := by
  induction c generalizing v with
  | nil => simp [signedPropagate,FiniteLocalPauliCircuitSemantics.localCircuitPhase]
  | cons a c ih =>
    rw [signedPropagate,ih]
    simp only [signedStep,signValue_xor,nativeSigns_value,step_eq_placedLabelPerm,
      FiniteLocalPauliCircuitSemantics.localCircuitPhase,
      FiniteLocalPauliCircuitSemantics.applicationPhase,
      FiniteLocalPauliCircuitSemantics.applicationPermutation,nativePerms]
    change signValue v.2 *
      signedPhase (inFrame V (G.matrix a.gate)) (h a.gate) (fun i => v.1 (a.placement i)) *
      FiniteLocalPauliCircuitSemantics.localCircuitPhase V h c
        (FiniteLocalPauliCircuitSemantics.applicationPermutation V h a v.1) =
      signValue v.2 *
        (FiniteLocalPauliCircuitSemantics.localCircuitPhase V h c
          (FiniteLocalPauliCircuitSemantics.applicationPermutation V h a v.1) *
          signedPhase (inFrame V (G.matrix a.gate)) (h a.gate) (fun i => v.1 (a.placement i)))
    ring

theorem signedPropagate_native_phase (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (v : Label n) :
    signValue (signedPropagate (nativePerms G V h) (nativeSigns G V h) c (v,false)).2 =
      circuitPhase V h c v := by
  rw [signedPropagate_native_phase_local,FiniteLocalPauliCircuitSemantics.localCircuitPhase_eq]
  simp [signValue]

theorem signedPropagate_native_flag (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (v : Label n) :
    (signedPropagate (nativePerms G V h) (nativeSigns G V h) c (v,false)).2 =
      decide (circuitPhase V h c v = -1) := by
  rw [← signedPropagate_native_phase]
  exact (decide_signValue_neg _).symm

def signedOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V) :
    ComputationalBitModel.Binary → ComputationalBitModel.Binary :=
  signedBitOutput G (nativePerms G V h) (nativeSigns G V h) false

theorem bitPolyTime_signedOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V) :
    BitPolyTime (signedOutput G V h) := bitPolyTime_signedBitOutput G _ _ false

/-- The original encoded native instance goes to its exact global signed
Pauli action. Neither a whole-circuit normalizer nor its table is a premise. -/
theorem signedOutput_on_instance (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (i : Instance (nativeSignature G)) (v : Label i.width) :
    signedOutput G V h (circuitRequest (encodeInstance i) (tupleCode v)) =
      BinaryNaturalPower.pack (tupleCode (circuitPermutation V h i.circuit v))
        [decide (circuitPhase V h i.circuit v = -1)] := by
  unfold signedOutput
  rw [signedBitOutput_forward_encoded,signedPropagate_native_fst,signedPropagate_native_flag]

/-- The original common-frame Clifford condition supplies the actual
forward signed machine and reverse-label machine, including their native
instance semantics. All finite transition tables are chosen internally. -/
theorem satisfiesCliffordCondition_gives_pauliMachines (G : GateLibrary)
    (hG : SatisfiesCliffordCondition G) :
    ∃ (V : UnaryFrame) (h : LibraryCliffordIn G V) (forward backward : Binary → Binary),
      BitPolyTime forward ∧ BitPolyTime backward ∧
      (∀ (i : Instance (nativeSignature G)) (p : Label i.width),
        forward (circuitRequest (encodeInstance i) (tupleCode p)) =
          BinaryNaturalPower.pack (tupleCode (circuitPermutation V h i.circuit p))
            [decide (circuitPhase V h i.circuit p = -1)]) ∧
      (∀ (i : Instance (nativeSignature G)) (p : Label i.width),
        backward (circuitRequest (encodeInstance i) (tupleCode p)) =
          tupleCode ((circuitPermutation V h i.circuit).symm p)) := by
  obtain ⟨V,h⟩ := hG
  exact ⟨V,h,signedOutput G V h,bitOutput G (nativePerms G V h) true,
    bitPolyTime_signedOutput G V h,bitPolyTime_bitOutput G _ true,
    signedOutput_on_instance G V h,bitOutput_native_reverse G V h⟩

end
end AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuit
