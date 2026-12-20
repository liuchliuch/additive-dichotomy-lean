import AdditiveDichotomyRebuild.MainDichotomySpecification
import AdditiveDichotomyRebuild.CollectiveAlgebraicFrame
import AdditiveDichotomyRebuild.PositiveNativeWordInstance

/-! The standard gates of the original quantum model, viewed as a fixed
algebraic library. The correspondence preserves the whole encoded instance,
ordered ports, chronological application order, and the literal matrices. -/
namespace AdditiveDichotomyRebuild.StandardQuantumGateLibrary

open GateSemantics ComputationalBitModel MainDichotomySpecification
open CollectiveConservation Computability
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem invSqrtTwo_algebraic : IsAlgebraic ℚ invSqrtTwo := by
  unfold invSqrtTwo
  exact ((algebraic_ofReal_iff _).2
    (algebraic_sqrt (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2) (by norm_num))).inv

theorem unaryH_algebraic (y x : Bit) : IsAlgebraic ℚ (unaryH y x) := by
  have hneg := invSqrtTwo_algebraic.neg
  fin_cases y <;> fin_cases x <;>
    first | simpa [unaryH] using invSqrtTwo_algebraic | simpa [unaryH] using hneg

theorem unaryT_algebraic (y x : Bit) : IsAlgebraic ℚ (unaryT y x) := by
  have hp : IsAlgebraic ℚ ((1 + Complex.I) * invSqrtTwo) :=
    (isAlgebraic_one.add algebraic_I).mul invSqrtTwo_algebraic
  fin_cases y <;> fin_cases x <;> simp [unaryT, hp, isAlgebraic_one, isAlgebraic_zero]

theorem pairCNOT_algebraic (y x : Bit × Bit) : IsAlgebraic ℚ (pairCNOT y x) := by
  unfold pairCNOT
  split_ifs <;> first | exact isAlgebraic_one | exact isAlgebraic_zero

theorem standardMatrix_algebraic (g : Fin 3) (y x : Bits (standardArity g)) :
    IsAlgebraic ℚ (standardMatrix g y x) := by
  fin_cases g
  · exact unaryH_algebraic (oneBitEquiv y) (oneBitEquiv x)
  · exact unaryT_algebraic (oneBitEquiv y) (oneBitEquiv x)
  · exact pairCNOT_algebraic (twoBitEquiv y) (twoBitEquiv x)

def standardLibrary : GateLibrary where
  size := 3
  arity := standardArity
  matrix := standardMatrix
  unitary := standardMatrix_isUnitary
  algebraic := standardMatrix_algebraic

@[simp] theorem nativeSignature_standardLibrary :
    nativeSignature standardLibrary = standardSignature := rfl

def asNative (q : QuantumInstance) : Instance (nativeSignature standardLibrary) := q.val

def ofNative (i : Instance (nativeSignature standardLibrary)) (hn : 0 < i.width) :
    QuantumInstance := ⟨i, hn⟩

@[simp] theorem asNative_ofNative (i : Instance (nativeSignature standardLibrary))
    (hn : 0 < i.width) : asNative (ofNative i hn) = i := rfl

@[simp] theorem ofNative_asNative (q : QuantumInstance) :
    ofNative (asNative q) q.property = q := rfl

@[simp] theorem encode_asNative (q : QuantumInstance) :
    encodeInstance (asNative q) = encodeInstance q.val := rfl

@[simp] theorem decode_asNative (q : QuantumInstance) :
    decodeInstance (nativeSignature standardLibrary) (encodeInstance q.val) = some (asNative q) :=
  decode_encode_instance (asNative q)

theorem standardApplicationMatrix_eq_native {n : ℕ} (a : RawApplication)
    (h : a.Valid standardSignature n) :
    standardApplicationMatrix a h = (a.toNative (G := standardLibrary) h).matrix := rfl

private theorem evaluate_map_eq_foldl {G : GateLibrary} {n : ℕ} {α : Type*}
    (f : α → GateApplication G n) (as : List α) (U : QubitMatrix n) :
    evaluate (as.map f) * U = as.foldl (fun V a => (f a).matrix * V) U := by
  induction as generalizing U with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.foldl_cons, evaluate_cons, mul_assoc, ih]

theorem quantumMatrix_eq_evaluate (q : QuantumInstance) :
    quantumMatrix q = evaluate (asNative q).circuit := by
  let f (a : { a // a ∈ q.val.val.2.2.2 }) : GateApplication standardLibrary q.val.width :=
    a.val.toNative (q.val.property.2.2 a.val a.property)
  have h := evaluate_map_eq_foldl f q.val.val.2.2.2.attach (1 : QubitMatrix q.val.width)
  rw [mul_one] at h
  exact h.symm

/-- Form a circuit in the original quantum model with unused complete zero
endpoints. Acceptance still starts at zero and measures output wire zero. -/
def ofCircuit {n : ℕ} (c : Circuit standardLibrary n) (hn : 0 < n) : QuantumInstance :=
  ofNative (PositiveNativeWordInstance.nativeInstance (List.replicate n false)
    (List.replicate n false) c (by simp) (by simp)) hn

@[simp] theorem ofCircuit_width {n : ℕ} (c : Circuit standardLibrary n) (hn : 0 < n) :
    (ofCircuit c hn).val.width = n := rfl

@[simp] theorem ofCircuit_circuit {n : ℕ} (c : Circuit standardLibrary n) (hn : 0 < n) :
    (asNative (ofCircuit c hn)).circuit = c :=
  PositiveNativeWordInstance.nativeInstance_circuit (List.replicate n false)
    (List.replicate n false) c (List.length_replicate) (List.length_replicate)

@[simp] theorem quantumMatrix_ofCircuit {n : ℕ} (c : Circuit standardLibrary n)
    (hn : 0 < n) : quantumMatrix (ofCircuit c hn) = evaluate c := by
  rw [quantumMatrix_eq_evaluate, ofCircuit_circuit]

theorem acceptance_ofCircuit {n : ℕ} (c : Circuit standardLibrary n) (hn : 0 < n) :
    acceptance (ofCircuit c hn) =
      ∑ y : Bits n, if y ⟨0, hn⟩ = 1 then ‖evaluate c y (fun _ => 0)‖ ^ 2 else 0 := by
  rw [acceptance, quantumMatrix_ofCircuit]
  rfl

theorem encode_ofCircuit {n : ℕ} (c : Circuit standardLibrary n) (hn : 0 < n) :
    encodeInstance (ofCircuit c hn).val =
      PositiveNativeWordInstance.instanceOutput
        (PositiveNativeWordInstance.request (encodeNat n) (List.replicate n false)
          (List.replicate n false) (PositiveNativeWordCodec.encodeCircuit c)) :=
  (PositiveNativeWordInstance.instanceOutput_encoded (List.replicate n false)
    (List.replicate n false) c (List.length_replicate) (List.length_replicate)).symm

theorem quantumSize_le_encoding (q : QuantumInstance) :
    q.val.width + q.val.val.2.2.2.length ≤ (encodeInstance q.val).length := by
  have h := BinaryProductCircuitInstanceCoordinates.full_endpoint_circuit_cost_le_encoding_length
    (asNative q)
  simp only [Instance.circuit, List.length_map, List.length_attach, encode_asNative] at h
  change 4 + 4*q.val.width + 2*q.val.val.2.2.2.length ≤ (encodeInstance q.val).length at h
  omega

/-- The explicit quantum size bound is charged to the actual classical
generator output. The two complete endpoint fields account for its width. -/
def uniformFamily (circuit : Binary → QuantumInstance)
    (uniform : BitPolyTime (fun x => encodeInstance (circuit x).val)) : UniformQuantumFamily where
  circuit := circuit
  uniform := uniform
  size := Classical.choose uniform.output_length_bound
  size_bound x := (quantumSize_le_encoding (circuit x)).trans
    (Classical.choose_spec uniform.output_length_bound x)

end
end AdditiveDichotomyRebuild.StandardQuantumGateLibrary
