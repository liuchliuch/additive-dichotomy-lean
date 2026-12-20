import AdditiveDichotomyRebuild.BinaryProductGateUpdateNumerators
import AdditiveDichotomyRebuild.BinaryAlgebraicUnaryUpdate
import AdditiveDichotomyRebuild.BinaryAlgebraicTableLookup

/-! Actual polynomial-time native product-gate updates on raw bitstrings.
The request is `pack clock (pack array appCode)`. Gate indices select a
fixed finite dispatch table; each branch contains only its fixed number of
port updates. Every input vector is read from the original array, while
writes accumulate separately, so arbitrary permutation cycles are handled. -/
namespace AdditiveDichotomyRebuild.BinaryProductGateUpdate

open GateSemantics ComputationalBitModel Computability
open BinaryUnaryFixedPrecisionUpdate BinaryFramedArray BinaryConditionalMachine
open BinaryNativeApplicationParser ProductStateCircuitPropagation
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Read from the immutable input array, never the partially written result. -/
def oldVector (G : GateLibrary) (hG : SatisfiesProductCondition G)
    (g : Fin G.size) (i : Fin (G.arity g)) (bits : Binary) : Binary :=
  readStream (pack (arrayField bits)
    (portPayload ((gateData G hG g).permutation.symm i).val bits))

/-- Four actual algebraic entry-approximation machines and the genuine
fixed-precision unary arithmetic machine produce the new numerator pair. -/
def updatedVector (G : GateLibrary) (hG : SatisfiesProductCondition G)
    (g : Fin G.size) (i : Fin (G.arity g)) (bits : Binary) : Binary :=
  BinaryAlgebraicUnaryUpdate.output ((gateData G hG g).frames i)
    ((gateData G hG g).frames_algebraic i)
    (pack (clockField bits) (oldVector G hG g i bits))

/-- Compile the fixed list of output ports into a finite composition of
actual read/update/write machines. The original request is retained by each
branch; only the first argument of `writeStream` is the accumulated array. -/
def writePorts (G : GateLibrary) (hG : SatisfiesProductCondition G)
    (g : Fin G.size) : List (Fin (G.arity g)) → Binary → Binary
  | [], bits => arrayField bits
  | i :: rest, bits => writeStream
      (pack (writePorts G hG g rest bits)
        (pack (portPayload i.val bits) (updatedVector G hG g i bits)))

def gateBranch (G : GateLibrary) (hG : SatisfiesProductCondition G) (g : Fin G.size) :
    Binary → Binary := writePorts G hG g (List.finRange (G.arity g))

def branches (G : GateLibrary) (hG : SatisfiesProductCondition G) :
    List (ℕ × (Binary → Binary)) :=
  List.ofFn (fun g : Fin G.size => (g.val,gateBranch G hG g))

/-- Invalid gate keys leave the decoded old-array payload unchanged.
All other malformed fields use the already certified total parser/arithmetic
behavior; no decoded natural controls the fixed branch length. -/
def output (G : GateLibrary) (hG : SatisfiesProductCondition G) : Binary → Binary :=
  dispatchNatural gatePayload arrayField (branches G hG)

theorem bitPolyTime_oldVector (G : GateLibrary) (hG : SatisfiesProductCondition G)
    (g : Fin G.size) (i : Fin (G.arity g)) : BitPolyTime (oldVector G hG g i) := by
  have h := bitPolyTime_readStream.comp (bitPolyTime_arrayField.pair
    (bitPolyTime_portPayload ((gateData G hG g).permutation.symm i).val))
  unfold oldVector
  simpa only [Function.comp_def,pack,binaryCodec] using h

theorem bitPolyTime_updatedVector (G : GateLibrary) (hG : SatisfiesProductCondition G)
    (g : Fin G.size) (i : Fin (G.arity g)) : BitPolyTime (updatedVector G hG g i) := by
  have h := (BinaryAlgebraicUnaryUpdate.bitPolyTime_output ((gateData G hG g).frames i)
    ((gateData G hG g).frames_algebraic i)).comp
      (bitPolyTime_clockField.pair (bitPolyTime_oldVector G hG g i))
  unfold updatedVector
  simpa only [Function.comp_def,pack,binaryCodec] using h

theorem bitPolyTime_writePorts (G : GateLibrary) (hG : SatisfiesProductCondition G)
    (g : Fin G.size) (ports : List (Fin (G.arity g))) :
    BitPolyTime (writePorts G hG g ports) := by
  induction ports with
  | nil => exact bitPolyTime_arrayField
  | cons i rest ih =>
    have h := bitPolyTime_writeStream.comp
      (ih.pair ((bitPolyTime_portPayload i.val).pair (bitPolyTime_updatedVector G hG g i)))
    simpa only [writePorts,Function.comp_def,pack,binaryCodec] using h

theorem bitPolyTime_gateBranch (G : GateLibrary) (hG : SatisfiesProductCondition G)
    (g : Fin G.size) : BitPolyTime (gateBranch G hG g) := bitPolyTime_writePorts G hG g _

/-- Polynomial runtime for every raw input, without validity, runtime, or
intermediate-size assumptions on the request. Constants depend only on G. -/
theorem bitPolyTime_output (G : GateLibrary) (hG : SatisfiesProductCondition G) :
    BitPolyTime (output G hG) := by
  apply bitPolyTime_dispatchNatural bitPolyTime_gatePayload bitPolyTime_arrayField
  intro entry he
  obtain ⟨g,rfl⟩ := List.mem_ofFn.mp he
  exact bitPolyTime_gateBranch G hG g

theorem output_select (G : GateLibrary) (hG : SatisfiesProductCondition G)
    (bits : Binary) (g : Fin G.size) (hg : decodeNat (gatePayload bits) = g.val) :
    output G hG bits = gateBranch G hG g bits := by
  apply BinaryAlgebraicTableLookup.dispatchNatural_eq_of_mem
    gatePayload arrayField (branches G hG) _ g.val (gateBranch G hG g) _ bits hg
  · simp only [branches,List.map_ofFn,Function.comp_def]
    exact List.nodup_ofFn_ofInjective Fin.val_injective
  · exact List.mem_ofFn.mpr ⟨g,rfl⟩

theorem oldVector_on_encoded (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (a : GateApplication G n) (i : Fin (G.arity a.gate))
    (clock : Binary) (v : Fin n → VectorData) :
    oldVector G hG a.gate i
      (request clock (arrayCode v) (rawApplicationCodec.put (applicationData a))) =
      vectorCodec.put (v (a.placement ((gateData G hG a.gate).permutation.symm i))) := by
  rw [oldVector,arrayField_request,portPayload_encoded,readStream_arrayCode]

theorem updatedVector_on_encoded (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (a : GateApplication G n) (i : Fin (G.arity a.gate))
    (clock : Binary) (v : Fin n → VectorData) :
    updatedVector G hG a.gate i
      (request clock (arrayCode v) (rawApplicationCodec.put (applicationData a))) =
      vectorCodec.put (localNumerators G hG a clock.length v i) := by
  rw [updatedVector,clockField_request,oldVector_on_encoded,BinaryAlgebraicUnaryUpdate.output_on_pack]
  rfl

theorem writePorts_on_encoded (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (a : GateApplication G n) (ports : List (Fin (G.arity a.gate)))
    (clock : Binary) (v : Fin n → VectorData) :
    writePorts G hG a.gate ports
      (request clock (arrayCode v) (rawApplicationCodec.put (applicationData a))) =
      arrayCode (putPorts a.placement (localNumerators G hG a clock.length v) ports v) := by
  induction ports with
  | nil => exact arrayField_request _ _ _
  | cons i rest ih =>
    rw [writePorts,ih,portPayload_encoded,updatedVector_on_encoded,writeStream_arrayCode]
    rfl

/-- Exact canonical-array semantics for an actual ordered native placement.
All products use the same common numerator exponent `clock.length + 2`. -/
theorem output_on_encoded (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (a : GateApplication G n) (clock : Binary) (v : Fin n → VectorData) :
    output G hG (request clock (arrayCode v) (rawApplicationCodec.put (applicationData a))) =
      arrayCode (numeratorStep G hG a clock.length v) := by
  rw [output_select G hG _ a.gate (gatePayload_encoded a clock (arrayCode v))]
  exact writePorts_on_encoded G hG a _ clock v

/-- The original raw application codec and original syntactic validity
predicate suffice; callers do not provide a re-encoding or update certificate. -/
theorem output_on_validRaw (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (a : RawApplication) (ha : a.Valid (nativeSignature G) n)
    (clock : Binary) (v : Fin n → VectorData) :
    output G hG (request clock (arrayCode v) (rawApplicationCodec.put a)) =
      arrayCode (numeratorStep G hG (a.toNative ha) clock.length v) := by
  have h := output_on_encoded G hG (a.toNative ha) clock v
  rw [applicationData_toNative] at h
  exact h

end
end AdditiveDichotomyRebuild.BinaryProductGateUpdate
