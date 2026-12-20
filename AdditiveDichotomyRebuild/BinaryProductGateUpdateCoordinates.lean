import AdditiveDichotomyRebuild.BinaryFramedArray
import AdditiveDichotomyRebuild.BinaryNativeApplicationParser
import AdditiveDichotomyRebuild.BinaryUnaryFixedPrecisionUpdate
import AdditiveDichotomyRebuild.ProductStateCircuitPropagation

/-! Actual framed arrays and native-application coordinates for the
product-state gate machine. Array items are canonical unary numerator pairs;
there is no list-count field in an array stream. -/
namespace AdditiveDichotomyRebuild.BinaryProductGateUpdate

open GateSemantics ComputationalBitModel Computability
open BinaryUnaryFixedPrecisionUpdate BinaryFramedListFold BinaryFramedArray
open BinaryNativeApplicationParser BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The exact stream format used by the product-state machine. -/
def arrayCode {n : ℕ} (v : Fin n → VectorData) : Binary :=
  stream (List.ofFn (fun i => vectorCodec.put (v i)))

theorem readStream_arrayCode {n : ℕ} (v : Fin n → VectorData) (i : Fin n) :
    readStream (pack (arrayCode v) (encodeNat i.val)) = vectorCodec.put (v i) := by
  rw [arrayCode,readStream_encoded]
  simp [i.isLt]

theorem ofFn_set {α : Type*} {n : ℕ} (v : Fin n → α) (i : Fin n) (a : α) :
    (List.ofFn v).set i.val a = List.ofFn (Function.update v i a) := by
  classical
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp only [List.getElem_set,List.getElem_ofFn]
    by_cases h : i.val = j
    · subst j
      simp
    · have hh : (⟨j,by simpa using hk⟩ : Fin n) ≠ i := by
        intro he
        exact h (congrArg Fin.val he).symm
      simp [h,Function.update_of_ne hh]

theorem writeStream_arrayCode {n : ℕ} (v : Fin n → VectorData) (i : Fin n)
    (a : VectorData) :
    writeStream (pack (arrayCode v) (pack (encodeNat i.val) (vectorCodec.put a))) =
      arrayCode (Function.update v i a) := by
  rw [arrayCode,writeStream_encoded,ofFn_set]
  congr 1
  apply congrArg List.ofFn
  funext j
  by_cases h : j=i
  · subst j; simp
  · simp [Function.update_of_ne h]

/-- Serialize the actual ordered placement, without losing its port order. -/
def applicationData {G : GateLibrary} {n : ℕ} (a : GateApplication G n) : RawApplication :=
  (a.gate.val,List.ofFn (fun i => (a.placement i).val))

theorem applicationData_toNative {G : GateLibrary} {n : ℕ} (a : RawApplication)
    (ha : a.Valid (nativeSignature G) n) : applicationData (a.toNative ha) = a := by
  apply Prod.ext
  · rfl
  · apply List.ext_getElem
    · simp only [applicationData,List.length_ofFn]
      exact ha.choose_spec.1.symm
    · intro i hi hi'
      simp only [applicationData,List.getElem_ofFn,RawApplication.toNative,
        RawApplication.placement]
      rfl

/-- Raw request fields are always total, even for malformed requests. -/
def clockField (bits : Binary) : Binary := firstPayload bits
def arrayField (bits : Binary) : Binary := firstPayload (secondPayload bits)
def applicationField (bits : Binary) : Binary := secondPayload (secondPayload bits)
def gatePayload (bits : Binary) : Binary := firstPayload (applicationField bits)
def portPayload (i : ℕ) (bits : Binary) : Binary :=
  firstPayload (skipBlocks (i+2) (applicationField bits))

def request (clock array appCode : Binary) : Binary := pack clock (pack array appCode)

@[simp] theorem clockField_request (clock array app : Binary) :
    clockField (request clock array app) = clock := by simp [clockField,request]
@[simp] theorem arrayField_request (clock array app : Binary) :
    arrayField (request clock array app) = array := by simp [arrayField,request]
@[simp] theorem applicationField_request (clock array app : Binary) :
    applicationField (request clock array app) = app := by simp [applicationField,request]

theorem bitPolyTime_clockField : BitPolyTime clockField := bitPolyTime_firstPayload
theorem bitPolyTime_arrayField : BitPolyTime arrayField :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_applicationField : BitPolyTime applicationField :=
  bitPolyTime_secondPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_gatePayload : BitPolyTime gatePayload :=
  bitPolyTime_firstPayload.comp bitPolyTime_applicationField
theorem bitPolyTime_portPayload (i : ℕ) : BitPolyTime (portPayload i) :=
  bitPolyTime_firstPayload.comp ((bitPolyTime_skipBlocks (i+2)).comp bitPolyTime_applicationField)

theorem skipBlocks_stream_drop (items : List Binary) (k : ℕ) :
    skipBlocks k (stream items) = stream (items.drop k) := by
  induction k generalizing items with
  | zero => rfl
  | succ k ih =>
    cases items with
    | nil => simpa [skipBlocks,stream] using ih []
    | cons item items => simpa [skipBlocks,stream_cons] using ih items

theorem firstPayload_skipBlocks_stream (items : List Binary) (k : ℕ) :
    firstPayload (skipBlocks k (stream items)) = (items[k]?).getD [] := by
  rw [skipBlocks_stream_drop]
  cases he : items.drop k with
  | nil =>
    have hn : items[k]? = none := by
      rw [← List.head?_drop,he]
      rfl
    simp [stream,hn,firstPayload,readBlock]
  | cons a rest =>
    have hn : items[k]? = some a := by
      rw [← List.head?_drop,he]
      rfl
    simp [stream_cons,hn]

theorem portPayload_encoded {G : GateLibrary} {n : ℕ} (a : GateApplication G n)
    (i : Fin (G.arity a.gate)) (clock array : Binary) :
    portPayload i.val (request clock array (rawApplicationCodec.put (applicationData a))) =
      encodeNat (a.placement i).val := by
  rw [portPayload,applicationField_request,rawApplicationCodec_put_stream]
  simp only [applicationPayloads,applicationData,List.flatMap_cons,
    skipBlocks,afterFirstBlock_block_append]
  change firstPayload (skipBlocks i.val
    (stream ((List.ofFn (fun j => (a.placement j).val)).map encodeNat))) = _
  rw [firstPayload_skipBlocks_stream]
  simp [i.isLt]

theorem gatePayload_encoded {G : GateLibrary} {n : ℕ} (a : GateApplication G n)
    (clock array : Binary) :
    decodeNat (gatePayload (request clock array (rawApplicationCodec.put (applicationData a)))) =
      a.gate.val := by
  simp only [gatePayload,applicationField_request]
  simpa only [List.append_nil,applicationData] using encoded_gate_index (applicationData a) []

/-- Simultaneous replacement values are supplied from the original state.
The recursion only performs the writes, with no later reads of its accumulator. -/
def putPorts {α : Type*} {k n : ℕ} (p : Placement k n) (values : Fin k → α) :
    List (Fin k) → (Fin n → α) → (Fin n → α)
  | [], v => v
  | i :: rest, v => Function.update (putPorts p values rest v) (p i) (values i)

theorem putPorts_mem {α : Type*} {k n : ℕ} (p : Placement k n) (values : Fin k → α)
    (ports : List (Fin k)) (v : Fin n → α) (i : Fin k) (hi : i ∈ ports) :
    putPorts p values ports v (p i) = values i := by
  classical
  induction ports with
  | nil => simp at hi
  | cons j rest ih =>
    by_cases h : i=j
    · subst j; simp [putPorts]
    · simp only [List.mem_cons,h,false_or] at hi
      simp only [putPorts,Function.update_of_ne (p.injective.ne h)]
      exact ih hi

theorem putPorts_off {α : Type*} {k n : ℕ} (p : Placement k n) (values : Fin k → α)
    (ports : List (Fin k)) (v : Fin n → α) (j : Fin n) (hj : j ∉ Set.range p) :
    putPorts p values ports v j = v j := by
  classical
  induction ports with
  | nil => rfl
  | cons i rest ih =>
    have hji : j ≠ p i := fun he => hj ⟨i,he.symm⟩
    simpa only [putPorts,Function.update_of_ne hji] using ih

end
end AdditiveDichotomyRebuild.BinaryProductGateUpdate
