import AdditiveDichotomyRebuild.BinaryProductGateUpdate
import AdditiveDichotomyRebuild.BinaryProductStateInitializationCoordinates
import AdditiveDichotomyRebuild.CodecSizeBounds

/-! Exact raw-instance coordinates for the product-circuit machine.
The native circuit constructed by the original validator has exactly the
original ordered raw application list, including every ordered port list. -/
namespace AdditiveDichotomyRebuild.BinaryProductCircuitInstanceCoordinates

open GateSemantics ComputationalBitModel
open BinaryProductGateUpdate (applicationData applicationData_toNative)
open BinaryNativeApplicationParser (rawApplicationCodec)

theorem circuit_applicationData {G : GateLibrary} (i : Instance (nativeSignature G)) :
    i.circuit.map applicationData = i.val.2.2.2 := by
  simp only [Instance.circuit, List.map_map, Function.comp_def]
  calc
    _ = i.val.2.2.2.attach.map Subtype.val := by
      apply List.map_congr_left
      intro a _
      exact applicationData_toNative a.val (i.property.2.2 a.val a.property)
    _ = _ := List.attach_map_subtype_val _

theorem circuit_encoded_applications {G : GateLibrary} (i : Instance (nativeSignature G)) :
    i.circuit.map (fun a => rawApplicationCodec.put (applicationData a)) =
      i.val.2.2.2.map rawApplicationCodec.put := by
  simpa only [List.map_map, Function.comp_def] using
    congrArg (fun apps => apps.map rawApplicationCodec.put) (circuit_applicationData i)

theorem circuit_length {G : GateLibrary} (i : Instance (nativeSignature G)) :
    i.circuit.length = i.val.2.2.2.length := by
  simp only [Instance.circuit, List.length_map, List.length_attach]

theorem input_length_eq_width {S : Signature} (i : Instance S) :
    i.val.2.1.length = i.width := i.property.1

theorem output_length_eq_width {S : Signature} (i : Instance S) :
    i.val.2.2.1.length = i.width := i.property.2.1

theorem width_eq_input_length {S : Signature} (i : Instance S) :
    i.width = i.val.2.1.length := (input_length_eq_width i).symm

theorem width_eq_output_length {S : Signature} (i : Instance S) :
    i.width = i.val.2.2.1.length := (output_length_eq_width i).symm

theorem circuit_length_le_decoded_length {G : GateLibrary} {i : Instance (nativeSignature G)}
    {bits : Binary} (h : decodeInstance (nativeSignature G) bits = some i) :
    i.circuit.length ≤ bits.length := by
  rw [circuit_length]
  exact gate_count_le_decoded_input_length h

theorem circuit_length_le_encoding_length {G : GateLibrary} (i : Instance (nativeSignature G)) :
    i.circuit.length ≤ (encodeInstance i).length :=
  circuit_length_le_decoded_length (decode_encode_instance i)

theorem width_le_encoding_length {S : Signature} (i : Instance S) :
    i.width ≤ (encodeInstance i).length :=
  width_le_decoded_input_length (decode_encode_instance i)

theorem input_length_le_encoding_length {S : Signature} (i : Instance S) :
    i.val.2.1.length ≤ (encodeInstance i).length := by
  rw [input_length_eq_width]
  exact width_le_encoding_length i

theorem output_length_le_encoding_length {S : Signature} (i : Instance S) :
    i.val.2.2.1.length ≤ (encodeInstance i).length := by
  rw [output_length_eq_width]
  exact width_le_encoding_length i

theorem full_endpoint_circuit_cost_le_encoding_length {G : GateLibrary}
    (i : Instance (nativeSignature G)) :
    4 + 4 * i.width + 2 * i.circuit.length ≤ (encodeInstance i).length := by
  rw [circuit_length]
  exact full_endpoint_cost_le_decoded_input_length (decode_encode_instance i)

end AdditiveDichotomyRebuild.BinaryProductCircuitInstanceCoordinates
