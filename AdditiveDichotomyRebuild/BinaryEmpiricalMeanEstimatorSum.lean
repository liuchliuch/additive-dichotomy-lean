import AdditiveDichotomyRebuild.BinaryCappedFold
import AdditiveDichotomyRebuild.BinaryIntegerPolynomialOperations
import AdditiveDichotomyRebuild.BinaryAlgebraicBisectionIntegerSize

/-! An actual signed-integer sum over a physically framed sample stream.
The cap is computed from the input length by finite copying machines. Its
sufficiency follows from integer magnitude bounds, including arbitrary raw
integer payloads. No accumulator-growth or runtime hypothesis is exposed. -/
namespace AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimator

open ComputationalBitModel Computability BinaryIntegerArithmetic
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryAlgebraicBisection
open AdditiveDichotomyReconstruction.AlgebraicBisectionBits

set_option backward.isDefEq.respectTransparency false

def sumCap (bits : Binary) : Binary :=
  let c := BinaryUnaryLengthMachine.lengthClock bits
  c ++ c ++ c ++ c ++ c ++ c ++ List.replicate 12 true

theorem bitPolyTime_sumCap : BitPolyTime sumCap := by
  have h := BinaryUnaryLengthMachine.bitPolyTime_lengthClock
  exact (((((h.append h).append h).append h).append h).append h).append
    (bitPolyTime_const (List.replicate 12 true))

@[simp] theorem sumCap_length (bits : Binary) :
    (sumCap bits).length = 6 * bits.length + 12 := by
  simp only [sumCap, List.length_append, BinaryUnaryLengthMachine.lengthClock_length,
    List.length_replicate]
  omega

def sumUpdate : Binary → Binary :=
  BinaryIntegerPolynomial.addFunctions
    (fun bits => firstPayload (secondPayload bits))
    (fun bits => secondPayload (secondPayload bits))

theorem bitPolyTime_sumUpdate : BitPolyTime sumUpdate :=
  BinaryIntegerPolynomial.bitPolyTime_addFunctions
    (bitPolyTime_firstPayload.comp bitPolyTime_secondPayload)
    (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)

theorem raw_sumUpdate (config acc item : Binary) :
    BinaryCappedFold.rawUpdate sumUpdate config acc item =
      integerCodec.put (partsValue acc + partsValue item) := by
  simp only [BinaryCappedFold.rawUpdate, sumUpdate,
    BinaryIntegerPolynomial.addFunctions_formula, firstPayload_pack, secondPayload_pack]

theorem foldl_sumUpdate (config : Binary) (items : List Binary) (z : ℤ) :
    items.foldl (BinaryCappedFold.rawUpdate sumUpdate config) (integerCodec.put z) =
      integerCodec.put (z + (items.map partsValue).sum) := by
  induction items generalizing z with
  | nil => simp
  | cons item items ih =>
      have hz := (integerCodec_get_parts (integerCodec.put z) [] z
        (by simpa using integerCodec.get_put z [])).1
      rw [List.foldl_cons, raw_sumUpdate, hz, ih]
      simp only [List.map_cons, List.sum_cons]
      congr 1
      omega

theorem item_length_le_stream_length {items : List Binary} {item : Binary}
    (hi : item ∈ items) : item.length ≤ (BinaryFramedListFold.stream items).length := by
  induction items with
  | nil => simp at hi
  | cons a items ih =>
      simp only [List.mem_cons] at hi
      simp only [BinaryFramedListFold.stream_cons, List.length_append, length_block]
      rcases hi with rfl | hi
      · omega
      · have h := ih hi
        omega

theorem fits_zero (b : ℕ) : fits b 0 := by
  have h : (0 : ℤ) < 2 ^ b := pow_pos (by norm_num) _
  exact ⟨by omega, h⟩

theorem sum_fits_of_all {b : ℕ} (zs : List ℤ)
    (h : ∀ z ∈ zs, fits b z) : fits (b + zs.length) zs.sum := by
  induction zs with
  | nil => simpa using fits_zero b
  | cons z zs ih =>
      have ht := ih (fun x hx => h x (List.mem_cons_of_mem z hx))
      have hz := fits_mono (show b ≤ b + zs.length by omega) (h z (by simp))
      simpa only [List.sum_cons, List.length_cons, Nat.add_assoc] using fits_add hz ht

theorem sum_prefix_length_bound (items : List Binary) (k : ℕ) :
    (integerCodec.put (((items.take k).map partsValue).sum)).length ≤
      6 * (BinaryFramedListFold.stream items).length + 12 := by
  let L := (BinaryFramedListFold.stream items).length
  have hfits : ∀ z ∈ (items.take k).map partsValue, fits (2 * L + 3) z := by
    intro z hz
    obtain ⟨item, hi, rfl⟩ := List.mem_map.mp hz
    have hl : item.length ≤ L := item_length_le_stream_length (List.mem_of_mem_take hi)
    exact fits_mono (by omega) (partsValue_fits item)
  have hlen := integerCodec_length_of_fits
    (sum_fits_of_all ((items.take k).map partsValue) hfits)
  have hn := BinaryFramedListFold.length_le_stream_length items
  have ht : (items.take k).length ≤ items.length := by simp only [List.length_take]; omega
  simp only [List.length_map] at hlen
  dsimp only [L] at hlen
  omega

def sumStream (bits : Binary) : Binary :=
  BinaryCappedFold.foldOutput sumUpdate
    (BinaryCappedFold.state [] (sumCap bits) (integerCodec.put 0) bits)

/-- Every raw input has a polynomial-time execution. The internally built
cap charges all integer arithmetic and framing to the physical input. -/
theorem bitPolyTime_sumStream : BitPolyTime sumStream := by
  unfold sumStream
  have hs := BinaryCappedFold.bitPolyTime_state (bitPolyTime_const [])
    bitPolyTime_sumCap (bitPolyTime_const (integerCodec.put 0)) bitPolyTime_id
  simpa only [Function.comp_def, id_eq] using
    (BinaryCappedFold.bitPolyTime_foldOutput bitPolyTime_sumUpdate).comp hs

/-- The physical cap never truncates any signed-sum prefix. The integer
interpretation covers noncanonical codes and arbitrary item suffixes. -/
theorem sumStream_stream (items : List Binary) :
    sumStream (BinaryFramedListFold.stream items) =
      integerCodec.put ((items.map partsValue).sum) := by
  unfold sumStream
  rw [BinaryCappedFold.foldOutput_uncapped]
  · simpa using foldl_sumUpdate [] items 0
  · intro k _
    rw [foldl_sumUpdate]
    simp only [zero_add, sumCap_length]
    exact sum_prefix_length_bound items k

theorem sumStream_accepted (items : List Binary) (zs : List ℤ)
    (h : List.Forall₂ (fun item z => ∃ tail, integerCodec.get item = some (z, tail)) items zs) :
    sumStream (BinaryFramedListFold.stream items) = integerCodec.put zs.sum := by
  rw [sumStream_stream]
  congr 1
  have hm : items.map partsValue = zs := by
    induction h with
    | nil => rfl
    | @cons item z items zs hz ht ih =>
        obtain ⟨tail, hz⟩ := hz
        simp only [List.map_cons, (integerCodec_get_parts item tail z hz).1, ih]
  rw [hm]

end AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimator
