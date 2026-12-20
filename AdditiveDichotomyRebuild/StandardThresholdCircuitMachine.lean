import AdditiveDichotomyRebuild.StandardThresholdCircuit
import AdditiveDichotomyRebuild.StandardThresholdCircuitWires
import AdditiveDichotomyRebuild.StandardRepeatedTrialsIndex

/-! Polynomial-time generation of the literal reversible threshold word.
Each row and cell is enumerated by a physical trial clock. Wire arithmetic
uses binary addition and multiplication, never a decoded iteration count. -/
namespace AdditiveDichotomyRebuild.StandardThresholdCircuit
open GateSemantics ComputationalBitModel Computability StandardQuantumGateLibrary
open PositiveNativeWordCodec BinaryFramedListFold
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack productPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const sumPayload_pack compareBlocks_pack)
open BinaryProductEndpoint
open StandardRepeatedTrialsIndex
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private def record : List Binary → Binary
  | [] => []
  | a::as => pack a (record as)

private def field : ℕ → Binary → Binary
  | 0, bits => firstPayload bits
  | i+1, bits => field i (secondPayload bits)

private theorem bitPolyTime_field (i : ℕ) : BitPolyTime (field i) := by
  induction i with
  | zero => exact bitPolyTime_firstPayload
  | succ i ih =>
    change BitPolyTime (fun bits => field i (secondPayload bits))
    simpa only [Function.comp_def] using ih.comp bitPolyTime_secondPayload

private theorem bitPolyTime_record (f : List (Binary → Binary)) (hf : ∀ g ∈ f, BitPolyTime g) :
    BitPolyTime (fun bits => record (f.map (fun g => g bits))) := by
  induction f with
  | nil => exact bitPolyTime_const []
  | cons a as ih =>
    simpa only [List.map_cons, record] using bitPolyTime_pack (hf a (by simp))
      (ih (fun b hb => hf b (by simp [hb])))

private def sumCode (a b : Binary) : Binary := BinaryNaturalAddition.sumPayload (pack a b)
private def productCode (a b : Binary) : Binary := BinaryNaturalMultiplication.productPayload (pack a b)

private theorem bitPolyTime_sumCode {f g : Binary → Binary} (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (fun bits => sumCode (f bits) (g bits)) := by
  simpa only [sumCode, Function.comp_def] using BinaryNaturalAddition.bitPolyTime_sumPayload.comp (bitPolyTime_pack hf hg)

private theorem bitPolyTime_productCode {f g : Binary → Binary} (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (fun bits => productCode (f bits) (g bits)) := by
  simpa only [productCode, Function.comp_def] using BinaryNaturalMultiplication.bitPolyTime_productPayload.comp (bitPolyTime_pack hf hg)

@[simp] private theorem sumCode_encoded (a b : ℕ) :
    sumCode (encodeNat a) (encodeNat b) = encodeNat (a+b) := by
  simp only [sumCode, sumPayload_pack, decode_encodeNat]

@[simp] private theorem productCode_encoded (a b : ℕ) :
    productCode (encodeNat a) (encodeNat b) = encodeNat (a*b) := by
  simp only [productCode, productPayload_pack, decode_encodeNat]

private def successorCode (b : Binary) : Binary := sumCode b (encodeNat 1)
private theorem bitPolyTime_successorCode : BitPolyTime successorCode :=
  bitPolyTime_sumCode bitPolyTime_id (bitPolyTime_const (encodeNat 1))

private def cellCode (n stride i j : Binary) : Binary := sumCode (sumCode n (productCode i stride)) j

private theorem bitPolyTime_cellCode {n s i j : Binary → Binary}
    (hn : BitPolyTime n) (hs : BitPolyTime s) (hi : BitPolyTime i) (hj : BitPolyTime j) :
    BitPolyTime (fun bits => cellCode (n bits) (s bits) (i bits) (j bits)) :=
  bitPolyTime_sumCode (bitPolyTime_sumCode hn (bitPolyTime_productCode hi hs)) hj

@[simp] private theorem cellCode_encoded (n m : ℕ) (i j : Fin (m+1)) :
    cellCode (encodeNat n) (encodeNat (m+1)) (encodeNat i.val) (encodeNat j.val) =
      encodeNat (cell n i j).val := by
  simp only [cellCode, sumCode_encoded, productCode_encoded, cell_val]

private def cellRequest (bits : Binary) : Binary :=
  let ctx := firstPayload bits
  let j := secondPayload bits
  let n := field 0 ctx
  let stride := field 1 ctx
  let i := field 2 ctx
  muxRequest (field 3 ctx) (cellCode n stride i j) (cellCode n stride i (successorCode j))
    (cellCode n stride (successorCode i) (successorCode j))

private theorem bitPolyTime_cellRequest : BitPolyTime cellRequest := by
  have hn := (bitPolyTime_field 0).comp bitPolyTime_firstPayload
  have hs := (bitPolyTime_field 1).comp bitPolyTime_firstPayload
  have hi := (bitPolyTime_field 2).comp bitPolyTime_firstPayload
  have hc := (bitPolyTime_field 3).comp bitPolyTime_firstPayload
  have hi' := bitPolyTime_successorCode.comp hi
  have hj' := bitPolyTime_successorCode.comp bitPolyTime_secondPayload
  unfold cellRequest muxRequest
  simpa only [Function.comp_def] using bitPolyTime_pack hc (bitPolyTime_pack
    (bitPolyTime_cellCode hn hs hi bitPolyTime_secondPayload)
    (bitPolyTime_pack (bitPolyTime_cellCode hn hs hi hj') (bitPolyTime_cellCode hn hs hi' hj')))

private def cellOutput : Binary → Binary := muxStream ∘ cellRequest
private theorem bitPolyTime_cellOutput : BitPolyTime cellOutput :=
  bitPolyTime_muxStream.comp bitPolyTime_cellRequest

private def rowContext (n s i flagCode colStream : Binary) : Binary :=
  record [n,s,i,flagCode,colStream]

private theorem cellOutput_encoded {n m : ℕ} (fs : Fin m → Fin n) (i j : Fin m) (cols : Binary) :
    cellOutput (pack (rowContext (encodeNat n) (encodeNat (m+1)) (encodeNat i.val)
      (encodeNat (flag fs i).val) cols) (encodeNat j.val)) =
      applicationStream (writeCell fs i j).circuit := by
  unfold cellOutput cellRequest rowContext
  simp only [Function.comp_apply, firstPayload_pack, secondPayload_pack, field, record, successorCode,
    sumCode_encoded]
  change muxStream (muxRequest (encodeNat (flag fs i).val)
      (cellCode (encodeNat n) (encodeNat (m+1)) (encodeNat i.castSucc.val) (encodeNat j.castSucc.val))
      (cellCode (encodeNat n) (encodeNat (m+1)) (encodeNat i.castSucc.val) (encodeNat j.succ.val))
      (cellCode (encodeNat n) (encodeNat (m+1)) (encodeNat i.succ.val) (encodeNat j.succ.val))) = _
  simp only [cellCode_encoded]
  unfold writeCell
  exact muxStream_encoded _ _ _ _ _ _ _ _ _

private def rowOutput (bits : Binary) : Binary :=
  xStream (cellCode (field 0 bits) (field 1 bits) (successorCode (field 2 bits)) (encodeNat 0)) ++
    flattenStream (ContextMap.output cellOutput (pack bits (field 4 bits)))

private theorem bitPolyTime_rowOutput : BitPolyTime rowOutput := by
  have hcell := bitPolyTime_cellCode (bitPolyTime_field 0) (bitPolyTime_field 1)
    (bitPolyTime_successorCode.comp (bitPolyTime_field 2)) (bitPolyTime_const (encodeNat 0))
  have hmap := (ContextMap.bitPolyTime_output bitPolyTime_cellOutput).comp
    (bitPolyTime_pack bitPolyTime_id (bitPolyTime_field 4))
  unfold rowOutput
  simpa only [Function.comp_def, id_eq] using
    (bitPolyTime_xStream.comp hcell).append (bitPolyTime_flattenStream.comp hmap)

private theorem applicationStream_sequence {n : ℕ} (ops : List (Operation n)) :
    applicationStream (Operation.sequence ops).circuit =
      (ops.map (fun o => applicationStream o.circuit)).flatten := by
  induction ops with
  | nil => rfl
  | cons a as ih => simp only [Operation.sequence_cons_circuit, applicationStream_append, List.map_cons,
      List.flatten_cons, ih]

private theorem rowOutput_encoded {n m : ℕ} (fs : Fin m → Fin n) (i : Fin m) :
    rowOutput (rowContext (encodeNat n) (encodeNat (m+1)) (encodeNat i.val)
      (encodeNat (flag fs i).val) (stream ((List.finRange m).map (fun j => encodeNat j.val)))) =
      applicationStream (row fs i).circuit := by
  let cols := stream ((List.finRange m).map (fun j => encodeNat j.val))
  let ctx := rowContext (encodeNat n) (encodeNat (m+1)) (encodeNat i.val) (encodeNat (flag fs i).val) cols
  have he : field 4 ctx = cols := by simp only [ctx, rowContext, record, field, firstPayload_pack, secondPayload_pack]
  have hx : xStream (cellCode (field 0 ctx) (field 1 ctx) (successorCode (field 2 ctx)) (encodeNat 0)) =
      applicationStream (Operation.x (cell n i.succ 0)).circuit := by
    simp only [ctx, rowContext, record, field, firstPayload_pack, secondPayload_pack,
      successorCode, sumCode_encoded]
    change xStream (cellCode (encodeNat n) (encodeNat (m+1)) (encodeNat i.succ.val) (encodeNat (0 : Fin (m+1)).val)) = _
    rw [cellCode_encoded, xStream_encoded]
  change rowOutput ctx = _
  rw [rowOutput, hx, he]
  unfold cols
  rw [ContextMap.output_pack, flattenStream_encoded]
  simp only [row, Operation.seq_circuit, applicationStream_append, writeCells, applicationStream_sequence,
    List.map_map]
  have hmap :
      (List.finRange m).map (fun j => cellOutput (pack ctx (encodeNat j.val))) =
        (List.finRange m).map (fun j => applicationStream (writeCell fs i j).circuit) := by
    apply List.map_congr_left
    intro j _
    exact cellOutput_encoded fs i j cols
  exact congrArg (fun data : List Binary => applicationStream (Operation.x (cell n i.succ 0)).circuit ++
    data.flatten) hmap

/-- Request the trial clock, existing prefix width, threshold count, and
the ordered trial flag wire indices as an escaped stream. -/
def thresholdRequest (clock n cut flags : Binary) : Binary := record [clock,n,cut,flags]

theorem bitPolyTime_thresholdRequest {a b c d : Binary → Binary} (ha : BitPolyTime a)
    (hb : BitPolyTime b) (hc : BitPolyTime c) (hd : BitPolyTime d) :
    BitPolyTime (fun bits => thresholdRequest (a bits) (b bits) (c bits) (d bits)) := by
  apply bitPolyTime_record [a,b,c,d]
  intro g hg
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> assumption

private theorem range_eq (m : ℕ) : (List.range m).map encodeNat = (List.finRange m).map (fun i => encodeNat i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private def strideField (bits : Binary) : Binary := RationalToDyadic.lengthPayload (field 0 bits ++ [true])
private theorem bitPolyTime_strideField : BitPolyTime strideField := by
  unfold strideField
  simpa only [Function.comp_def] using RationalToDyadic.bitPolyTime_lengthPayload.comp
    ((bitPolyTime_field 0).append (bitPolyTime_const [true]))

private def trialCountField (bits : Binary) : Binary := RationalToDyadic.lengthPayload (field 0 bits)
private theorem bitPolyTime_trialCountField : BitPolyTime trialCountField :=
  RationalToDyadic.bitPolyTime_lengthPayload.comp (bitPolyTime_field 0)

/-- Bound the raw cutoff by the physical number of flags. The promised
ceiling cutoff already lies within that range. -/
def clippedCutoff (bits : Binary) : Binary :=
  if BinaryNaturalComparison.compareBit (pack (field 2 bits) (trialCountField bits)) then
    sumCode (field 2 bits) (encodeNat 0) else trialCountField bits

theorem bitPolyTime_clippedCutoff : BitPolyTime clippedCutoff := by
  have hp := BinaryNaturalComparison.bitPolyTime_compareBlocks.comp
    (bitPolyTime_pack (bitPolyTime_field 2) bitPolyTime_trialCountField)
  have h : BitPolyTime (fun bits =>
      [BinaryNaturalComparison.compareBit (pack (field 2 bits) (trialCountField bits))]) := by
    simpa only [BinaryNaturalComparison.compareBlocks, Function.comp_def] using hp
  unfold clippedCutoff
  exact h.cond (bitPolyTime_sumCode (bitPolyTime_field 2) (bitPolyTime_const (encodeNat 0)))
    bitPolyTime_trialCountField

theorem clippedCutoff_request_raw (clock : Binary) (n : ℕ) (k flags : Binary) :
    clippedCutoff (thresholdRequest clock (encodeNat n) k flags) =
      encodeNat (min (decodeNat k) clock.length) := by
  have hc := compareBlocks_pack k (encodeNat clock.length)
  have hb : BinaryNaturalComparison.compareBit (pack k (encodeNat clock.length)) =
      decide (decodeNat k ≤ clock.length) := by
    simpa only [BinaryNaturalComparison.compareBlocks, decode_encodeNat, List.cons.injEq, and_true] using hc
  simp only [clippedCutoff, thresholdRequest, trialCountField, record, field, firstPayload_pack,
    secondPayload_pack, RationalToDyadic.lengthPayload_formula, hb, decide_eq_true_eq]
  by_cases h : decodeNat k ≤ clock.length
  · simp only [h, ite_true, sumCode, sumPayload_pack, decode_encodeNat, Nat.add_zero, Nat.min_eq_left h]
  · simp only [h, ite_false, Nat.min_eq_right (Nat.le_of_not_ge h)]

@[simp] theorem clippedCutoff_request (clock : Binary) (n k : ℕ) (flags : Binary)
    (hk : k ≤ clock.length) :
    clippedCutoff (thresholdRequest clock (encodeNat n) (encodeNat k) flags) = encodeNat k := by
  simp only [clippedCutoff_request_raw, decode_encodeNat, Nat.min_eq_left hk]

private def rowsContext (bits : Binary) : Binary :=
  let ctx := firstPayload bits
  let i := secondPayload bits
  rowContext (field 1 ctx) (strideField ctx) i
    (BinaryFramedArray.readStream (pack (field 3 ctx) i)) (indexStream (field 0 ctx))

private theorem bitPolyTime_rowsContext : BitPolyTime rowsContext := by
  have hn := (bitPolyTime_field 1).comp bitPolyTime_firstPayload
  have hs := bitPolyTime_strideField.comp bitPolyTime_firstPayload
  have hi := bitPolyTime_secondPayload
  have hf := BinaryFramedArray.bitPolyTime_readStream.comp
    (bitPolyTime_pack ((bitPolyTime_field 3).comp bitPolyTime_firstPayload) hi)
  have hc := bitPolyTime_indexStream.comp ((bitPolyTime_field 0).comp bitPolyTime_firstPayload)
  unfold rowsContext rowContext
  simpa only [List.map_cons, List.map_nil, Function.comp_def] using
    (bitPolyTime_record
      [field 1 ∘ firstPayload, strideField ∘ firstPayload, secondPayload,
        (fun z => BinaryFramedArray.readStream (pack (field 3 (firstPayload z)) (secondPayload z))),
        indexStream ∘ field 0 ∘ firstPayload]
      (fun g hg => by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl
        · exact hn
        · exact hs
        · exact hi
        · simpa only [Function.comp_def] using hf
        · exact hc))

def thresholdStream (bits : Binary) : Binary :=
  let n := field 1 bits
  let m := trialCountField bits
  let cut := clippedCutoff bits
  let cols := indexStream (field 0 bits)
  xStream n ++ flattenStream (ContextMap.output (rowOutput ∘ rowsContext) (pack bits cols)) ++
    cnotStream (pack (cellCode n (strideField bits) m cut) (encodeNat 0))

theorem bitPolyTime_thresholdStream : BitPolyTime thresholdStream := by
  have hn := bitPolyTime_field 1
  have hclock := bitPolyTime_field 0
  have hr := (ContextMap.bitPolyTime_output (bitPolyTime_rowOutput.comp bitPolyTime_rowsContext)).comp
    (bitPolyTime_pack bitPolyTime_id (bitPolyTime_indexStream.comp hclock))
  have hc := bitPolyTime_cellCode hn bitPolyTime_strideField
    bitPolyTime_trialCountField bitPolyTime_clippedCutoff
  have hf := bitPolyTime_cnotStream.comp (bitPolyTime_pack hc (bitPolyTime_const (encodeNat 0)))
  unfold thresholdStream
  simpa only [Function.comp_def, id_eq, List.append_assoc] using (bitPolyTime_xStream.comp hn).append
    ((bitPolyTime_flattenStream.comp hr).append hf)

def thresholdOutput : Binary → Binary := countedCircuit ∘ thresholdStream
theorem bitPolyTime_thresholdOutput : BitPolyTime thresholdOutput :=
  bitPolyTime_countedCircuit.comp bitPolyTime_thresholdStream

def widthOutput (bits : Binary) : Binary :=
  sumCode (field 1 bits) (productCode (strideField bits) (strideField bits))

theorem bitPolyTime_widthOutput : BitPolyTime widthOutput :=
  bitPolyTime_sumCode (bitPolyTime_field 1) (bitPolyTime_productCode bitPolyTime_strideField bitPolyTime_strideField)

@[simp] theorem widthOutput_request (clock : Binary) (n : ℕ) (cut flags : Binary) :
    widthOutput (thresholdRequest clock (encodeNat n) cut flags) = encodeNat (width n clock.length) := by
  simp only [widthOutput, strideField, thresholdRequest, record, field, firstPayload_pack, secondPayload_pack,
    RationalToDyadic.lengthPayload_formula, List.length_append, List.length_singleton,
    productCode_encoded, sumCode_encoded]

def flagStream {n m : ℕ} (fs : Fin m → Fin n) : Binary :=
  stream (List.ofFn (fun i => encodeNat (fs i).val))

private theorem rowsContext_encoded {n m : ℕ} (clock : Binary) (hm : clock.length = m)
    (fs : Fin m → Fin n) (cut : Binary) (i : Fin m) :
    rowsContext (pack (thresholdRequest clock (encodeNat n) cut (flagStream fs))
      (encodeNat i.val)) =
      rowContext (encodeNat n) (encodeNat (m+1)) (encodeNat i.val) (encodeNat (flag fs i).val)
        (stream ((List.finRange m).map (fun j => encodeNat j.val))) := by
  simp only [rowsContext, firstPayload_pack, secondPayload_pack, thresholdRequest, record, field, strideField,
    RationalToDyadic.lengthPayload_formula, List.length_append, List.length_singleton, hm, indexStream_eq,
    range_eq, flagStream, BinaryFramedArray.readStream_encoded, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    Option.getD_some, Fin.eta, flag, Fin.val_castAdd]

private theorem rows_circuit {n m : ℕ} (fs : Fin m → Fin n) (r : ℕ) (hr : r ≤ m) :
    (rows fs r hr).circuit = (Operation.x (cell n (0 : Fin (m+1)) 0)).circuit ++
      ((List.finRange m).take r).flatMap (fun i => (row fs i).circuit) := by
  induction r with
  | zero => simp [rows]
  | succ r ih =>
    have hi : r < m := by omega
    have hstep : (List.finRange m).take (r+1) =
        (List.finRange m).take r ++ [(⟨r, hi⟩ : Fin m)] := by
      rw [List.take_add_one]
      simp [hi]
    rw [rows, Operation.seq_circuit, ih, hstep, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

theorem thresholdOutput_raw_cutoff {n m : ℕ} (hn : 0 < n) (clock : Binary) (hm : clock.length = m)
    (fs : Fin m → Fin n) (rawCut : Binary) :
    thresholdOutput (thresholdRequest clock (encodeNat n) rawCut (flagStream fs)) =
      encodeCircuit (threshold hn fs ⟨min (decodeNat rawCut) m, by omega⟩).circuit := by
  let cut : Fin (m+1) := ⟨min (decodeNat rawCut) m, by omega⟩
  let req := thresholdRequest clock (encodeNat n) rawCut (flagStream fs)
  change countedCircuit (thresholdStream req) = _
  rw [← countedCircuit_encoded]
  congr 1
  have hrows : flattenStream (ContextMap.output (rowOutput ∘ rowsContext)
      (pack req (indexStream clock))) = applicationStream ((List.finRange m).flatMap (fun i => (row fs i).circuit)) := by
    rw [indexStream_eq, hm, range_eq, ContextMap.output_pack, flattenStream_encoded]
    simp only [List.map_map, Function.comp_def]
    have h : ((List.finRange m).map (fun i => rowOutput (rowsContext (pack req (encodeNat i.val))))) =
        (List.finRange m).map (fun i => applicationStream (row fs i).circuit) := by
      apply List.map_congr_left
      intro i _
      rw [show req = thresholdRequest clock (encodeNat n) rawCut (flagStream fs) from rfl,
        rowsContext_encoded clock hm, rowOutput_encoded]
    rw [h]
    have he := (applicationStream_sequence ((List.finRange m).map (row fs))).symm
    simp only [List.map_map, Function.comp_def, Operation.sequence_circuit_eq_flatMap, List.flatMap_map] at he
    exact he
  have hx : xStream (encodeNat n) = applicationStream (Operation.x (cell n (0 : Fin (m+1)) 0)).circuit := by
    have he : (cell n (0 : Fin (m+1)) 0).val = n := by simp
    rw [← xStream_encoded (cell n (0 : Fin (m+1)) 0), he]
  have hf : cnotStream (pack (cellCode (encodeNat n) (encodeNat (m+1)) (encodeNat m) (encodeNat cut.val)) (encodeNat 0)) =
      applicationStream (Operation.cnot (cell n (Fin.last m) cut) (outputWire n m hn)
        (cell_ne_output n m hn (Fin.last m) cut)).circuit := by
    change cnotStream (pack (cellCode (encodeNat n) (encodeNat (m+1)) (encodeNat (Fin.last m).val)
      (encodeNat cut.val)) (encodeNat (outputWire n m hn).val)) = _
    rw [cellCode_encoded, cnotStream_encoded]
  have hclip : clippedCutoff req = encodeNat cut.val :=
    by simp only [req, cut, clippedCutoff_request_raw, hm]
  have hnreq : field 1 req = encodeNat n := by simp only [req, thresholdRequest, record, field,
    firstPayload_pack, secondPayload_pack]
  have hclock : field 0 req = clock := by simp only [req, thresholdRequest, record, field, firstPayload_pack]
  have hcount : trialCountField req = encodeNat m := by
    simp only [trialCountField, hclock, RationalToDyadic.lengthPayload_formula, hm]
  have hstride : strideField req = encodeNat (m+1) := by
    simp only [strideField, hclock, RationalToDyadic.lengthPayload_formula, List.length_append,
      List.length_singleton, hm]
  simp only [thresholdStream, hclip, hnreq, hclock, hcount, hstride]
  rw [hrows, hx, hf]
  have ht : (List.finRange m).take m = List.finRange m := List.take_of_length_le (by simp)
  simp only [threshold, Operation.seq_circuit, rows_circuit, ht, applicationStream_append, List.append_assoc]
  rfl

theorem thresholdOutput_encoded {n m : ℕ} (hn : 0 < n) (clock : Binary) (hm : clock.length = m)
    (fs : Fin m → Fin n) (cut : Fin (m+1)) :
    thresholdOutput (thresholdRequest clock (encodeNat n) (encodeNat cut.val) (flagStream fs)) =
      encodeCircuit (threshold hn fs cut).circuit := by
  rw [thresholdOutput_raw_cutoff hn clock hm]
  have hcut : (⟨min (decodeNat (encodeNat cut.val)) m, by omega⟩ : Fin (m+1)) = cut := by
    apply Fin.ext
    simp only [decode_encodeNat, Nat.min_eq_left (show cut.val ≤ m by omega)]
  rw [hcut]

end
end AdditiveDichotomyRebuild.StandardThresholdCircuit
