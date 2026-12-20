import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixGram

/-! A fixed finite family of actual matrix programs can be evaluated,
framed and passed to the actual trace-Gram machine. The family size is a
program constant and no decoded dimension controls an iteration. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
open ComputationalBitModel Computability BinaryFramedListFold
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def familyStream : (r : ℕ) → (Fin r → Binary → Binary) → Binary → Binary
  | 0, _, _ => []
  | r+1, f, bits => block (f 0 bits) ++ familyStream r (fun i => f i.succ) bits

theorem bitPolyTime_familyStream (r : ℕ) (f : Fin r → Binary → Binary)
    (hf : ∀ i, BitPolyTime (f i)) : BitPolyTime (familyStream r f) := by
  induction r with
  | zero => exact BinaryNaturalDivision.bitPolyTime_const _
  | succ r ih =>
      exact (BinaryCodecMachine.bitPolyTime_block.comp (hf 0)).append
        (ih (fun i => f i.succ) (fun i => hf i.succ))

theorem familyStream_eq (r : ℕ) (f : Fin r → Binary → Binary) (bits : Binary) :
    familyStream r f bits = stream (List.ofFn (fun i => f i bits)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [familyStream,List.ofFn_succ,stream_cons]
      exact congrArg (List.append _) (ih (fun i => f i.succ))

def familyGramOutput (d r : ℕ) (clock : Binary → Binary) (f : Fin r → Binary → Binary)
    (bits : Binary) : Binary := gramOutput d r (pack (clock bits) (familyStream r f bits))

theorem bitPolyTime_familyGramOutput (d r : ℕ) (clock : Binary → Binary)
    (f : Fin r → Binary → Binary) (hclock : BitPolyTime clock) (hf : ∀ i, BitPolyTime (f i)) :
    BitPolyTime (familyGramOutput d r clock f) := by
  unfold familyGramOutput
  simpa only [Function.comp_def,pack,binaryCodec] using
    (bitPolyTime_gramOutput d r).comp (hclock.pair (bitPolyTime_familyStream r f hf))

theorem gramRawFamily_stream (d r : ℕ) (clock : Binary) (words : Fin r → Binary) :
    gramRawFamily d r (pack clock (stream (List.ofFn words))) = fun i => rawMatrix d (words i) := by
  funext i
  simp only [gramRawFamily,gramItem,secondPayload_pack,BinaryFramedArray.readStream_encoded]
  simp only [List.getElem?_ofFn,i.isLt,↓reduceDIte,Option.getD_some]

theorem familyGramOutput_formula (d r : ℕ) (clock : Binary → Binary)
    (f : Fin r → Binary → Binary) (bits : Binary) :
    familyGramOutput d r clock f bits = (matrixCodec r).put
      (gramData (fun i => rawMatrix d (f i bits)) (clock bits).length) := by
  rw [familyGramOutput,gramOutput_formula,familyStream_eq,gramRawFamily_stream,firstPayload_pack]

end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
