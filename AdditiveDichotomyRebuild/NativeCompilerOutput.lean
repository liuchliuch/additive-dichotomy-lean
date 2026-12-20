import AdditiveDichotomyRebuild.PositiveNativeWordCodecOperations
import AdditiveDichotomyRebuild.SignedWordPerfectCorrection
import AdditiveDichotomyRebuild.BinaryFramedArray
import Mathlib.Data.List.GetD

/-! The join operation of the compiler emits the literal chronological
signed gates. Each factor is read from the fixed-size result family. -/
namespace AdditiveDichotomyRebuild.NativeCompilerOutput
open GateSemantics PositiveWordSubstitution PositiveNativeWordCodec
open ComputationalBitModel Computability BinaryFramedArray BinaryFramedListFold
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open SignedWordPerfectCorrection
noncomputable section
set_option backward.isDefEq.respectTransparency false

def reverseConcatOutput (G : GateLibrary) (n : ℕ) :
    (r : ℕ) → (Fin r → Binary → Binary) → Binary → Binary
  | 0, _, _ => encodeSignedWord ([] : SignedWord G n)
  | r+1, f, bits => concatWordOutput
      (pack (reverseConcatOutput G n r (fun i => f i.succ) bits) (f 0 bits))

theorem bitPolyTime_reverseConcatOutput (G : GateLibrary) (n r : ℕ)
    (f : Fin r → Binary → Binary) (hf : ∀ i, BitPolyTime (f i)) :
    BitPolyTime (reverseConcatOutput G n r f) := by
  induction r with
  | zero => exact bitPolyTime_const _
  | succ r ih =>
    simpa only [reverseConcatOutput, Function.comp_def, pack, binaryCodec] using
      bitPolyTime_concatWordOutput.comp
        ((ih (fun i => f i.succ) (fun i => hf i.succ)).pair (hf 0))

theorem reverseConcatOutput_encoded {G : GateLibrary} {n : ℕ} (r : ℕ)
    (f : Fin r → Binary → Binary) (bits : Binary) (w : Fin r → SignedWord G n)
    (hf : ∀ i, f i bits = encodeSignedWord (w i)) :
    reverseConcatOutput G n r f bits = encodeSignedWord (reverseConcat (List.ofFn w)) := by
  induction r with
  | zero => simp only [reverseConcatOutput, List.ofFn_zero, reverseConcat]
  | succ r ih =>
    rw [reverseConcatOutput, List.ofFn_succ, reverseConcat, hf 0,
      ih _ _ (fun i => hf i.succ), concatWordOutput_signed_encoded]

def readResult (index : ℕ) (bits : Binary) : Binary :=
  readStream (pack (secondPayload bits) (encodeNat index))

theorem bitPolyTime_readResult (index : ℕ) : BitPolyTime (readResult index) := by
  change BitPolyTime (fun b => readStream (pack (secondPayload b) (encodeNat index)))
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_readStream.comp (bitPolyTime_secondPayload.pair (bitPolyTime_const (encodeNat index)))

def childResult {k : ℕ} (i : Fin k) : Binary → Binary := readResult (k-1-i.val)

theorem bitPolyTime_childResult {k : ℕ} (i : Fin k) : BitPolyTime (childResult i) :=
  bitPolyTime_readResult _

theorem childResult_encoded {k : ℕ} (i : Fin k) (context old : Binary) (f : Fin k → Binary) :
    childResult i (pack context (stream ((List.ofFn f).reverse ++ [old]))) = f i := by
  have hi : k-1-i.val < (List.ofFn f).reverse.length := by simp; omega
  have hi' : k-1-i.val < (List.ofFn f).length := by simp; omega
  have he : (List.ofFn f).length - 1 - (k-1-i.val) = i.val := by simp; omega
  unfold childResult readResult
  rw [secondPayload_pack, readStream_encoded, List.getElem?_append_left hi,
    ← List.getD_eq_getElem?_getD, List.getD_reverse _ hi', he]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]

theorem readOld_encoded {k : ℕ} (context old : Binary) (f : Fin k → Binary) :
    readResult k (pack context (stream ((List.ofFn f).reverse ++ [old]))) = old := by
  unfold readResult
  rw [secondPayload_pack, readStream_encoded, List.getElem?_append_right (by simp)]
  simp

def leftSlot (r : ℕ) (i : Fin r) : Fin (r+r) := i.castAdd r
def rightSlot (r : ℕ) (i : Fin r) : Fin (r+r) := i.natAdd r

def correctionFactorOutput (G : GateLibrary) (n r : ℕ) (i : Fin r) (bits : Binary) : Binary :=
  commutatorWordOutput G n
    (pack (childResult (leftSlot r i) bits) (childResult (rightSlot r i) bits))

theorem bitPolyTime_correctionFactorOutput (G : GateLibrary) (n r : ℕ) (i : Fin r) :
    BitPolyTime (correctionFactorOutput G n r i) := by
  change BitPolyTime (fun b => commutatorWordOutput G n
    (pack (childResult (leftSlot r i) b) (childResult (rightSlot r i) b)))
  simpa only [Function.comp_def, pack, binaryCodec] using
    (bitPolyTime_commutatorWordOutput G n).comp
      ((bitPolyTime_childResult (leftSlot r i)).pair (bitPolyTime_childResult (rightSlot r i)))

def finish (G : GateLibrary) (n r : ℕ) (bits : Binary) : Binary :=
  concatWordOutput (pack (readResult (r+r) bits)
    (reverseConcatOutput G n r (correctionFactorOutput G n r) bits))

theorem bitPolyTime_finish (G : GateLibrary) (n r : ℕ) : BitPolyTime (finish G n r) := by
  change BitPolyTime (fun b => concatWordOutput (pack (readResult (r+r) b)
    (reverseConcatOutput G n r (correctionFactorOutput G n r) b)))
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_concatWordOutput.comp ((bitPolyTime_readResult (r+r)).pair
      (bitPolyTime_reverseConcatOutput G n r _ (bitPolyTime_correctionFactorOutput G n r)))

theorem finish_encoded {G : GateLibrary} {n r : ℕ} (context : Binary)
    (w : SignedWord G n) (f : Fin (r+r) → SignedWord G n) :
    finish G n r (pack context
      (stream ((List.ofFn (fun i => encodeSignedWord (f i))).reverse ++ [encodeSignedWord w]))) =
    encodeSignedWord (w ++ finiteCorrectionWord (fun i => f (leftSlot r i))
      (fun i => f (rightSlot r i))) := by
  unfold finish finiteCorrectionWord
  rw [readOld_encoded, reverseConcatOutput_encoded, concatWordOutput_signed_encoded]
  intro i
  rw [correctionFactorOutput, childResult_encoded, childResult_encoded, commutatorWordOutput_encoded]

end
end AdditiveDichotomyRebuild.NativeCompilerOutput
