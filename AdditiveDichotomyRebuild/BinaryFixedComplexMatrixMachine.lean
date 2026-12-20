import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixCodec

/-! Actual fixed-dimension matrix multiplication and adjoint programs.
The finite row sums and output entry enumeration are compiled into the
machine; all variable signed arithmetic uses the existing bit programs. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
open ComputationalBitModel BinaryComplexFixedPrecision
open BinaryIntegerArithmetic BinaryIntegerPolynomial
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def addPairFunctions (f g : Binary → Binary) (bits : Binary) : Binary :=
  addFunctions f g bits ++ addFunctions (afterInteger ∘ f) (afterInteger ∘ g) bits

theorem bitPolyTime_addPairFunctions {f g : Binary → Binary} (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (addPairFunctions f g) :=
  (bitPolyTime_addFunctions hf hg).append
    (bitPolyTime_addFunctions (bitPolyTime_afterInteger.comp hf) (bitPolyTime_afterInteger.comp hg))

theorem addPairFunctions_formula (f g : Binary → Binary) (bits : Binary) :
    addPairFunctions f g bits = pairCodec.put (rawNumerator (f bits)+rawNumerator (g bits)) := by
  simp only [addPairFunctions,addFunctions_formula,Function.comp_apply,rawNumerator,pairCodec,Codec.pair,
    Prod.fst_add,Prod.snd_add]

def sumOutputs : (n : ℕ) → (Fin n → Binary → Binary) → Binary → Binary
  | 0, _, _ => pairCodec.put (0,0)
  | n+1, f, bits => addPairFunctions (f 0) (sumOutputs n (fun k => f k.succ)) bits

theorem bitPolyTime_sumOutputs (n : ℕ) (f : Fin n → Binary → Binary)
    (hf : ∀ i, BitPolyTime (f i)) : BitPolyTime (sumOutputs n f) := by
  induction n with
  | zero => exact bitPolyTime_const _
  | succ n ih =>
    exact bitPolyTime_addPairFunctions (hf 0) (ih (fun k => f k.succ) (fun k => hf k.succ))

theorem sumOutputs_formula (n : ℕ) (f : Fin n → Binary → Binary) (bits : Binary)
    (v : Fin n → Numerator) (hf : ∀ k, f k bits = pairCodec.put (v k)) :
    sumOutputs n f bits = pairCodec.put (∑ k, v k) := by
  induction n with
  | zero =>
    simp only [sumOutputs,Finset.univ_eq_empty,Finset.sum_empty]
    rfl
  | succ n ih =>
    rw [sumOutputs,addPairFunctions_formula,hf,ih (fun k => f k.succ) (fun k => v k.succ)
      (fun k => hf k.succ)]
    simp only [BinaryComplexFixedPrecisionIteration.rawNumerator_put,Fin.sum_univ_succ]

def conjugatePairOutput (bits : Binary) : Binary :=
  RationalToDyadic.normalizedNumerator bits ++ BinaryComplexRationalArithmetic.negateFunction afterInteger bits

theorem bitPolyTime_conjugatePairOutput : BitPolyTime conjugatePairOutput :=
  RationalToDyadic.bitPolyTime_normalizedNumerator.append
    (BinaryComplexRationalArithmetic.bitPolyTime_negateFunction bitPolyTime_afterInteger)

def conjugatePair (a : Numerator) : Numerator := (a.1,-a.2)

theorem conjugatePairOutput_formula (bits : Binary) :
    conjugatePairOutput bits = pairCodec.put (conjugatePair (rawNumerator bits)) := by
  simp only [conjugatePairOutput,RationalToDyadic.normalizedNumerator_formula,
    BinaryComplexRationalArithmetic.negateFunction_formula,conjugatePair,rawNumerator,pairCodec,Codec.pair]

def request (clock left right : Binary) : Binary := pack clock (pack left right)
def clockField (bits : Binary) : Binary := firstPayload bits
def leftField (bits : Binary) : Binary := firstPayload (secondPayload bits)
def rightField (bits : Binary) : Binary := secondPayload (secondPayload bits)

theorem bitPolyTime_clockField : BitPolyTime clockField := bitPolyTime_firstPayload
theorem bitPolyTime_leftField : BitPolyTime leftField :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_rightField : BitPolyTime rightField :=
  bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

def termOutput (d : ℕ) (i j k : Fin d) (bits : Binary) : Binary :=
  BinaryComplexFixedPrecision.multiplyOutput
    (entryOutput d i k (leftField bits) ++
      (entryOutput d k j (rightField bits) ++ block (clockField bits)))

theorem bitPolyTime_termOutput (d : ℕ) (i j k : Fin d) : BitPolyTime (termOutput d i j k) := by
  have hi := ((bitPolyTime_entryOutput d i k).comp bitPolyTime_leftField).append
    (((bitPolyTime_entryOutput d k j).comp bitPolyTime_rightField).append
      (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_clockField))
  unfold termOutput
  simpa only [Function.comp_def] using BinaryComplexFixedPrecision.bitPolyTime_multiplyOutput.comp hi

theorem termOutput_formula (d : ℕ) (i j k : Fin d) (bits : Binary) :
    termOutput d i j k bits = pairCodec.put
      (multiply (rawMatrix d (leftField bits) i k) (rawMatrix d (rightField bits) k j)
        (clockField bits).length) := by
  simp only [termOutput,entryOutput_formula,BinaryComplexFixedPrecision.multiplyOutput_on_encoded]

def multiplyData {d : ℕ} (A B : Data d) (m : ℕ) : Data d :=
  fun i j => ∑ k, multiply (A i k) (B k j) m

def multiplyOutput (d : ℕ) : Binary → Binary :=
  matrixAssemble d (fun i j => sumOutputs d (fun k => termOutput d i j k))

theorem bitPolyTime_multiplyOutput (d : ℕ) : BitPolyTime (multiplyOutput d) :=
  bitPolyTime_matrixAssemble d _ (fun i j => bitPolyTime_sumOutputs d _ (fun k => bitPolyTime_termOutput d i j k))

/-- Exact semantics on every raw request, including malformed matrix words. -/
theorem multiplyOutput_formula (d : ℕ) (bits : Binary) :
    multiplyOutput d bits = (matrixCodec d).put
      (multiplyData (rawMatrix d (leftField bits)) (rawMatrix d (rightField bits)) (clockField bits).length) := by
  apply matrixAssemble_formula
  intro i j
  exact sumOutputs_formula d _ bits _ (fun k => termOutput_formula d i j k bits)

theorem multiplyOutput_on_encoded {d : ℕ} (A B : Data d) (clock : Binary) :
    multiplyOutput d (request clock ((matrixCodec d).put A) ((matrixCodec d).put B)) =
      (matrixCodec d).put (multiplyData A B clock.length) := by
  simp only [multiplyOutput_formula,request,clockField,leftField,rightField,
    firstPayload_pack,secondPayload_pack,rawMatrix_put]

def adjointData {d : ℕ} (A : Data d) : Data d := fun i j => conjugatePair (A j i)

def adjointOutput (d : ℕ) : Binary → Binary :=
  matrixAssemble d (fun i j => conjugatePairOutput ∘ entryOutput d j i)

theorem bitPolyTime_adjointOutput (d : ℕ) : BitPolyTime (adjointOutput d) :=
  bitPolyTime_matrixAssemble d _ (fun i j => bitPolyTime_conjugatePairOutput.comp (bitPolyTime_entryOutput d j i))

theorem adjointOutput_formula (d : ℕ) (bits : Binary) :
    adjointOutput d bits = (matrixCodec d).put (adjointData (rawMatrix d bits)) := by
  apply matrixAssemble_formula
  intro i j
  simp only [Function.comp_apply,conjugatePairOutput_formula,entryOutput_formula,
    BinaryComplexFixedPrecisionIteration.rawNumerator_put,adjointData]

theorem adjointOutput_on_encoded {d : ℕ} (A : Data d) (tail : Binary) :
    adjointOutput d ((matrixCodec d).put A ++ tail) = (matrixCodec d).put (adjointData A) := by
  rw [adjointOutput_formula,rawMatrix_put_append]

end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
