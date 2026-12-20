import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixLinear
import AdditiveDichotomyRebuild.BinaryFixedAlgebraicMatrix
import AdditiveDichotomyRebuild.BinaryConditionalMachineLookup

/-! Integer L1 distance and a finite numerical argmin. All loops below
are fixed in the program. No matrix norm, real comparison or input-dependent
choice is used by the actual search machine. -/
namespace AdditiveDichotomyRebuild.BinaryNativeFiniteWordNet
open ComputationalBitModel Computability CollectiveConservation BinaryFixedComplexMatrix
open BinaryIntegerArithmetic BinaryComplexFixedPrecision
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const sumPayload_pack differencePayload_pack)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def integerAbsOutput (bits : Binary) : Binary :=
  normalizedMagnitude (pack (positivePayload bits) (negativePayload bits))

theorem bitPolyTime_integerAbsOutput : BitPolyTime integerAbsOutput := by
  unfold integerAbsOutput
  simpa only [Function.comp_def,pack,binaryCodec] using
    bitPolyTime_normalizedMagnitude.comp
      (bitPolyTime_positivePayload.pair bitPolyTime_negativePayload)

theorem integerAbsOutput_formula (bits : Binary) :
    integerAbsOutput bits = encodeNat (partsValue bits).natAbs := by
  simp only [integerAbsOutput,normalizedMagnitude,positiveDifference,negativeDifference,
    firstPayload_pack,secondPayload_pack,sumPayload_pack,differencePayload_pack,
    decode_encodeNat,partsValue,natAbs_difference]

def pairAbsOutput (bits : Binary) : Binary :=
  BinaryNaturalAddition.sumPayload
    (pack (integerAbsOutput bits) (integerAbsOutput (afterInteger bits)))

theorem bitPolyTime_pairAbsOutput : BitPolyTime pairAbsOutput := by
  unfold pairAbsOutput
  simpa only [Function.comp_def,pack,binaryCodec] using
    BinaryNaturalAddition.bitPolyTime_sumPayload.comp
      (bitPolyTime_integerAbsOutput.pair
        (bitPolyTime_integerAbsOutput.comp bitPolyTime_afterInteger))

theorem pairAbsOutput_formula (bits : Binary) :
    pairAbsOutput bits = encodeNat
      ((rawNumerator bits).1.natAbs + (rawNumerator bits).2.natAbs) := by
  simp only [pairAbsOutput,sumPayload_pack,integerAbsOutput_formula,decode_encodeNat]
  rfl

def sumOutput : (k : ℕ) → (Fin k → Binary → Binary) → Binary → Binary
  | 0, _, _ => encodeNat 0
  | k+1, f, bits => BinaryNaturalAddition.sumPayload
      (pack (f 0 bits) (sumOutput k (fun i => f i.succ) bits))

theorem bitPolyTime_sumOutput (k : ℕ) (f : Fin k → Binary → Binary)
    (hf : ∀ i, BitPolyTime (f i)) : BitPolyTime (sumOutput k f) := by
  induction k with
  | zero => exact bitPolyTime_const _
  | succ k ih =>
    change BitPolyTime (fun bits => BinaryNaturalAddition.sumPayload
      (pack (f 0 bits) (sumOutput k (fun i => f i.succ) bits)))
    simpa only [Function.comp_def,pack,binaryCodec] using
      BinaryNaturalAddition.bitPolyTime_sumPayload.comp
        ((hf 0).pair (ih (fun i => f i.succ) (fun i => hf i.succ)))

theorem sumOutput_formula (k : ℕ) (f : Fin k → Binary → Binary) (bits : Binary) :
    sumOutput k f bits = encodeNat (∑ i, decodeNat (f i bits)) := by
  induction k with
  | zero => simp [sumOutput]
  | succ k ih =>
    rw [sumOutput,sumPayload_pack,ih,decode_encodeNat,Fin.sum_univ_succ]

def matrixL1Data {d : ℕ} (A B : Data d) : ℕ :=
  ∑ k : Fin (d*d),
    let p := finProdFinEquiv.symm k
    ((A p.1 p.2).1 - (B p.1 p.2).1).natAbs +
      ((A p.1 p.2).2 - (B p.1 p.2).2).natAbs

def matrixL1Output (d : ℕ) : Binary → Binary :=
  sumOutput (d*d) (fun k => pairAbsOutput ∘
    entryOutput d (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 ∘ subtractOutput d)

theorem bitPolyTime_matrixL1Output (d : ℕ) : BitPolyTime (matrixL1Output d) :=
  bitPolyTime_sumOutput _ _ (fun k => bitPolyTime_pairAbsOutput.comp
    ((bitPolyTime_entryOutput d _ _).comp (bitPolyTime_subtractOutput d)))

theorem matrixL1Output_formula (d : ℕ) (bits : Binary) :
    matrixL1Output d bits = encodeNat
      (matrixL1Data (rawMatrix d (firstPayload bits)) (rawMatrix d (secondPayload bits))) := by
  rw [matrixL1Output,sumOutput_formula]
  simp only [Function.comp_apply,pairAbsOutput_formula,entryOutput_formula,
    subtractOutput_formula,rawMatrix_put,BinaryComplexFixedPrecisionIteration.rawNumerator_put,
    decode_encodeNat,Matrix.sub_apply,Prod.fst_sub,Prod.snd_sub]
  rfl

theorem matrixL1Output_encoded {d : ℕ} (A B : Data d) :
    matrixL1Output d (pack ((matrixCodec d).put A) ((matrixCodec d).put B)) =
      encodeNat (matrixL1Data A B) := by
  simp only [matrixL1Output_formula,firstPayload_pack,secondPayload_pack,rawMatrix_put]

/-- The smallest-score choice is a finite recursion on a fixed family. -/
def bestIndex : (k : ℕ) → (Fin (k+1) → ℕ) → Fin (k+1)
  | 0, _ => 0
  | k+1, s =>
      let j := bestIndex k (fun i => s i.succ)
      if s 0 ≤ s j.succ then 0 else j.succ

theorem bestIndex_min (k : ℕ) (s : Fin (k+1) → ℕ) (i : Fin (k+1)) :
    s (bestIndex k s) ≤ s i := by
  induction k with
  | zero => have hi : i=0 := Fin.eq_zero i; subst i; exact le_rfl
  | succ k ih =>
    dsimp only [bestIndex]
    split_ifs with h
    · refine Fin.cases le_rfl (fun j => h.trans (ih (fun i => s i.succ) j)) i
    · refine Fin.cases (Nat.le_of_lt (Nat.lt_of_not_ge h))
        (fun j => ih (fun i => s i.succ) j) i

def minimumOutput : (k : ℕ) → (Fin (k+1) → Binary → Binary) → Binary → Binary
  | 0, f, bits => f 0 bits
  | k+1, f, bits =>
      let tail := minimumOutput k (fun i => f i.succ) bits
      if decodeNat (f 0 bits) ≤ decodeNat tail then f 0 bits else tail

theorem bitPolyTime_minimumOutput (k : ℕ) (f : Fin (k+1) → Binary → Binary)
    (hf : ∀ i, BitPolyTime (f i)) : BitPolyTime (minimumOutput k f) := by
  induction k with
  | zero => exact hf 0
  | succ k ih =>
    have ht := ih (fun i => f i.succ) (fun i => hf i.succ)
    have hc := BinaryNaturalComparison.bitPolyTime_compareBlocks.comp ((hf 0).pair ht)
    have hc' : BitPolyTime (fun bits =>
        [decide (decodeNat (f 0 bits) ≤ decodeNat (minimumOutput k (fun i => f i.succ) bits))]) := by
      change BitPolyTime (fun bits => BinaryNaturalComparison.compareBlocks
        (pack (f 0 bits) (minimumOutput k (fun i => f i.succ) bits))) at hc
      simpa only [BinaryNaturalDivision.compareBlocks_pack] using hc
    exact hc'.ite (hf 0) ht

theorem minimumOutput_decode (k : ℕ) (f : Fin (k+1) → Binary → Binary) (bits : Binary) :
    decodeNat (minimumOutput k f bits) =
      decodeNat (f (bestIndex k (fun i => decodeNat (f i bits))) bits) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [minimumOutput,bestIndex]
    rw [ih]
    split_ifs
    · rfl
    · exact ih (fun i => f i.succ)

def indexOutput : (k : ℕ) → (Fin (k+1) → Binary → Binary) → Binary → Binary
  | 0, _, _ => encodeNat 0
  | k+1, f, bits =>
      let tail := minimumOutput k (fun i => f i.succ) bits
      if decodeNat (f 0 bits) ≤ decodeNat tail then encodeNat 0
      else BinaryNaturalAddition.sumPayload
        (pack (indexOutput k (fun i => f i.succ) bits) (encodeNat 1))

theorem bitPolyTime_indexOutput (k : ℕ) (f : Fin (k+1) → Binary → Binary)
    (hf : ∀ i, BitPolyTime (f i)) : BitPolyTime (indexOutput k f) := by
  induction k with
  | zero => exact bitPolyTime_const _
  | succ k ih =>
    have ht := bitPolyTime_minimumOutput k (fun i => f i.succ) (fun i => hf i.succ)
    have hc := BinaryNaturalComparison.bitPolyTime_compareBlocks.comp ((hf 0).pair ht)
    have hc' : BitPolyTime (fun bits =>
        [decide (decodeNat (f 0 bits) ≤ decodeNat (minimumOutput k (fun i => f i.succ) bits))]) := by
      change BitPolyTime (fun bits => BinaryNaturalComparison.compareBlocks
        (pack (f 0 bits) (minimumOutput k (fun i => f i.succ) bits))) at hc
      simpa only [BinaryNaturalDivision.compareBlocks_pack] using hc
    have hs := BinaryNaturalAddition.bitPolyTime_sumPayload.comp
      ((ih (fun i => f i.succ) (fun i => hf i.succ)).pair (bitPolyTime_const (encodeNat 1)))
    exact hc'.ite (bitPolyTime_const _) hs

theorem indexOutput_formula (k : ℕ) (f : Fin (k+1) → Binary → Binary) (bits : Binary) :
    indexOutput k f bits = encodeNat (bestIndex k (fun i => decodeNat (f i bits))).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [indexOutput,bestIndex]
    rw [minimumOutput_decode]
    split_ifs
    · rfl
    · rw [sumPayload_pack,ih,decode_encodeNat,decode_encodeNat]
      rfl

def candidateOutput {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (ha : AlgebraicMatrix A)
    (bits : Binary) : Binary :=
  matrixL1Output d (pack (secondPayload bits)
    (BinaryFixedAlgebraicMatrix.fixedMatrixOutput A ha (firstPayload bits)))

theorem bitPolyTime_candidateOutput {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (ha : AlgebraicMatrix A) : BitPolyTime (candidateOutput A ha) := by
  unfold candidateOutput
  simpa only [Function.comp_def,pack,binaryCodec] using (bitPolyTime_matrixL1Output d).comp
    (bitPolyTime_secondPayload.pair
      ((BinaryFixedAlgebraicMatrix.bitPolyTime_fixedMatrixOutput A ha).comp bitPolyTime_firstPayload))

theorem candidateOutput_formula {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (ha : AlgebraicMatrix A) (bits : Binary) :
    candidateOutput A ha bits = encodeNat (matrixL1Data (rawMatrix d (secondPayload bits))
      (BinaryFixedAlgebraicMatrix.fixedMatrixData A ha (firstPayload bits).length)) := by
  simp only [candidateOutput,matrixL1Output_formula,firstPayload_pack,secondPayload_pack,
    BinaryFixedAlgebraicMatrix.fixedMatrixOutput_raw]

end
end AdditiveDichotomyRebuild.BinaryNativeFiniteWordNet
