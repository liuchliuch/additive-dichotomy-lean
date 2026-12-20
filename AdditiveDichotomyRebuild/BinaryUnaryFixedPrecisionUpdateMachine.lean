import AdditiveDichotomyRebuild.BinaryUnaryFixedPrecisionUpdateCore

namespace AdditiveDichotomyRebuild.BinaryUnaryFixedPrecisionUpdate
noncomputable section
open ComputationalBitModel BinaryComplexFixedPrecision BinaryIntegerArithmetic
open BinaryIntegerPolynomial BinaryBlockDecoderMachine
open BinaryNaturalDivision (bitPolyTime_const)
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- Re-encode the first numerator pair through the actual signed addition
machines, removing any suffix before further concatenation. -/
def canonicalPair (bits : Binary) : Binary :=
  addFunctions id (fun _ => integerCodec.put 0) bits ++
    addFunctions afterInteger (fun _ => integerCodec.put 0) bits

def addPairFunctions (f g : Binary → Binary) (bits : Binary) : Binary :=
  addFunctions f g bits ++
    addFunctions (afterInteger ∘ f) (afterInteger ∘ g) bits

def multiplyPairFunctions (f g clock : Binary → Binary) (bits : Binary) : Binary :=
  BinaryComplexFixedPrecision.multiplyOutput (canonicalPair (f bits) ++
    (canonicalPair (g bits) ++ block (clock bits)))

def skipPairs : ℕ → Binary → Binary
  | 0 => id
  | k+1 => skipPairs k ∘ afterPair

def unaryClock (bits : Binary) : Binary := firstPayload (skipPairs 6 bits)

def rowOutput (p q : ℕ) : Binary → Binary :=
  addPairFunctions
    (multiplyPairFunctions (skipPairs p) (skipPairs 4) unaryClock)
    (multiplyPairFunctions (skipPairs q) (skipPairs 5) unaryClock)

def updateOutput (bits : Binary) : Binary := rowOutput 0 1 bits ++ rowOutput 2 3 bits

def rawMatrix (bits : Binary) : MatrixData :=
  ((rawNumerator bits,rawNumerator (skipPairs 1 bits)),
    (rawNumerator (skipPairs 2 bits),rawNumerator (skipPairs 3 bits)))

def rawVector (bits : Binary) : VectorData :=
  (rawNumerator (skipPairs 4 bits),rawNumerator (skipPairs 5 bits))

theorem bitPolyTime_canonicalPair : BitPolyTime canonicalPair :=
  (bitPolyTime_addFunctions bitPolyTime_id (bitPolyTime_const (integerCodec.put 0))).append
    (bitPolyTime_addFunctions bitPolyTime_afterInteger (bitPolyTime_const (integerCodec.put 0)))

theorem bitPolyTime_addPairFunctions {f g : Binary → Binary}
    (hf : BitPolyTime f) (hg : BitPolyTime g) : BitPolyTime (addPairFunctions f g) :=
  (bitPolyTime_addFunctions hf hg).append
    (bitPolyTime_addFunctions (bitPolyTime_afterInteger.comp hf)
      (bitPolyTime_afterInteger.comp hg))

theorem bitPolyTime_multiplyPairFunctions {f g clock : Binary → Binary}
    (hf : BitPolyTime f) (hg : BitPolyTime g) (hc : BitPolyTime clock) :
    BitPolyTime (multiplyPairFunctions f g clock) :=
  BinaryComplexFixedPrecision.bitPolyTime_multiplyOutput.comp ((bitPolyTime_canonicalPair.comp hf).append
    ((bitPolyTime_canonicalPair.comp hg).append (BinaryCodecMachine.bitPolyTime_block.comp hc)))

theorem bitPolyTime_skipPairs (k : ℕ) : BitPolyTime (skipPairs k) := by
  induction k with
  | zero => exact bitPolyTime_id
  | succ k ih => exact ih.comp bitPolyTime_afterPair

attribute [irreducible] skipPairs

theorem bitPolyTime_unaryClock : BitPolyTime unaryClock :=
  bitPolyTime_firstPayload.comp (bitPolyTime_skipPairs 6)

theorem bitPolyTime_rowOutput (p q : ℕ) : BitPolyTime (rowOutput p q) :=
  bitPolyTime_addPairFunctions
    (bitPolyTime_multiplyPairFunctions (bitPolyTime_skipPairs p)
      (bitPolyTime_skipPairs 4) bitPolyTime_unaryClock)
    (bitPolyTime_multiplyPairFunctions (bitPolyTime_skipPairs q)
      (bitPolyTime_skipPairs 5) bitPolyTime_unaryClock)

/-- A concrete finite-machine polynomial runtime for the full unary update,
including all six input extractions and output framing. -/
theorem bitPolyTime_updateOutput : BitPolyTime updateOutput :=
  (bitPolyTime_rowOutput 0 1).append (bitPolyTime_rowOutput 2 3)

theorem canonicalPair_formula (bits : Binary) :
    canonicalPair bits = pairCodec.put (rawNumerator bits) := by
  simp only [canonicalPair,addFunctions_formula,partsValue_integerCodec_put,add_zero,
    pairCodec,Codec.pair,rawNumerator,id_eq]

theorem addPairFunctions_formula (f g : Binary → Binary) (bits : Binary) :
    addPairFunctions f g bits = pairCodec.put (add (rawNumerator (f bits))
      (rawNumerator (g bits))) := by
  simp only [addPairFunctions,addFunctions_formula,Function.comp_apply,
    pairCodec,Codec.pair,rawNumerator,add]

@[simp] theorem rawNumerator_pair_put (a : Numerator) : rawNumerator (pairCodec.put a) = a :=
  (pairCodec_get_components _ [] a (by simpa using pairCodec.get_put a [])).1

theorem multiplyPairFunctions_formula (f g clock : Binary → Binary) (bits : Binary) :
    multiplyPairFunctions f g clock bits = pairCodec.put
      (multiply (rawNumerator (f bits)) (rawNumerator (g bits)) (clock bits).length) := by
  rw [multiplyPairFunctions,canonicalPair_formula,canonicalPair_formula,BinaryComplexFixedPrecision.multiplyOutput_on_encoded]

theorem rowOutput_formula (p q : ℕ) (bits : Binary) :
    rowOutput p q bits = pairCodec.put (rowUpdate
      (rawNumerator (skipPairs p bits),rawNumerator (skipPairs q bits))
      (rawVector bits) (unaryClock bits).length) := by
  simp only [rowOutput,addPairFunctions_formula,multiplyPairFunctions_formula,
    rawNumerator_pair_put,rowUpdate,rawVector]

/-- Total canonical output semantics, even for malformed input words. -/
theorem updateOutput_formula (bits : Binary) :
    updateOutput bits = vectorCodec.put
      (update (rawMatrix bits) (rawVector bits) (unaryClock bits).length) := by
  simp only [updateOutput,rowOutput_formula,vectorCodec,Codec.pair,update,
    rawMatrix,skipPairs,Function.comp_apply,id_eq]

end
end AdditiveDichotomyRebuild.BinaryUnaryFixedPrecisionUpdate
