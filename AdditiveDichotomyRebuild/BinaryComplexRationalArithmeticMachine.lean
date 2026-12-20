import AdditiveDichotomyRebuild.BinaryComplexRationalArithmeticCodec

/-! Concrete single-step complex rational bit algorithms assembled from the
verified signed-integer and natural machines, including all framing costs. -/
namespace AdditiveDichotomyRebuild.BinaryComplexRationalArithmetic
open ComputationalBitModel Computability BinaryIntegerArithmetic BinaryIntegerPolynomial
open BinaryNaturalPower (pack productPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryNaturalMultiplication
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Sign reversal is implemented by the actual signed multiplication machine. -/
def negateFunction (f : Binary → Binary) : Binary → Binary :=
  multiplyFunctions (fun _ => integerCodec.put (-1)) f

theorem bitPolyTime_negateFunction {f : Binary → Binary} (hf : BitPolyTime f) :
    BitPolyTime (negateFunction f) :=
  bitPolyTime_multiplyFunctions (bitPolyTime_const (integerCodec.put (-1))) hf

theorem negateFunction_formula (f : Binary → Binary) (bits : Binary) :
    negateFunction f bits = integerCodec.put (-partsValue (f bits)) := by
  simp only [negateFunction, multiplyFunctions_formula, partsValue_integerCodec_put, neg_one_mul]

/-- A natural payload becomes a nonnegative integer through the real
positive/negative-part normalization machine. -/
def denominatorInteger (bits : Binary) : Binary :=
  normalizePair (pack (denominatorPayload bits) (encodeNat 0))

theorem bitPolyTime_denominatorInteger : BitPolyTime denominatorInteger :=
  bitPolyTime_normalizePair.comp
    (bitPolyTime_denominatorPayload.pair (bitPolyTime_const (encodeNat 0)))

theorem denominatorInteger_formula (bits : Binary) :
    denominatorInteger bits = integerCodec.put (decodeNat (denominatorPayload bits) : ℤ) := by
  simp [denominatorInteger, normalizePair_pack]

/-- The output fields are physically concatenated, with the natural payload
framed once as the denominator codec. -/
def assemble (re im den : Binary → Binary) (bits : Binary) : Binary :=
  re bits ++ (im bits ++ block (den bits))

theorem bitPolyTime_assemble {re im den : Binary → Binary}
    (hr : BitPolyTime re) (hi : BitPolyTime im) (hd : BitPolyTime den) :
    BitPolyTime (assemble re im den) :=
  hr.append (hi.append (BinaryCodecMachine.bitPolyTime_block.comp hd))

def productDenominator (bits : Binary) : Binary :=
  productPayload (pack (denominatorPayload bits) (denominatorPayload (afterData bits)))

def squareDenominator (bits : Binary) : Binary :=
  productPayload (pack (denominatorPayload bits) (denominatorPayload bits))

def canonicalDenominator (bits : Binary) : Binary :=
  productPayload (pack (denominatorPayload bits) (encodeNat 1))

theorem bitPolyTime_productDenominator : BitPolyTime productDenominator :=
  bitPolyTime_productPayload.comp
    (bitPolyTime_denominatorPayload.pair (bitPolyTime_denominatorPayload.comp bitPolyTime_afterData))

theorem bitPolyTime_squareDenominator : BitPolyTime squareDenominator :=
  bitPolyTime_productPayload.comp (bitPolyTime_denominatorPayload.pair bitPolyTime_denominatorPayload)

theorem bitPolyTime_canonicalDenominator : BitPolyTime canonicalDenominator :=
  bitPolyTime_productPayload.comp
    (bitPolyTime_denominatorPayload.pair (bitPolyTime_const (encodeNat 1)))

def addReal : Binary → Binary :=
  addFunctions (multiplyFunctions id (denominatorInteger ∘ afterData))
    (multiplyFunctions afterData denominatorInteger)

def addImag : Binary → Binary :=
  addFunctions (multiplyFunctions afterInteger (denominatorInteger ∘ afterData))
    (multiplyFunctions (afterInteger ∘ afterData) denominatorInteger)

def multiplyReal : Binary → Binary :=
  addFunctions (multiplyFunctions id afterData)
    (negateFunction (multiplyFunctions afterInteger (afterInteger ∘ afterData)))

def multiplyImag : Binary → Binary :=
  addFunctions (multiplyFunctions id (afterInteger ∘ afterData))
    (multiplyFunctions afterInteger afterData)

def normSqReal : Binary → Binary :=
  addFunctions (multiplyFunctions id id) (multiplyFunctions afterInteger afterInteger)

def canonicalReal : Binary → Binary := addFunctions id (fun _ => integerCodec.put 0)

def addOutput : Binary → Binary := assemble addReal addImag productDenominator

def multiplyOutput : Binary → Binary := assemble multiplyReal multiplyImag productDenominator

def conjugateOutput : Binary → Binary :=
  assemble canonicalReal (negateFunction afterInteger) canonicalDenominator

def normSqOutput : Binary → Binary :=
  assemble normSqReal (fun _ => integerCodec.put 0) squareDenominator

theorem bitPolyTime_addReal : BitPolyTime addReal :=
  bitPolyTime_addFunctions
    (bitPolyTime_multiplyFunctions bitPolyTime_id (bitPolyTime_denominatorInteger.comp bitPolyTime_afterData))
    (bitPolyTime_multiplyFunctions bitPolyTime_afterData bitPolyTime_denominatorInteger)

theorem bitPolyTime_addImag : BitPolyTime addImag :=
  bitPolyTime_addFunctions
    (bitPolyTime_multiplyFunctions bitPolyTime_afterInteger
      (bitPolyTime_denominatorInteger.comp bitPolyTime_afterData))
    (bitPolyTime_multiplyFunctions (bitPolyTime_afterInteger.comp bitPolyTime_afterData)
      bitPolyTime_denominatorInteger)

theorem bitPolyTime_multiplyReal : BitPolyTime multiplyReal :=
  bitPolyTime_addFunctions
    (bitPolyTime_multiplyFunctions bitPolyTime_id bitPolyTime_afterData)
    (bitPolyTime_negateFunction (bitPolyTime_multiplyFunctions bitPolyTime_afterInteger
      (bitPolyTime_afterInteger.comp bitPolyTime_afterData)))

theorem bitPolyTime_multiplyImag : BitPolyTime multiplyImag :=
  bitPolyTime_addFunctions
    (bitPolyTime_multiplyFunctions bitPolyTime_id (bitPolyTime_afterInteger.comp bitPolyTime_afterData))
    (bitPolyTime_multiplyFunctions bitPolyTime_afterInteger bitPolyTime_afterData)

theorem bitPolyTime_normSqReal : BitPolyTime normSqReal :=
  bitPolyTime_addFunctions (bitPolyTime_multiplyFunctions bitPolyTime_id bitPolyTime_id)
    (bitPolyTime_multiplyFunctions bitPolyTime_afterInteger bitPolyTime_afterInteger)

theorem bitPolyTime_canonicalReal : BitPolyTime canonicalReal :=
  bitPolyTime_addFunctions bitPolyTime_id (bitPolyTime_const (integerCodec.put 0))

/-- Each endpoint is a total real finite machine with one polynomial runtime
bound on every raw bitstring, including malformed encodings. -/
theorem bitPolyTime_addOutput : BitPolyTime addOutput :=
  bitPolyTime_assemble bitPolyTime_addReal bitPolyTime_addImag bitPolyTime_productDenominator

theorem bitPolyTime_multiplyOutput : BitPolyTime multiplyOutput :=
  bitPolyTime_assemble bitPolyTime_multiplyReal bitPolyTime_multiplyImag bitPolyTime_productDenominator

theorem bitPolyTime_conjugateOutput : BitPolyTime conjugateOutput :=
  bitPolyTime_assemble bitPolyTime_canonicalReal
    (bitPolyTime_negateFunction bitPolyTime_afterInteger) bitPolyTime_canonicalDenominator

theorem bitPolyTime_normSqOutput : BitPolyTime normSqOutput :=
  bitPolyTime_assemble bitPolyTime_normSqReal (bitPolyTime_const (integerCodec.put 0))
    bitPolyTime_squareDenominator

theorem addOutput_formula (bits : Binary) :
    addOutput bits = codec.put (addData (rawData bits) (rawData (afterData bits))) := by
  simp only [addOutput, assemble, addReal, addImag, productDenominator, addFunctions_formula,
    multiplyFunctions_formula, denominatorInteger_formula, productPayload_pack,
    addData, rawData, codec_put, Function.comp_apply, id_eq, partsValue_integerCodec_put]
  rfl

theorem multiplyOutput_formula (bits : Binary) :
    multiplyOutput bits = codec.put (multiplyData (rawData bits) (rawData (afterData bits))) := by
  simp only [multiplyOutput, assemble, multiplyReal, multiplyImag, productDenominator,
    addFunctions_formula, multiplyFunctions_formula, negateFunction_formula,
    productPayload_pack, multiplyData, rawData, codec_put, sub_eq_add_neg, Function.comp_apply, id_eq,
    partsValue_integerCodec_put]
  rfl

theorem conjugateOutput_formula (bits : Binary) :
    conjugateOutput bits = codec.put (conjugateData (rawData bits)) := by
  simp only [conjugateOutput, assemble, canonicalReal, canonicalDenominator, addFunctions_formula,
    negateFunction_formula, productPayload_pack, conjugateData, rawData, codec_put, id_eq,
    partsValue_integerCodec_put, decode_encodeNat, mul_one, add_zero]
  rfl

theorem normSqOutput_formula (bits : Binary) :
    normSqOutput bits = codec.put (normSqData (rawData bits)) := by
  simp only [normSqOutput, assemble, normSqReal, squareDenominator, addFunctions_formula,
    multiplyFunctions_formula, productPayload_pack, normSqData, rawData, codec_put, id_eq,
    partsValue_integerCodec_put]
  rfl

end
end AdditiveDichotomyRebuild.BinaryComplexRationalArithmetic
