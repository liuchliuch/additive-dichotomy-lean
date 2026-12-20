import AdditiveDichotomyRebuild.BinaryAlgebraicUnaryUpdateCore

/-! A fixed algebraic unary unitary compiled to an actual common-precision
bit update. Input is `pack clock vectorCode`, with the state's two numerator
pairs interpreted at exponent `clock.length + 2`. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicUnaryUpdate
noncomputable section
open GateSemantics ComputationalBitModel BinaryAlgebraicComplexFixedPrecision
open BinaryComplexFixedPrecision BinaryUnaryFixedPrecisionUpdate
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- Four independently certified algebraic entries at their shared exponent. -/
def matrixOutput (V : UnaryFrame) (ha : ∀ b c, IsAlgebraic ℚ (V.matrix b c))
    (clock : Binary) : Binary :=
  (pairOutput (V.matrix 0 0) (ha 0 0) clock ++ pairOutput (V.matrix 0 1) (ha 0 1) clock) ++
    (pairOutput (V.matrix 1 0) (ha 1 0) clock ++ pairOutput (V.matrix 1 1) (ha 1 1) clock)

def extendClock (clock : Binary) : Binary := clock ++ [true,true]

@[simp] theorem extendClock_length (clock : Binary) :
    (extendClock clock).length = clock.length+2 := by simp [extendClock]

def output (V : UnaryFrame) (ha : ∀ b c, IsAlgebraic ℚ (V.matrix b c))
    (bits : Binary) : Binary :=
  updateOutput (matrixOutput V ha (firstPayload bits) ++
    (secondPayload bits ++ block (extendClock (firstPayload bits))))

theorem bitPolyTime_matrixOutput (V : UnaryFrame)
    (ha : ∀ b c, IsAlgebraic ℚ (V.matrix b c)) : BitPolyTime (matrixOutput V ha) :=
  ((bitPolyTime_pairOutput (V.matrix 0 0) (ha 0 0)).append
    (bitPolyTime_pairOutput (V.matrix 0 1) (ha 0 1))).append
    ((bitPolyTime_pairOutput (V.matrix 1 0) (ha 1 0)).append
      (bitPolyTime_pairOutput (V.matrix 1 1) (ha 1 1)))

theorem bitPolyTime_extendClock : BitPolyTime extendClock :=
  BinarySuffixMachine.bitPolyTime_append_fixed _

/-- The complete machine is internally compiled from fixed algebraic
constant machines, prefix decoders, framing and the rounded unary kernel. -/
theorem bitPolyTime_output (V : UnaryFrame)
    (ha : ∀ b c, IsAlgebraic ℚ (V.matrix b c)) : BitPolyTime (output V ha) :=
  bitPolyTime_updateOutput.comp
    (((bitPolyTime_matrixOutput V ha).comp bitPolyTime_firstPayload).append
      (bitPolyTime_secondPayload.append
        (BinaryCodecMachine.bitPolyTime_block.comp
          (bitPolyTime_extendClock.comp bitPolyTime_firstPayload))))

theorem matrixOutput_formula (V : UnaryFrame)
    (ha : ∀ b c, IsAlgebraic ℚ (V.matrix b c)) (clock : Binary) :
    matrixOutput V ha clock = matrixCodec.put (matrixNumerators V ha clock.length) := by
  simp only [matrixOutput,pairOutput_formula,matrixCodec,vectorCodec,Codec.pair,matrixNumerators]

/-- The operand is read from the original supplied vector code, then the
matrix table and common clock are passed to the actual integer update. -/
theorem output_on_pack (V : UnaryFrame)
    (ha : ∀ b c, IsAlgebraic ℚ (V.matrix b c)) (clock : Binary) (v : VectorData) :
    output V ha (pack clock (vectorCodec.put v)) =
      vectorCodec.put (updatedNumerators V ha clock.length v) := by
  rw [output,firstPayload_pack,secondPayload_pack,matrixOutput_formula]
  have h := updateOutput_on_encoded (matrixNumerators V ha clock.length) v (extendClock clock) []
  simpa only [List.append_nil,extendClock_length,updatedNumerators] using h

/-- Canonical output with the sharp split between integer-rounding error
and the operator error of the internally approximated true unary matrix. -/
theorem output_correct (V : UnaryFrame)
    (ha : ∀ b c, IsAlgebraic ℚ (V.matrix b c)) (clock : Binary) (v : VectorData) :
    vectorCodec.decode (output V ha (pack clock (vectorCodec.put v))) =
      some (updatedNumerators V ha clock.length v) ∧
    ‖vectorValue (updatedNumerators V ha clock.length v) (clock.length+2) -
      Matrix.toEuclideanLin V.matrix (vectorValue v (clock.length+2))‖ ≤
        8/(2:ℝ)^(clock.length+2) + (4*delta clock.length)*‖vectorValue v (clock.length+2)‖ := by
  rw [output_on_pack,vectorCodec.decode_put]
  exact ⟨rfl,updatedNumerators_error V ha clock.length v⟩

/-- Coarse uniform error convenient for finite circuit iteration. -/
theorem output_error_coarse (V : UnaryFrame)
    (ha : ∀ b c, IsAlgebraic ℚ (V.matrix b c)) (clock : Binary) (v : VectorData) :
    ∃ out : VectorData,
      vectorCodec.decode (output V ha (pack clock (vectorCodec.put v))) = some out ∧
      ‖vectorValue out (clock.length+2) -
        Matrix.toEuclideanLin V.matrix (vectorValue v (clock.length+2))‖ ≤
          (4*delta clock.length)*(‖vectorValue v (clock.length+2)‖+1) := by
  refine ⟨updatedNumerators V ha clock.length v,?_,
    updatedNumerators_error_coarse V ha clock.length v⟩
  rw [output_on_pack]
  exact vectorCodec.decode_put _

end
end AdditiveDichotomyRebuild.BinaryAlgebraicUnaryUpdate
