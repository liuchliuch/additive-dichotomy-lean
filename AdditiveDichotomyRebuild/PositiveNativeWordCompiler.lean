import AdditiveDichotomyRebuild.PositiveNativeInverseSearch
import AdditiveDichotomyRebuild.PositiveNativeWordSubstitutionMachine

/-! Fully effective elimination of adjoints at a fixed native width. The
input supplies an accuracy clock and an original signed word. Physical size
sets the individual inverse accuracy before the original positive gates are
written to the circuit codec. -/
namespace AdditiveDichotomyRebuild.PositiveNativeWordCompiler
open GateSemantics ComputationalBitModel PositiveNativeWordCodec
open PositiveWordSubstitution PositiveNativeInverseSearch PositiveNativeWordSubstitutionMachine
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def parameterClock (bits : Binary) : Binary :=
  BinaryUnaryClockMultiplication.multiplyClocks
    (pack (secondPayload bits ++ [true]) (firstPayload bits ++ [true]))

theorem bitPolyTime_parameterClock : BitPolyTime parameterClock := by
  unfold parameterClock
  simpa only [Function.comp_def, pack, binaryCodec] using
    BinaryUnaryClockMultiplication.bitPolyTime_multiplyClocks.comp
      ((bitPolyTime_secondPayload.append (bitPolyTime_const [true])).pair
        (bitPolyTime_firstPayload.append (bitPolyTime_const [true])))

@[simp] theorem parameterClock_length (r word : Binary) :
    (parameterClock (pack r word)).length = (word.length+1)*(r.length+1) := by
  simp [parameterClock]

def compileOutput (G : GateLibrary) (n : ℕ) (bits : Binary) : Binary :=
  substituteOutput G n (inverseClock G) (pack (parameterClock bits) (secondPayload bits))

theorem bitPolyTime_compileOutput (G : GateLibrary) (n : ℕ) :
    BitPolyTime (compileOutput G n) := by
  unfold compileOutput
  simpa only [Function.comp_def, pack, binaryCodec] using
    (bitPolyTime_substituteOutput G n (inverseClock G) (bitPolyTime_inverseClock G)).comp
      (bitPolyTime_parameterClock.pair bitPolyTime_secondPayload)

def compiledCircuit {G : GateLibrary} {n : ℕ} (r : Binary) (w : SignedWord G n) : Circuit G n :=
  substitute (fun g => (inverseClock G g (parameterClock (pack r (encodeSignedWord w)))).length) w

@[simp] theorem compileOutput_encoded {G : GateLibrary} {n : ℕ} (r : Binary) (w : SignedWord G n) :
    compileOutput G n (pack r (encodeSignedWord w)) = encodeCircuit (compiledCircuit r w) := by
  simp only [compileOutput, secondPayload_pack, substituteOutput_encoded, compiledCircuit]

@[simp] theorem compileOutput_decodes {G : GateLibrary} {n : ℕ} (r : Binary) (w : SignedWord G n) :
    decodeCircuit G n (compileOutput G n (pack r (encodeSignedWord w))) = some (compiledCircuit r w) := by
  rw [compileOutput_encoded, decode_encode_circuit]

/-- The returned positive circuit approximates the entire signed-word
operator on the original ordered placements. -/
theorem compiledCircuit_error {G : GateLibrary} {n : ℕ} (r : Binary) (w : SignedWord G n) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)
        (evaluate (compiledCircuit r w) - evaluateSigned w)‖ ≤ 1 / ((r.length:ℝ)+1) := by
  let c := parameterClock (pack r (encodeSignedWord w))
  have hc : c.length = ((encodeSignedWord w).length+1)*(r.length+1) := parameterClock_length _ _
  have hcpos : 0 < c.length := by rw [hc]; positivity
  have he := substitute_error_le (fun g => (inverseClock G g c).length)
    (δ := 1 / (c.length:ℝ)) (by positivity)
    (fun g p => (inverseClock_correct G g c hcpos).2.2 n p) w
  apply he.trans
  rw [hc, Nat.cast_mul]
  push_cast
  have hw : (w.length:ℝ) ≤ ((encodeSignedWord w).length:ℝ)+1 := by
    have hn : w.length ≤ (encodeSignedWord w).length+1 :=
      (signedWord_length_le_encoding_length w).trans (Nat.le_succ _)
    exact_mod_cast hn
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_right hw (by positivity)

end
end AdditiveDichotomyRebuild.PositiveNativeWordCompiler
