import AdditiveDichotomyRebuild.NativeCompilerStages

/-! The physical node clock supplies the complete precision budget for the
base case. The actual rescale step feeds a same-exponent matrix into the
finite net, and the literal selected native word satisfies the initial error
schedule. -/
namespace AdditiveDichotomyRebuild.NativeCompilerStages

open GateSemantics ComputationalBitModel PositiveWordSubstitution PositiveNativeWordCodec
open NativeCompilerClocks NativeCompilerAccuracy CommutatorRefinementSchedule
open BinaryFixedComplexMatrix BinaryFiniteAlgebraicMatrixLog NativeLocalMatrixLog
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open FixedMatrixLogPrecision (δ)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {G : GateLibrary} {n : ℕ} {H : Submonoid (QubitMatrix n)}
  {hclosed : IsClosed (H : Set (QubitMatrix n))}
variable (p : Configuration G n H hclosed)

theorem precision_length_of_le (context depth : Binary)
    (hdepth : depth.length ≤ refinementDepth context.length) :
    (precision p context depth).length =
      precisionBase p * (context.length+1) * 16^depth.length :=
  nodePrecisionClock_length_of_le _ _ _ hdepth

theorem precision_length_congr (context : Binary) {d e : Binary}
    (hlen : d.length = e.length) :
    (precision p context d).length = (precision p context e).length := by
  simp only [precision,nodePrecisionClock_length,hlen]

theorem precision_ge_base (context depth : Binary) :
    precisionBase p ≤ (precision p context depth).length := by
  rw [precision,nodePrecisionClock_length]
  exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem precision_ge_schedule (context depth : Binary)
    (hdepth : depth.length ≤ refinementDepth context.length) :
    startBits p+depth.length+1 ≤ (precision p context depth).length := by
  have hs := (precisionBase_spec p _ le_rfl).1
  have hb : 1 ≤ precisionBase p := by omega
  have hlen := hdepth.trans (refinementDepth_le context.length)
  have hmul := Nat.mul_le_mul_right context.length hb
  have hfirst : startBits p+depth.length+1 ≤ precisionBase p*(context.length+1) := by
    rw [Nat.mul_succ]
    omega
  rw [precision_length_of_le p context depth hdepth]
  exact hfirst.trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem precision_delta_le_half_schedule (context depth : Binary)
    (hdepth : depth.length ≤ refinementDepth context.length) :
    δ (precision p context depth).length ≤ δ (startBits p+depth.length)/2 := by
  rw [← delta_succ]
  exact NativeWordCoordinateComputation.delta_mono _ _ (precision_ge_schedule p context depth hdepth)

theorem precision_length_parent (context depth : Binary)
    (hparent : depth.length+1 ≤ refinementDepth context.length) :
    (precision p context (false::depth)).length =
      16*(precision p context depth).length := by
  have hdepth : depth.length ≤ refinementDepth context.length := by omega
  rw [precision_length_of_le p context (false::depth) hparent,
    precision_length_of_le p context depth hdepth, List.length_cons, pow_succ]
  ring

theorem baseClock_length (context target : Binary) :
    (baseClock p (pack context target)).length = (precision p context []).length := by
  rw [baseClock,firstPayload_pack]

theorem baseInput_clock (context target : Binary) :
    firstPayload (baseInput p (pack context target)) = precision p context [] := by
  simp only [baseInput,baseClock,firstPayload_pack]

theorem base_length_le (bits : Binary) :
    (base p bits).length ≤ (initialNet p).encodingLengthBound :=
  BinaryNativeFiniteWordNet.netOutput_length_le G n H hclosed p.unitary_mem p.dense
    (startingError p) (startingError_pos p) (baseInput p bits)

theorem baseInput_target_error (context target : Binary) :
    operatorNorm (BinaryNativeFiniteWordNet.targetValue n (baseInput p (pack context target)) -
        targetValue n target) ≤
      2*(dimension n:ℝ)^2*δ ((precision p context []).length+2) := by
  let q := (precision p context []).length+2
  let A := rawMatrix (dimension n) (secondPayload target)
  let inputPrecision := (firstPayload target).length
  let B := rescaleData A inputPrecision q
  have hrescale : baseInput p (pack context target) =
      pack (precision p context []) ((matrixCodec (dimension n)).put B) := by
    simp only [baseInput,baseClock,firstPayload_pack,secondPayload_pack,rescaleOutput_formula,
      BinaryFixedComplexMatrix.request,clockField,leftField,rightField,List.length_append,
      List.length_cons,List.length_nil,Nat.zero_add,B,A,q,inputPrecision]
  rw [hrescale,BinaryNativeFiniteWordNet.targetValue_pack]
  change operatorNorm (unindexedValue (Bits n) B q - unindexedValue (Bits n) A inputPrecision) ≤
    2*(dimension n:ℝ)^2*δ q
  have hn := StarAlgEquiv.norm_map (indexEquiv (Bits n))
    (unindexedValue (Bits n) B q - unindexedValue (Bits n) A inputPrecision)
  rw [map_sub,indexEquiv_unindexedValue,indexEquiv_unindexedValue] at hn
  rw [operatorNorm_eq,← hn,← operatorNorm_eq,δ,mul_one_div]
  exact rescaleData_operator_error A inputPrecision q

theorem base_correct (context target : Binary) (U : QubitMatrix n) (hU : U ∈ H)
    (herr : operatorNorm (targetValue n target-U) ≤ δ (precision p context []).length) :
    ∃ w : SignedWord G n, base p (pack context target) = encodeSignedWord w ∧
      evaluateSigned w ∈ H ∧ operatorNorm (evaluateSigned w-U) ≤ startingError p ∧
      w.length ≤ (initialNet p).lengthBound := by
  have hq := precisionBase_spec p _ (precision_ge_base p context [])
  have hb := baseInput_target_error p context target
  rw [operatorNorm_eq] at hb herr
  have hinput : ‖BinaryNativeFiniteWordNet.targetValue n (baseInput p (pack context target))-U‖ ≤
      BinaryNativeFiniteWordNet.inputTolerance n (startingError p) := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (targetValue n target) _).trans
    exact (add_le_add hb herr).trans (by rw [add_comm]; exact hq.2.2.2.1)
  have hclock : BinaryNativeFiniteWordNet.minimumPrecision n (startingError p) (startingError_pos p) ≤
      (firstPayload (baseInput p (pack context target))).length := by
    rw [baseInput_clock]
    exact hq.2.2.1
  simpa only [base,Function.comp_apply,initialNet,operatorNorm_eq] using
    BinaryNativeFiniteWordNet.netOutput_correct G n H hclosed p.unitary_mem p.dense
      (startingError p) (startingError_pos p) (baseInput p (pack context target)) U hU hclock hinput

end
end AdditiveDichotomyRebuild.NativeCompilerStages
