import AdditiveDichotomyRebuild.NativeEffectiveScalarArithmetic

/-! Reciprocal approximation by actual signed integer division. A fixed
separation bound controls the operand precision. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveCleanControl

open ComputationalBitModel Computability BinaryDyadicFixedPrecision
open BinaryIntegerArithmetic BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryIntegerPolynomial (partsValue_integerCodec_put)
open BinaryNaturalPower (pack bitPolyTime_powerPayload powerPayload powerPayload_formula secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryBranchingRecursion (bitPolyTime_pack)
open FixedMatrixLogPrecision (δ)
open NativePerfectCorrectionTimes (dyadicNumerator dyadicNumerator_value)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private def reciprocalExtra (s : ℝ) : ℕ :=
  Classical.choose (pow_unbounded_of_one_lt (max (2/|s|) (4/|s|^2)) (by norm_num : (1:ℝ) < 2))

private theorem reciprocalExtra_bounds (s : ℝ) :
    2/|s| < (2:ℝ)^reciprocalExtra s ∧ 4/|s|^2 < (2:ℝ)^reciprocalExtra s := by
  have h : max (2/|s|) (4/|s|^2) < (2:ℝ)^reciprocalExtra s :=
    Classical.choose_spec (pow_unbounded_of_one_lt _ (by norm_num : (1:ℝ) < 2))
  exact max_lt_iff.mp h

private def reciprocalOperand {s : ℝ} (p : ScalarProgram s) : Binary → Binary :=
  p.output ∘ padPrecision (reciprocalExtra s)

private def reciprocalPower {s : ℝ} (p : ScalarProgram s) (bits : Binary) : Binary :=
  powerPayload (pack (encodeNat 2) (padPrecision (reciprocalExtra s+p.guard) bits))

private def reciprocalRequest {s : ℝ} (p : ScalarProgram s) (bits : Binary) : Binary :=
  block (RationalToDyadic.signPayload (reciprocalOperand p bits)) ++
    (block (reciprocalPower p bits) ++
      (block (RationalToDyadic.magnitudePayload (reciprocalOperand p bits)) ++
        block (padPrecision 1 bits)))

private theorem bitPolyTime_reciprocalRequest {s : ℝ} (p : ScalarProgram s) :
    BitPolyTime (reciprocalRequest p) := by
  have ho : BitPolyTime (reciprocalOperand p) :=
    p.bitPolyTime.comp (bitPolyTime_padPrecision (reciprocalExtra s))
  have hp : BitPolyTime (reciprocalPower p) := bitPolyTime_powerPayload.comp
    (bitPolyTime_pack (bitPolyTime_const (encodeNat 2))
      (bitPolyTime_padPrecision (reciprocalExtra s+p.guard)))
  have hblock := BinaryCodecMachine.bitPolyTime_block
  unfold reciprocalRequest
  simpa only [Function.comp_def] using (hblock.comp (RationalToDyadic.bitPolyTime_signPayload.comp ho)).append
    ((hblock.comp hp).append
      ((hblock.comp (RationalToDyadic.bitPolyTime_magnitudePayload.comp ho)).append
        (hblock.comp (bitPolyTime_padPrecision 1))))

private def reciprocalOutput {s : ℝ} (p : ScalarProgram s) : Binary → Binary :=
  RationalToDyadic.normalizedNumerator ∘ RationalToDyadic.output ∘ reciprocalRequest p

private theorem bitPolyTime_reciprocalOutput {s : ℝ} (p : ScalarProgram s) :
    BitPolyTime (reciprocalOutput p) :=
  RationalToDyadic.bitPolyTime_normalizedNumerator.comp
    (RationalToDyadic.bitPolyTime_output.comp (bitPolyTime_reciprocalRequest p))

private theorem reciprocalRequest_encoded {s : ℝ} (p : ScalarProgram s) (bits : Binary) (z : ℤ)
    (h : reciprocalOperand p bits = integerCodec.put z) :
    reciprocalRequest p bits =
      integerCodec.put (signedValue (decide (z<0)) (2^(bits.length+reciprocalExtra s+p.guard))) ++
        (natCodec.put z.natAbs ++ block (padPrecision 1 bits)) := by
  have hsign (b : Bool) (m : ℕ) (hm : 0 < m) :
      integerCodec.put (signedValue b m) = pack [b] (encodeNat m) := by
    cases b
    · simp [integerCodec_put,signedValue,not_lt_of_ge (Int.natCast_nonneg m)]
    · simp [integerCodec_put,signedValue,hm]
  rw [hsign _ _ (by positivity)]
  simp only [reciprocalRequest,h,reciprocalPower,powerPayload_formula,RationalToDyadic.signPayload_formula,
    RationalToDyadic.magnitudePayload_formula,partsValue_integerCodec_put,secondPayload_pack,
    padPrecision_length,Nat.add_assoc]
  rfl

private theorem signed_power_div (z : ℤ) (hz : z ≠ 0) (m : ℕ) :
    (signedValue (decide (z<0)) (2^m) : ℝ)/(z.natAbs:ℝ) = (fixedValue z m)⁻¹ := by
  have habs : (z.natAbs:ℝ) = |(z:ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [habs,signedValue_real,fixedValue]
  push_cast
  by_cases hn : z < 0
  · have hne : (z:ℝ) < 0 := by exact_mod_cast hn
    simp only [hn,decide_true,ite_true,abs_of_neg hne]
    field_simp
  · have hne : 0 ≤ (z:ℝ) := by exact_mod_cast (le_of_not_gt hn)
    simp only [hn,decide_false,Bool.false_eq_true,ite_false,abs_of_nonneg hne,one_mul]
    field_simp

private theorem reciprocal_error {s y : ℝ} (hs : s ≠ 0) (L : ℕ)
    (hy : |y-s| ≤ δ (L+reciprocalExtra s)) :
    y ≠ 0 ∧ |y⁻¹-s⁻¹| ≤ δ L/2 := by
  let c := reciprocalExtra s
  have hS : 0 < |s| := abs_pos.mpr hs
  have hC : (0:ℝ) < 2^c := by positivity
  have hc := reciprocalExtra_bounds s
  have hdist : δ c < |s|/2 := by
    unfold δ
    apply (div_lt_iff₀ hC).mpr
    have h := (div_lt_iff₀ hS).mp hc.1
    linarith
  have hL : δ (L+c) ≤ δ c := delta_antitone (by omega)
  have htriangle := abs_add_le y (s-y)
  rw [show y+(s-y)=s by ring, abs_sub_comm s y] at htriangle
  have hyBound : |s|/2 ≤ |y| := by linarith [hy.trans (hL.trans hdist.le)]
  have hy0 : y ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hyBound)
  refine ⟨hy0, ?_⟩
  have hd : 0 < |y| * |s| := mul_pos (abs_pos.mpr hy0) hS
  have heq : y⁻¹-s⁻¹ = (s-y)/(y*s) := by field_simp
  rw [heq,abs_div,abs_mul,abs_sub_comm s y]
  apply (div_le_iff₀ hd).mpr
  refine hy.trans ?_
  have hpow : 4 < (2:ℝ)^c * |s|^2 := (div_lt_iff₀ (by positivity)).mp hc.2
  have hden := mul_le_mul_of_nonneg_right hyBound hS.le
  rw [delta_add]
  apply (div_le_iff₀ hC).mpr
  have hhalf : (1:ℝ) ≤ (|y| * |s|)*(2:ℝ)^c/2 := by
    have h := mul_le_mul_of_nonneg_right hden hC.le
    nlinarith
  have hnonneg : 0 ≤ δ L := by unfold δ; positivity
  nlinarith [mul_le_mul_of_nonneg_left hhalf hnonneg]

attribute [local irreducible] RationalToDyadic.output reciprocalRequest

def ScalarProgram.inv {s : ℝ} (p : ScalarProgram s) (hs : s ≠ 0) : ScalarProgram s⁻¹ where
  guard := 1
  output := reciprocalOutput p
  bitPolyTime := bitPolyTime_reciprocalOutput p
  correct := by
    intro bits
    obtain ⟨z,hz,he⟩ := p.correct (padPrecision (reciprocalExtra s) bits)
    rw [padPrecision_length] at he
    let m := bits.length+reciprocalExtra s+p.guard
    let y := fixedValue z m
    obtain ⟨hy0,hy⟩ := reciprocal_error hs bits.length (y := y) he
    have hz0 : z ≠ 0 := by
      intro hn
      exact hy0 (by simp [y,hn,fixedValue])
    have hnpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
    let a := signedValue (decide (z<0)) (2^m)
    let clock := padPrecision 1 bits
    let d := RationalToDyadic.approximation a z.natAbs clock.length
    have hraw : RationalToDyadic.output
        (integerCodec.put a ++ (natCodec.put z.natAbs ++ block clock)) = dyadicCodec.put d :=
      RationalToDyadic.output_accepted_exact _ _ _ [] a z.natAbs clock
        (integerCodec.get_put a _) (natCodec.get_put z.natAbs _)
        (by simpa only [List.append_nil] using readBlock_block_append clock []) hnpos
    have hreq : reciprocalRequest p bits =
        integerCodec.put a ++ (natCodec.put z.natAbs ++ block clock) :=
      reciprocalRequest_encoded p bits z hz
    have hd :
        RationalToDyadic.output (reciprocalRequest p bits) = dyadicCodec.put d :=
      (congrArg RationalToDyadic.output hreq).trans hraw
    refine ⟨dyadicNumerator d, ?_, ?_⟩
    · simp only [reciprocalOutput,Function.comp_apply,hd,RationalToDyadic.normalizedNumerator_formula,
        partsValue_dyadicCodec_put,dyadicNumerator]
    · have hr := (RationalToDyadic.approximation_error a z.natAbs clock.length hnpos).le
      rw [show (a:ℝ)/(z.natAbs:ℝ) = y⁻¹ from signed_power_div z hz0 m] at hr
      have hprecision : d.2.2 = bits.length+1 := padPrecision_length 1 bits
      rw [← hprecision, dyadicNumerator_value]
      have hh := (abs_sub_le d.value y⁻¹ s⁻¹).trans (add_le_add hr hy)
      have hend : 1/(2:ℝ)^clock.length = δ bits.length/2 := by
        change δ clock.length = _
        rw [show clock.length = bits.length+1 from hprecision, delta_succ]
      rw [hend] at hh
      linarith

end
end AdditiveDichotomyRebuild.NativeEffectiveCleanControl
