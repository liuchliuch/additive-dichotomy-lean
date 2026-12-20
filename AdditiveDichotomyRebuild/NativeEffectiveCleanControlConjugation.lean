import AdditiveDichotomyRebuild.NativeEffectiveCleanControl
import AdditiveDichotomyRebuild.NativePolynomialNativeConjugation

/-! Effective conjugation by an original placed gate. The formal adjoint
is eliminated by the existing actual positive-word compiler. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveCleanControl

open GateSemantics ComputationalBitModel WeakCompressionBounds NativeConjugationOperator
open NativeFreshAncillaComposition NativeEncodedCleanComposition NativeCircuitCleanBlock
open NativePolynomialCleanControl NativeCircuitCompiler
open PositiveWordSubstitution PositiveNativeWordCodec PositiveNativeWordCompiler
open BinaryFixedComplexMatrix BinaryIntegerArithmetic BinarySecondBlockDecoder
open BinaryDyadicFixedPrecision (fixedValue)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryBranchingRecursion (bitPolyTime_pack)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {G : GateLibrary} {n : ℕ}

def conjugationAccuracy (bits : Binary) : Binary := doubledAccuracy (clockField bits)

theorem bitPolyTime_conjugationAccuracy : BitPolyTime conjugationAccuracy :=
  bitPolyTime_doubledAccuracy.comp bitPolyTime_clockField

def adjointBlockOutput (a : GateApplication G n) (bits : Binary) : Binary :=
  zeroAuxOutput (compileOutput G n
    (pack (conjugationAccuracy bits) (encodeSignedWord [⟨a,true⟩])))

theorem bitPolyTime_adjointBlockOutput (a : GateApplication G n) :
    BitPolyTime (adjointBlockOutput a) := by
  unfold adjointBlockOutput
  simpa only [Function.comp_def] using bitPolyTime_zeroAuxOutput.comp
    ((bitPolyTime_compileOutput G n).comp
      (bitPolyTime_pack bitPolyTime_conjugationAccuracy (bitPolyTime_const _)))

def conjugationOutput (a : GateApplication G n) {A : Operator (Bits n)} {T : ℝ}
    (f : Family G A T) (bits : Binary) : Binary :=
  let body := f.output (pack (conjugationAccuracy bits) (secondPayload bits))
  let forward := encodeBlock (ofCircuit [a])
  thenFreshOutput n (pack (adjointBlockOutput a bits) (thenFreshOutput n (pack body forward)))

theorem bitPolyTime_conjugationOutput (a : GateApplication G n) {A : Operator (Bits n)} {T : ℝ}
    (f : Family G A T) : BitPolyTime (conjugationOutput a f) := by
  let h := bitPolyTime_thenFreshOutput n
  have hbody := f.bitPolyTime.comp (bitPolyTime_pack bitPolyTime_conjugationAccuracy bitPolyTime_secondPayload)
  unfold conjugationOutput
  simpa only [Function.comp_def] using h.comp (bitPolyTime_pack (bitPolyTime_adjointBlockOutput a)
    (h.comp (bitPolyTime_pack hbody (bitPolyTime_const _))))

theorem conjugationOutput_correct (a : GateApplication G n) {A : Operator (Bits n)} {T : ℝ}
    (hA : A ∈ skewAdjoint (Operator (Bits n))) (f : Family G A T)
    (accuracy timeClock : Binary) (z : ℤ) (ht : |fixedValue z timeClock.length| ≤ T) :
    ∃ u : NativeBlock G n,
      conjugationOutput a f (request accuracy timeClock (integerCodec.put z)) = encodeBlock u ∧
      u.Approximates (NormedSpace.exp (fixedValue z timeClock.length • conjugate a A)) (tolerance accuracy) := by
  let t := fixedValue z timeClock.length
  let a' := doubledAccuracy accuracy
  let v := ofCircuit (compiledCircuit a' [⟨a,true⟩])
  let w := ofCircuit [a]
  obtain ⟨u,hu,hU⟩ := f.correct a' timeClock z ht
  have hV : v.Approximates (adjointOperator a) (tolerance a') := by
    refine ⟨1,norm_one,?_⟩
    have he := compiledCircuit_error a' ([⟨a,true⟩] : SignedWord G n)
    simpa only [v,adjointOperator,ofCircuit_operator,one_smul,map_sub,evaluateSigned,
      SignedApplication.matrix,Bool.true_eq,ite_true,one_mul,tolerance] using he
  have hW : w.Approximates (operator a) 0 := by
    simpa only [w,operator,evaluate_cons,evaluate_nil,one_mul] using ofCircuit_approximates [a]
  have hflow : ‖NormedSpace.exp (t • A)‖ ≤ 1 :=
    skew_exp_norm_le_one _ (real_smul_skewAdjoint A hA t)
  have he := (hW.mul hU hflow).mul hV (adjointOperator_norm_le_one a)
  refine ⟨(w.mul u).mul v,?_,?_⟩
  · have hacc : conjugationAccuracy (request accuracy timeClock (integerCodec.put z)) = a' := by
      simp only [conjugationAccuracy,request_clockField,a']
    have hbody : pack (conjugationAccuracy (request accuracy timeClock (integerCodec.put z)))
        (secondPayload (request accuracy timeClock (integerCodec.put z))) =
          request a' timeClock (integerCodec.put z) := by
      rw [hacc]
      simp only [BinaryNativeWordFlow.flowRequest,secondPayload_pack]
    unfold conjugationOutput adjointBlockOutput
    dsimp only
    rw [hbody,hu,hacc,compileOutput_encoded,zeroAuxOutput_encoded,thenFreshOutput_encoded,
      thenFreshOutput_encoded]
    rfl
  · rw [exp_conjugate]
    apply approximates_mono (by simpa only [adjointOperator] using he)
    change 0+tolerance a'+tolerance a' ≤ tolerance accuracy
    unfold tolerance
    simp only [a',doubledAccuracy_length,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,zero_add]
    have hp : (0:ℝ) < accuracy.length+1 := by positivity
    field_simp
    ring_nf
    exact le_rfl

def Family.conjugate (a : GateApplication G n) {A : Operator (Bits n)} {T : ℝ}
    (hA : A ∈ skewAdjoint (Operator (Bits n))) (f : Family G A T) :
    Family G (NativeConjugationOperator.conjugate a A) T where
  output := conjugationOutput a f
  bitPolyTime := bitPolyTime_conjugationOutput a f
  correct := conjugationOutput_correct a hA f

theorem Generator.conjugate (a : GateApplication G n) {A : Operator (Bits n)}
    (hA : Generator G A) : Generator G (NativeConjugationOperator.conjugate a A) := by
  refine ⟨conjugate_skewAdjoint a A hA.1,?_⟩
  intro T hT
  obtain ⟨f⟩ := hA.2 T hT
  exact ⟨Family.conjugate a hA.1 f⟩

end
end AdditiveDichotomyRebuild.NativeEffectiveCleanControl
