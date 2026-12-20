import AdditiveDichotomyRebuild.DyadicSquareRootEstimation
import AdditiveDichotomyRebuild.EstimationRequestQuadraticPadding
import AdditiveDichotomyRebuild.RandomizedBitMachineInputPostprocessing
import AdditiveDichotomyRebuild.RandomizedBitMachinePreprocessing
import AdditiveDichotomyRebuild.AdditiveFBPPSquaring

/-! Square roots of nonnegative additive estimates in the actual finite
bit-machine model. Quadratic accuracy padding is a real polynomial-time
machine with exact output length; input retention supplies a physical
precision clock to the deterministic square-root postprocessor. -/
namespace AdditiveDichotomyRebuild.AdditiveFBPPSquareRoot

open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryUnaryLengthMachine DyadicSquareEstimation DyadicSquareRootEstimation
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def rootOutput (bits : Binary) : Binary :=
  BinaryDyadicSquareRoot.outputSqrt
    (secondPayload bits ++ block (lengthClock (firstPayload bits)))

theorem bitPolyTime_rootOutput : BitPolyTime rootOutput := by
  unfold rootOutput
  simpa only [Function.comp_def] using BinaryDyadicSquareRoot.bitPolyTime_outputSqrt.comp
    (bitPolyTime_secondPayload.append
      (BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_lengthClock.comp bitPolyTime_firstPayload)))

@[simp] theorem rootOutput_pack (request bits : Binary) :
    rootOutput (pack request bits) =
      BinaryDyadicSquareRoot.outputSqrt (bits ++ block (lengthClock request)) := by
  simp only [rootOutput, firstPayload_pack, secondPayload_pack]

theorem request_rounding_precision (bits : Binary) (a s : ℕ) :
    (2:ℝ)^(-((estimationRequest bits a s).length : ℤ)) ≤ 1/(2*((a:ℝ)+1)) := by
  have hlen : a+1 ≤ (estimationRequest bits a s).length := by
    rw [length_estimationRequest]
    omega
  have ha : a+1 ≤ 2^a := Nat.succ_le_of_lt (Nat.lt_two_pow_self : a < 2^a)
  have hpow : 2*(a+1) ≤ 2^(estimationRequest bits a s).length := by
    calc
      _ ≤ 2*2^a := Nat.mul_le_mul_left 2 ha
      _ = 2^(a+1) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hlen
  have hpowR : 2*((a:ℝ)+1) ≤ (2:ℝ)^(estimationRequest bits a s).length := by
    exact_mod_cast hpow
  rw [zpow_neg, zpow_natCast]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hpowR

def sqrtEstimator (A : RandomizedBitAlgorithm) : RandomizedBitAlgorithm :=
  (A.preprocess EstimationRequestQuadraticPadding.bitPolyTime_paddedRequest
    EstimationRequestQuadraticPadding.paddingLength
    EstimationRequestQuadraticPadding.paddedRequest_length_polynomial).postprocessWithInput
      bitPolyTime_rootOutput

/-- Nonnegative real function estimates are closed under square root, with
an actual encoded output machine and no loss in the requested success bound. -/
theorem additiveFBPP_sqrt {S : Signature} {f : Instance S → ℝ}
    (h : AdditiveFBPP f) (hf : ∀ i, 0 ≤ f i) :
    AdditiveFBPP (fun i => Real.sqrt (f i)) := by
  obtain ⟨A,hA⟩ := h
  refine ⟨sqrtEstimator A, ?_⟩
  intro i a s
  let req := estimationRequest (encodeInstance i) a s
  let L := req.length
  let a' := quadraticAccuracy L
  let s' := L-(encodeInstance i).length
  let C := A.preprocess EstimationRequestQuadraticPadding.bitPolyTime_paddedRequest
    EstimationRequestQuadraticPadding.paddingLength
    EstimationRequestQuadraticPadding.paddedRequest_length_polynomial
  have hreq : EstimationRequestQuadraticPadding.paddedRequest req =
      estimationRequest (encodeInstance i) a' s' := by
    exact EstimationRequestQuadraticPadding.paddedRequest_estimationRequest (encodeInstance i) a s
  have hacc : a ≤ L := EstimationRequestPadding.request_accuracy_le_length (encodeInstance i) a s
  have hfailure : s ≤ s' := EstimationRequestPadding.request_failure_le_padding (encodeInstance i) a s
  have hsource : 1-(1:ℝ)/2^(s'+1) ≤
      fairProbability (A.coins.eval (EstimationRequestQuadraticPadding.paddedRequest req).length)
        (fun seed => Approximates (f i) (1/((a':ℝ)+1))
          (A.output (EstimationRequestQuadraticPadding.paddedRequest req) seed)) := by
    rw [hreq]
    exact hA i a' s'
  have hpre : 1-(1:ℝ)/2^(s'+1) ≤
      fairProbability (C.coins.eval req.length)
        (fun seed => Approximates (f i) (1/((a':ℝ)+1)) (C.output req seed)) :=
    A.preprocess_success_probability EstimationRequestQuadraticPadding.bitPolyTime_paddedRequest
      EstimationRequestQuadraticPadding.paddingLength
      EstimationRequestQuadraticPadding.paddedRequest_length_polynomial req _ _ hsource
  have hclock : (2:ℝ)^(-((lengthClock req).length : ℤ)) ≤ 1/(2*((a:ℝ)+1)) := by
    rw [lengthClock_length]
    exact request_rounding_precision (encodeInstance i) a s
  have hpost := C.postprocessWithInput_success_probability bitPolyTime_rootOutput req
    (Approximates (f i) (1/((a':ℝ)+1)))
    (Approximates (Real.sqrt (f i)) (1/((a:ℝ)+1))) (by
      intro bits hbits
      change Approximates (Real.sqrt (f i)) (1/((a:ℝ)+1)) (rootOutput (pack req bits))
      rw [rootOutput_pack]
      exact approximates_sqrt_quadratic_accuracy (hf i) a L hacc bits (lengthClock req) hbits hclock)
  have hfailureR : (1:ℝ)/2^(s'+1) ≤ 1/2^(s+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.add_le_add_right hfailure 1)
  have hlower : 1-(1:ℝ)/2^(s+1) ≤ 1-1/2^(s'+1) := by linarith
  exact hlower.trans (hpre.trans hpost)

/-- The probability estimator for native circuits supplies the corresponding
modulus estimator by actual finite-machine square-root postprocessing. -/
theorem probability_estimator_gives_modulus {G : GateSemantics.GateLibrary}
    (h : AdditiveFBPP (S := nativeSignature G) Instance.probability) :
    AdditiveFBPP (S := nativeSignature G) Instance.modulus := by
  have hs := additiveFBPP_sqrt h (fun i => by
    change 0 ≤ i.modulus^2
    positivity)
  have he (i : Instance (nativeSignature G)) : Real.sqrt i.probability = i.modulus := by
    change Real.sqrt (i.modulus^2) = i.modulus
    exact Real.sqrt_sq (show 0 ≤ i.modulus from norm_nonneg _)
  simpa only [he] using hs

theorem modulus_estimator_iff_probability {G : GateSemantics.GateLibrary} :
    AdditiveFBPP (S := nativeSignature G) Instance.modulus ↔
      AdditiveFBPP (S := nativeSignature G) Instance.probability :=
  ⟨AdditiveFBPPSquaring.modulus_estimator_gives_probability,
    probability_estimator_gives_modulus⟩

end
end AdditiveDichotomyRebuild.AdditiveFBPPSquareRoot
